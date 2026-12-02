/*
 * targets/31b/lueker_k4_u16_gpu.cu — Peak-43.2-GiB Exact uint16_t Fixed-Point Lueker [L2009] Section 2
 * GPU Solver for C_31b (4-letter DNA Chvátal–Sankoff constant, h=10: 22,906,841,771 orbits = 4^20 pairs!).
 *
 * Uses SCALE = 4096 (2^12), uint16_t in [0, 65535] -> [0.0, 16.0) (headroom > 3.3 above h=10 w_span ~ 12.6).
 * Peak GPU VRAM at h=10 = 43.17 GiB + ~0.1 GiB scratch = 43.3 GiB!
 * Warm-starts h=10 from converged h=9 via pinned host memory (0 extra VRAM for h=9!).
 * Saves exact uint16_t witness to /dev/shm for independent 128-core CPU int32 polish & exact verification!
 */

#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <vector>
#include <algorithm>

#define CUDA_CHECK(call) do { \
    cudaError_t e = (call); \
    if (e != cudaSuccess) { \
        fprintf(stderr, "CUDA error %s at %s:%d\n", cudaGetErrorString(e), __FILE__, __LINE__); \
        exit(1); \
    } \
} while (0)

static constexpr int64_t SCALE_BITS = 12;
static constexpr int64_t SCALE      = (1LL << SCALE_BITS); // 4096 -> [0, 16.0), step 2.44e-4

__constant__ uint8_t  c_comp_inv[24][24];
__constant__ uint8_t  c_canon_p[5][5][24];
__constant__ uint8_t  c_canon_p_diag[5][24];
__constant__ uint8_t  c_orbit_off[5][5][24];
__constant__ uint8_t  c_orbit_diag[5][24];
__constant__ uint16_t c_perm_5sym[24][1024];

struct GroupTablesHost {
    uint8_t  perms[24][4];
    uint8_t  comp[24][24];
    uint8_t  inv[24];
    uint8_t  comp_inv[24][24];
    uint8_t  canon_p[5][5][24];
    uint8_t  canon_p_diag[5][24];
    uint8_t  orbit_off[5][5][24];
    uint8_t  orbit_diag[5][24];
    uint16_t perm_5sym[24][1024];

    void init() {
        uint8_t p[4] = {0, 1, 2, 3};
        int idx = 0;
        do {
            for (int k = 0; k < 4; ++k) perms[idx][k] = p[k];
            idx++;
        } while (std::next_permutation(p, p + 4));

        auto find_p = [&](const uint8_t q[4]) -> uint8_t {
            for (int i = 0; i < 24; ++i)
                if (perms[i][0] == q[0] && perms[i][1] == q[1] && perms[i][2] == q[2] && perms[i][3] == q[3]) return (uint8_t)i;
            return 0;
        };

        for (int a = 0; a < 24; ++a) {
            uint8_t iv[4];
            for (int x = 0; x < 4; ++x) iv[perms[a][x]] = (uint8_t)x;
            inv[a] = find_p(iv);
            for (int b = 0; b < 24; ++b) {
                uint8_t c[4];
                for (int x = 0; x < 4; ++x) c[x] = perms[a][perms[b][x]];
                comp[a][b] = find_p(c);
            }
        }
        for (int a = 0; a < 24; ++a)
            for (int b = 0; b < 24; ++b)
                comp_inv[a][b] = comp[inv[a]][b];

        for (int pi = 0; pi < 24; ++pi) {
            for (int v = 0; v < 1024; ++v) {
                uint16_t out = 0;
                for (int pos = 0; pos < 5; ++pos) {
                    uint16_t sym = (v >> (2 * pos)) & 3;
                    out |= (uint16_t)perms[pi][sym] << (2 * pos);
                }
                perm_5sym[pi][v] = out;
            }
        }

        std::vector<int> stab[5];
        for (int i = 0; i < 24; ++i) {
            if (perms[i][0] == 0) stab[1].push_back(i);
            if (perms[i][0] == 0 && perms[i][1] == 1) stab[2].push_back(i);
        }
        stab[3].push_back(0);
        stab[4].push_back(0);

        memset(canon_p, 0, sizeof(canon_p));
        memset(canon_p_diag, 0, sizeof(canon_p_diag));
        memset(orbit_off, 0, sizeof(orbit_off));
        memset(orbit_diag, 0, sizeof(orbit_diag));

        for (int ni = 1; ni <= 4; ++ni) {
            for (int nj = 1; nj <= 4; ++nj) {
                for (int pr = 0; pr < 24; ++pr) {
                    bool seen[24] = {};
                    int rep = 24, cnt = 0;
                    for (int h1 : stab[ni]) {
                        for (int h2 : stab[nj]) {
                            int q = comp[comp[h1][pr]][h2];
                            if (!seen[q]) { seen[q] = true; cnt++; if (q < rep) rep = q; }
                        }
                    }
                    canon_p[ni][nj][pr] = (uint8_t)rep;
                    if (pr == rep) orbit_off[ni][nj][pr] = (uint8_t)((48 * cnt) / (int)(stab[ni].size() * stab[nj].size()));
                }
            }
            for (int pr = 0; pr < 24; ++pr) {
                bool seen[24] = {};
                int rep = 24, cnt = 0;
                for (int h1 : stab[ni]) {
                    for (int h2 : stab[ni]) {
                        int q1 = comp[comp[h1][pr]][h2];
                        if (!seen[q1]) { seen[q1] = true; cnt++; if (q1 < rep) rep = q1; }
                        int q2 = comp[comp[h1][inv[pr]]][h2];
                        if (!seen[q2]) { seen[q2] = true; cnt++; if (q2 < rep) rep = q2; }
                    }
                }
                canon_p_diag[ni][pr] = (uint8_t)rep;
                if (pr == rep) orbit_diag[ni][pr] = (uint8_t)((24 * cnt) / (int)(stab[ni].size() * stab[ni].size()));
            }
        }
    }

    void upload_to_gpu() const {
        CUDA_CHECK(cudaMemcpyToSymbol(c_comp_inv, comp_inv, sizeof(comp_inv)));
        CUDA_CHECK(cudaMemcpyToSymbol(c_canon_p, canon_p, sizeof(canon_p)));
        CUDA_CHECK(cudaMemcpyToSymbol(c_canon_p_diag, canon_p_diag, sizeof(canon_p_diag)));
        CUDA_CHECK(cudaMemcpyToSymbol(c_orbit_off, orbit_off, sizeof(orbit_off)));
        CUDA_CHECK(cudaMemcpyToSymbol(c_orbit_diag, orbit_diag, sizeof(orbit_diag)));
        CUDA_CHECK(cudaMemcpyToSymbol(c_perm_5sym, perm_5sym, sizeof(perm_5sym)));
    }
};

struct LevelTables {
    int h;
    uint32_t n_str;
    uint32_t mask;
    uint32_t n_canon;
    uint64_t total_slots;

    std::vector<uint32_t> canon_str;
    std::vector<uint8_t>  nsym;
    std::vector<uint16_t> str_cid;
    std::vector<uint8_t>  str_perm;
    std::vector<uint64_t> row_off;

    uint32_t* d_canon_str = nullptr;
    uint8_t*  d_nsym      = nullptr;
    uint16_t* d_str_cid   = nullptr;
    uint8_t*  d_str_perm  = nullptr;
    uint64_t* d_row_off   = nullptr;

    void build(int h_, const GroupTablesHost& gt) {
        h = h_;
        n_str = 1u << (2 * h);
        mask = n_str - 1u;
        str_cid.resize(n_str);
        str_perm.resize(n_str);
        std::vector<int32_t> canon_to_id(n_str, -1);

        auto find_p = [&](const uint8_t q[4]) -> uint8_t {
            for (int i = 0; i < 24; ++i)
                if (gt.perms[i][0] == q[0] && gt.perms[i][1] == q[1] && gt.perms[i][2] == q[2] && gt.perms[i][3] == q[3]) return (uint8_t)i;
            return 0;
        };

        for (uint32_t s = 0; s < n_str; ++s) {
            int8_t fwd[4] = {-1, -1, -1, -1};
            uint8_t inv_p[4] = {0, 0, 0, 0};
            uint8_t nxt = 0;
            uint32_t cs = 0;
            for (int k = h - 1; k >= 0; --k) {
                uint8_t sym = (s >> (2 * k)) & 3u;
                if (fwd[sym] < 0) {
                    fwd[sym] = (int8_t)nxt;
                    inv_p[nxt] = sym;
                    nxt++;
                }
                cs = (cs << 2) | (uint32_t)fwd[sym];
            }
            uint8_t ns = nxt;
            for (uint8_t sym = 0; sym < 4; ++sym)
                if (fwd[sym] < 0) inv_p[nxt++] = sym;
            uint8_t pi = find_p(inv_p);
            int32_t cid = canon_to_id[cs];
            if (cid < 0) {
                cid = (int32_t)canon_str.size();
                canon_to_id[cs] = cid;
                canon_str.push_back(cs);
                nsym.push_back(ns);
            }
            str_cid[s] = (uint16_t)cid;
            str_perm[s] = pi;
        }
        n_canon = (uint32_t)canon_str.size();
        row_off.resize(n_canon);
        uint64_t acc = 0;
        for (uint32_t i = 0; i < n_canon; ++i) {
            row_off[i] = acc;
            acc += (uint64_t)(n_canon - i);
        }
        total_slots = acc * 24ULL;
    }

    void upload() {
        CUDA_CHECK(cudaMalloc(&d_canon_str, n_canon * sizeof(uint32_t)));
        CUDA_CHECK(cudaMalloc(&d_nsym,      n_canon * sizeof(uint8_t)));
        CUDA_CHECK(cudaMalloc(&d_str_cid,   n_str   * sizeof(uint16_t)));
        CUDA_CHECK(cudaMalloc(&d_str_perm,  n_str   * sizeof(uint8_t)));
        CUDA_CHECK(cudaMalloc(&d_row_off,   n_canon * sizeof(uint64_t)));

        CUDA_CHECK(cudaMemcpy(d_canon_str, canon_str.data(), n_canon * sizeof(uint32_t), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_nsym,      nsym.data(),      n_canon * sizeof(uint8_t),  cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_str_cid,   str_cid.data(),   n_str   * sizeof(uint16_t), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_str_perm,  str_perm.data(),  n_str   * sizeof(uint8_t),  cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_row_off,   row_off.data(),   n_canon * sizeof(uint64_t), cudaMemcpyHostToDevice));
    }

    void free_gpu() {
        if (d_canon_str) cudaFree(d_canon_str);
        if (d_nsym)      cudaFree(d_nsym);
        if (d_str_cid)   cudaFree(d_str_cid);
        if (d_str_perm)  cudaFree(d_str_perm);
        if (d_row_off)   cudaFree(d_row_off);
        d_canon_str = nullptr; d_nsym = nullptr; d_str_cid = nullptr; d_str_perm = nullptr; d_row_off = nullptr;
    }
};

static __device__ __forceinline__ uint32_t apply_perm_dev(uint8_t pi, uint32_t s, uint32_t mask) {
    uint32_t lo = (uint32_t)c_perm_5sym[pi][s & 1023u];
    uint32_t hi = (uint32_t)c_perm_5sym[pi][(s >> 10) & 1023u];
    return ((hi << 10) | lo) & mask;
}

static __device__ __forceinline__ uint64_t lookup_slot_from_cp(
    uint32_t ci, uint8_t pi, uint32_t cj, uint8_t pj,
    const uint8_t* __restrict__ d_nsym,
    const uint64_t* __restrict__ d_row_off
) {
    uint32_t a, b;
    uint8_t pr;
    if (ci <= cj) { a = ci; b = cj; pr = c_comp_inv[pi][pj]; }
    else          { a = cj; b = ci; pr = c_comp_inv[pj][pi]; }
    uint8_t na = d_nsym[a], nb = d_nsym[b];
    uint8_t pc = (a == b) ? c_canon_p_diag[na][pr] : c_canon_p[na][nb][pr];
    return (d_row_off[a] + (uint64_t)(b - a)) * 24ULL + (uint64_t)pc;
}

__global__ void k_compute_frow(
    uint32_t cid_a0, uint8_t perm_a0,
    uint32_t cid_a1, uint8_t perm_a1,
    uint32_t cid_a2, uint8_t perm_a2,
    uint32_t cid_a3, uint8_t perm_a3,
    uint32_t n_str,
    const uint16_t* __restrict__ d_str_cid,
    const uint8_t*  __restrict__ d_str_perm,
    const uint8_t*  __restrict__ d_nsym,
    const uint64_t* __restrict__ d_row_off,
    const uint16_t* __restrict__ d_w,
    uint32_t* __restrict__ d_frow
) {
    const uint32_t t = blockIdx.x * blockDim.x + threadIdx.x;
    if (t >= n_str) return;
    const uint32_t cj = (uint32_t)d_str_cid[t];
    const uint8_t  pj = d_str_perm[t];
    uint32_t sum = (uint32_t)d_w[lookup_slot_from_cp(cid_a0, perm_a0, cj, pj, d_nsym, d_row_off)]
                 + (uint32_t)d_w[lookup_slot_from_cp(cid_a1, perm_a1, cj, pj, d_nsym, d_row_off)]
                 + (uint32_t)d_w[lookup_slot_from_cp(cid_a2, perm_a2, cj, pj, d_nsym, d_row_off)]
                 + (uint32_t)d_w[lookup_slot_from_cp(cid_a3, perm_a3, cj, pj, d_nsym, d_row_off)];
    d_frow[t] = sum;
}

__global__ void k_eval_row(
    uint32_t ci,
    uint32_t n_canon,
    int      h,
    uint32_t mask,
    int      verify_only,
    int64_t  r_shift,
    const uint32_t* __restrict__ d_canon_str,
    const uint8_t*  __restrict__ d_nsym,
    const uint16_t* __restrict__ d_str_cid,
    const uint8_t*  __restrict__ d_str_perm,
    const uint64_t* __restrict__ d_row_off,
    const uint16_t* __restrict__ d_w,
    const uint32_t* __restrict__ d_frow,
    uint16_t* __restrict__ d_row_out,
    int64_t*  __restrict__ d_min_d16,
    int64_t*  __restrict__ d_max_d16,
    uint32_t* __restrict__ d_min_w,
    uint32_t* __restrict__ d_max_w,
    unsigned long long* __restrict__ d_orbit_count,
    unsigned long long* __restrict__ d_pair_sum
) {
    const uint32_t n_row_slots = (n_canon - ci) * 24u;
    const uint32_t tid = blockIdx.x * blockDim.x + threadIdx.x;
    const uint32_t stride = gridDim.x * blockDim.x;
    const uint8_t  na = d_nsym[ci];
    const uint64_t base_slot = d_row_off[ci] * 24ULL;
    const int head_shift = 2 * (h - 1);

    int64_t  loc_min_d16 = (1LL << 60);
    int64_t  loc_max_d16 = -(1LL << 60);
    uint32_t loc_min_w   = 0xFFFFFFFFu;
    uint32_t loc_max_w   = 0u;
    unsigned long long loc_orbits = 0ULL;
    unsigned long long loc_pairs  = 0ULL;

    for (uint32_t loc = tid; loc < n_row_slots; loc += stride) {
        const uint32_t cj = ci + loc / 24u;
        const uint32_t p  = loc % 24u;
        const uint8_t  nb = d_nsym[cj];
        const uint8_t  pc = (ci == cj) ? c_canon_p_diag[na][p] : c_canon_p[na][nb][p];
        if (p != (uint32_t)pc) continue;

        const uint32_t t = apply_perm_dev((uint8_t)p, d_canon_str[cj], mask);
        const uint32_t t_head = (t >> head_shift) & 3u;
        const uint32_t t_sh   = (t << 2) & mask;

        const uint64_t slot = base_slot + (uint64_t)loc;
        const int64_t old_w = (int64_t)d_w[slot];

        int64_t d16;
        int64_t raw_w;
        if (t_head == 0u) {
            int64_t num16 = 16LL * SCALE
                          + (int64_t)d_frow[t_sh | 0u]
                          + (int64_t)d_frow[t_sh | 1u]
                          + (int64_t)d_frow[t_sh | 2u]
                          + (int64_t)d_frow[t_sh | 3u];
            d16   = num16 - 16LL * old_w;
            raw_w = ((num16 + 8LL) >> 4) - r_shift; // round-to-nearest during iteration!
        } else {
            int64_t row4 = (int64_t)d_frow[t];
            uint32_t t0 = t_sh | 0u, t1 = t_sh | 1u, t2 = t_sh | 2u, t3 = t_sh | 3u;
            int64_t col4 = (int64_t)d_w[lookup_slot_from_cp(ci, 0u, (uint32_t)d_str_cid[t0], d_str_perm[t0], d_nsym, d_row_off)]
                         + (int64_t)d_w[lookup_slot_from_cp(ci, 0u, (uint32_t)d_str_cid[t1], d_str_perm[t1], d_nsym, d_row_off)]
                         + (int64_t)d_w[lookup_slot_from_cp(ci, 0u, (uint32_t)d_str_cid[t2], d_str_perm[t2], d_nsym, d_row_off)]
                         + (int64_t)d_w[lookup_slot_from_cp(ci, 0u, (uint32_t)d_str_cid[t3], d_str_perm[t3], d_nsym, d_row_off)];
            int64_t best4 = (row4 >= col4) ? row4 : col4;
            d16   = 4LL * (best4 - 4LL * old_w);
            raw_w = ((best4 + 2LL) >> 2) - r_shift;
        }
        uint32_t new_w = (raw_w < 0LL) ? 0u : ((raw_w > 65535LL) ? 65535u : (uint32_t)raw_w);

        if (!verify_only) {
            d_row_out[loc] = (uint16_t)new_w;
            if (new_w < loc_min_w) loc_min_w = new_w;
            if (new_w > loc_max_w) loc_max_w = new_w;
        } else {
            uint8_t osz = (ci == cj) ? c_orbit_diag[na][p] : c_orbit_off[na][nb][p];
            loc_orbits += 1ULL;
            loc_pairs  += (unsigned long long)osz;
        }
        if (d16 < loc_min_d16) loc_min_d16 = d16;
        if (d16 > loc_max_d16) loc_max_d16 = d16;
    }

#pragma unroll
    for (int off = 16; off > 0; off >>= 1) {
        int64_t o_min = __shfl_xor_sync(0xFFFFFFFFu, loc_min_d16, off);
        if (o_min < loc_min_d16) loc_min_d16 = o_min;
        int64_t o_max = __shfl_xor_sync(0xFFFFFFFFu, loc_max_d16, off);
        if (o_max > loc_max_d16) loc_max_d16 = o_max;
        uint32_t ow_min = __shfl_xor_sync(0xFFFFFFFFu, loc_min_w, off);
        if (ow_min < loc_min_w) loc_min_w = ow_min;
        uint32_t ow_max = __shfl_xor_sync(0xFFFFFFFFu, loc_max_w, off);
        if (ow_max > loc_max_w) loc_max_w = ow_max;
        loc_orbits += __shfl_xor_sync(0xFFFFFFFFu, loc_orbits, off);
        loc_pairs  += __shfl_xor_sync(0xFFFFFFFFu, loc_pairs,  off);
    }

    if ((threadIdx.x & 31) == 0) {
        if (loc_min_d16 < (1LL << 59)) atomicMin((long long*)d_min_d16, (long long)loc_min_d16);
        if (loc_max_d16 > -(1LL << 59)) atomicMax((long long*)d_max_d16, (long long)loc_max_d16);
        if (!verify_only) {
            if (loc_min_w < 0xFFFFFFFFu) atomicMin(d_min_w, loc_min_w);
            if (loc_max_w > 0u)          atomicMax(d_max_w, loc_max_w);
        } else {
            if (loc_orbits) atomicAdd(d_orbit_count, loc_orbits);
            if (loc_pairs)  atomicAdd(d_pair_sum,    loc_pairs);
        }
    }
}

__global__ void k_commit_row(
    uint32_t ci,
    uint32_t n_canon,
    const uint8_t*  __restrict__ d_nsym,
    const uint64_t* __restrict__ d_row_off,
    const uint16_t* __restrict__ d_row_out,
    uint16_t* __restrict__ d_w
) {
    const uint32_t n_row_slots = (n_canon - ci) * 24u;
    const uint32_t tid = blockIdx.x * blockDim.x + threadIdx.x;
    const uint32_t stride = gridDim.x * blockDim.x;
    const uint8_t  na = d_nsym[ci];
    const uint64_t base_slot = d_row_off[ci] * 24ULL;
    for (uint32_t loc = tid; loc < n_row_slots; loc += stride) {
        const uint32_t cj = ci + loc / 24u;
        const uint32_t p  = loc % 24u;
        const uint8_t  nb = d_nsym[cj];
        const uint8_t  pc = (ci == cj) ? c_canon_p_diag[na][p] : c_canon_p[na][nb][p];
        if (p != (uint32_t)pc) continue;
        d_w[base_slot + (uint64_t)loc] = d_row_out[loc];
    }
}

__global__ void k_add_all(uint64_t total_slots, int32_t delta, uint16_t* __restrict__ d_w) {
    const uint64_t tid = (uint64_t)blockIdx.x * (uint64_t)blockDim.x + (uint64_t)threadIdx.x;
    const uint64_t stride = (uint64_t)gridDim.x * (uint64_t)blockDim.x;
    for (uint64_t idx = tid; idx < total_slots; idx += stride) {
        int32_t v = (int32_t)d_w[idx] + delta;
        d_w[idx] = (uint16_t)((v < 0) ? 0 : ((v > 65535) ? 65535 : v));
    }
}

__global__ void k_fill_all(uint64_t total_slots, uint16_t val, uint16_t* __restrict__ d_w) {
    const uint64_t tid = (uint64_t)blockIdx.x * (uint64_t)blockDim.x + (uint64_t)threadIdx.x;
    const uint64_t stride = (uint64_t)gridDim.x * (uint64_t)blockDim.x;
    for (uint64_t idx = tid; idx < total_slots; idx += stride) d_w[idx] = val;
}

__global__ void k_warmstart_from_prev_mapped(
    uint32_t ci,
    uint32_t n_canon,
    uint32_t mask,
    const uint32_t* __restrict__ d_canon_str,
    const uint8_t*  __restrict__ d_nsym,
    const uint64_t* __restrict__ d_row_off,
    const uint16_t* __restrict__ prev_str_cid,
    const uint8_t*  __restrict__ prev_str_perm,
    const uint8_t*  __restrict__ prev_nsym,
    const uint64_t* __restrict__ prev_row_off,
    const uint16_t* __restrict__ prev_w_mapped,
    uint16_t* __restrict__ d_w
) {
    const uint32_t n_row_slots = (n_canon - ci) * 24u;
    const uint32_t tid = blockIdx.x * blockDim.x + threadIdx.x;
    const uint32_t stride = gridDim.x * blockDim.x;
    const uint8_t  na = d_nsym[ci];
    const uint64_t base_slot = d_row_off[ci] * 24ULL;
    const uint32_t s_prev = d_canon_str[ci] >> 2;
    const uint32_t pci = (uint32_t)prev_str_cid[s_prev];
    const uint8_t  ppi = prev_str_perm[s_prev];

    for (uint32_t loc = tid; loc < n_row_slots; loc += stride) {
        const uint32_t cj = ci + loc / 24u;
        const uint32_t p  = loc % 24u;
        const uint8_t  nb = d_nsym[cj];
        const uint8_t  pc = (ci == cj) ? c_canon_p_diag[na][p] : c_canon_p[na][nb][p];
        if (p != (uint32_t)pc) continue;
        const uint32_t t = apply_perm_dev((uint8_t)p, d_canon_str[cj], mask);
        const uint32_t t_prev = t >> 2;
        uint64_t pslot = lookup_slot_from_cp(pci, ppi, (uint32_t)prev_str_cid[t_prev], prev_str_perm[t_prev], prev_nsym, prev_row_off);
        d_w[base_slot + (uint64_t)loc] = prev_w_mapped[pslot];
    }
}

static double now_sec() {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

struct SolveResult {
    int64_t  min_d16;
    int64_t  max_d16;
    uint64_t verified_orbits;
    uint64_t verified_pairs;
    double   gamma_lb;
};

SolveResult run_level_u16(
    LevelTables& lvl,
    int max_iters,
    int64_t stop_spread_d16,
    uint16_t* prev_w_host_pinned, // Mapped pinned host memory -> 0 extra GPU VRAM!
    LevelTables* prev_lvl,
    const char* dump_path,
    uint16_t** out_host_pinned
) {
    double t0 = now_sec();
    printf("\n=== Lueker k=4 h=%d (u16, SCALE=%lld) | n_canon=%u | slots=%llu (%.2f GiB VRAM) ===\n",
           lvl.h, (long long)SCALE, lvl.n_canon, (unsigned long long)lvl.total_slots,
           (double)lvl.total_slots * 2.0 / (1024.0 * 1024.0 * 1024.0));
    fflush(stdout);

    uint16_t* d_w = nullptr;
    uint16_t* h_w_mapped = nullptr;
    const size_t w_bytes = lvl.total_slots * sizeof(uint16_t);
    cudaError_t alloc_err = cudaMalloc(&d_w, w_bytes);
    if (alloc_err == cudaErrorMemoryAllocation) {
        cudaGetLastError();
        printf("  [INFO] Free device VRAM < %.2f GiB; falling back to zero-copy pinned host RAM (bit-identical)...\n",
               (double)w_bytes / (1024.0 * 1024.0 * 1024.0));
        fflush(stdout);
        CUDA_CHECK(cudaHostAlloc(&h_w_mapped, w_bytes, cudaHostAllocMapped));
        memset(h_w_mapped, 0, w_bytes);
        CUDA_CHECK(cudaHostGetDevicePointer(&d_w, h_w_mapped, 0));
    } else {
        CUDA_CHECK(alloc_err);
        CUDA_CHECK(cudaMemset(d_w, 0, w_bytes));
    }

    if (prev_lvl != nullptr && prev_w_host_pinned != nullptr) {
        double tw0 = now_sec();
        printf("  Warm-starting h=%d from host-mapped h=%d (0 extra VRAM)...\n", lvl.h, prev_lvl->h);
        fflush(stdout);
        uint16_t* d_prev_mapped = nullptr;
        CUDA_CHECK(cudaHostGetDevicePointer(&d_prev_mapped, prev_w_host_pinned, 0));
        for (uint32_t ci = 0; ci < lvl.n_canon; ++ci) {
            uint32_t n_slots = (lvl.n_canon - ci) * 24u;
            uint32_t blocks = std::min((n_slots + 255u) / 256u, 4096u);
            k_warmstart_from_prev_mapped<<<blocks, 256>>>(
                ci, lvl.n_canon, lvl.mask, lvl.d_canon_str, lvl.d_nsym, lvl.d_row_off,
                prev_lvl->d_str_cid, prev_lvl->d_str_perm, prev_lvl->d_nsym, prev_lvl->d_row_off,
                d_prev_mapped, d_w
            );
        }
        CUDA_CHECK(cudaDeviceSynchronize());
        printf("  Warm-start complete in %.2fs!\n", now_sec() - tw0);
        fflush(stdout);
    } else {
        k_fill_all<<<8192, 256>>>(lvl.total_slots, 10000u, d_w);
        CUDA_CHECK(cudaDeviceSynchronize());
    }

    uint32_t* d_frow = nullptr;
    uint16_t* d_row_out = nullptr;
    CUDA_CHECK(cudaMalloc(&d_frow, lvl.n_str * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_row_out, (uint64_t)lvl.n_canon * 24ULL * sizeof(uint16_t)));

    int64_t *d_min_d16, *d_max_d16;
    uint32_t *d_min_w, *d_max_w;
    unsigned long long *d_orbits, *d_pairs;
    CUDA_CHECK(cudaMalloc(&d_min_d16, sizeof(int64_t)));
    CUDA_CHECK(cudaMalloc(&d_max_d16, sizeof(int64_t)));
    CUDA_CHECK(cudaMalloc(&d_min_w,   sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_max_w,   sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_orbits,  sizeof(unsigned long long)));
    CUDA_CHECK(cudaMalloc(&d_pairs,   sizeof(unsigned long long)));

    std::vector<uint32_t> shift_cid(lvl.n_canon * 4);
    std::vector<uint8_t>  shift_perm(lvl.n_canon * 4);
    for (uint32_t ci = 0; ci < lvl.n_canon; ++ci) {
        uint32_t s = lvl.canon_str[ci];
        uint32_t s_sh = (s << 2) & lvl.mask;
        for (uint32_t a = 0; a < 4; ++a) {
            uint32_t sa = s_sh | a;
            shift_cid[ci * 4 + a]  = lvl.str_cid[sa];
            shift_perm[ci * 4 + a] = lvl.str_perm[sa];
        }
    }
    const uint32_t frow_blocks = (lvl.n_str + 255u) / 256u;

    auto do_sweep = [&](int verify_only, int reverse_dir, int64_t r_shift, int64_t& h_min_d16, int64_t& h_max_d16,
                        uint32_t& h_min_w, uint32_t& h_max_w,
                        unsigned long long& h_orbits, unsigned long long& h_pairs) {
        int64_t init_min = (1LL << 60), init_max = -(1LL << 60);
        uint32_t init_wmin = 0xFFFFFFFFu, init_wmax = 0u;
        unsigned long long z = 0ULL;
        CUDA_CHECK(cudaMemcpy(d_min_d16, &init_min,  sizeof(int64_t), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_max_d16, &init_max,  sizeof(int64_t), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_min_w,   &init_wmin, sizeof(uint32_t), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_max_w,   &init_wmax, sizeof(uint32_t), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_orbits,  &z,         sizeof(unsigned long long), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemcpy(d_pairs,   &z,         sizeof(unsigned long long), cudaMemcpyHostToDevice));

        for (uint32_t step = 0; step < lvl.n_canon; ++step) {
            uint32_t ci = reverse_dir ? (lvl.n_canon - 1u - step) : step;
            k_compute_frow<<<frow_blocks, 256>>>(
                shift_cid[ci*4+0], shift_perm[ci*4+0],
                shift_cid[ci*4+1], shift_perm[ci*4+1],
                shift_cid[ci*4+2], shift_perm[ci*4+2],
                shift_cid[ci*4+3], shift_perm[ci*4+3],
                lvl.n_str, lvl.d_str_cid, lvl.d_str_perm, lvl.d_nsym, lvl.d_row_off,
                d_w, d_frow
            );
            uint32_t n_slots = (lvl.n_canon - ci) * 24u;
            uint32_t blocks = std::min((n_slots + 255u) / 256u, 4096u);
            k_eval_row<<<blocks, 256>>>(
                ci, lvl.n_canon, lvl.h, lvl.mask, verify_only, r_shift,
                lvl.d_canon_str, lvl.d_nsym, lvl.d_str_cid, lvl.d_str_perm, lvl.d_row_off,
                d_w, d_frow, d_row_out,
                d_min_d16, d_max_d16, d_min_w, d_max_w, d_orbits, d_pairs
            );
            if (!verify_only) {
                k_commit_row<<<blocks, 256>>>(
                    ci, lvl.n_canon, lvl.d_nsym, lvl.d_row_off, d_row_out, d_w
                );
            }
        }
        CUDA_CHECK(cudaDeviceSynchronize());
        CUDA_CHECK(cudaMemcpy(&h_min_d16, d_min_d16, sizeof(int64_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h_max_d16, d_max_d16, sizeof(int64_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h_min_w,   d_min_w,   sizeof(uint32_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h_max_w,   d_max_w,   sizeof(uint32_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h_orbits,  d_orbits,  sizeof(unsigned long long), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h_pairs,   d_pairs,   sizeof(unsigned long long), cudaMemcpyDeviceToHost));
    };

    // Pin initial r_shift tightly to avoid transient oscillation!
    int64_t r_shift = (lvl.h >= 10) ? 1840LL : ((lvl.h == 9) ? 1829LL : 1816LL);
    int64_t r_lo_clamp = (lvl.h >= 10) ? 1820LL : 1750LL;
    int64_t r_hi_clamp = (lvl.h >= 10) ? 1875LL : 1880LL;

    for (int it = 1; it <= max_iters; ++it) {
        double ts = now_sec();
        int64_t mn_d, mx_d;
        uint32_t mn_w, mx_w;
        unsigned long long orb, prs;
        do_sweep(0, (it & 1), r_shift, mn_d, mx_d, mn_w, mx_w, orb, prs);

        if (it >= 8) {
            int64_t mid_r = (mn_d + mx_d) / 32LL;
            r_shift = (3LL * r_shift + mid_r) / 4LL;
            if (r_shift < r_lo_clamp) r_shift = r_lo_clamp;
            if (r_shift > r_hi_clamp) r_shift = r_hi_clamp;
        }

        // Recenter W inside [5000, 60000] (w_span ~ 51700 at h=10 -> keep mn_w around 6500!)
        if (mn_w < 3000u || mx_w > 62500u) {
            int32_t target_min = 6500;
            int32_t delta = target_min - (int32_t)mn_w;
            k_add_all<<<8192, 256>>>(lvl.total_slots, delta, d_w);
            CUDA_CHECK(cudaDeviceSynchronize());
            mn_w = (uint32_t)((int32_t)mn_w + delta);
            mx_w = (uint32_t)((int32_t)mx_w + delta);
        }

        double r_lo = (double)mn_d / (double)(16LL * SCALE);
        double r_hi = (double)mx_d / (double)(16LL * SCALE);
        double g_lo = (r_lo > 0.0) ? (2.0 * r_lo / (1.0 + r_lo)) : 0.0;
        double g_hi = (r_hi > 0.0) ? (2.0 * r_hi / (1.0 + r_hi)) : 0.0;

        if (it <= 5 || it % 5 == 0 || (mx_d - mn_d) <= stop_spread_d16 || it == max_iters) {
            printf("  [h=%d it=%3d] dt=%.2fs | g_lo=%.9f g_hi=%.9f | d16=[%lld, %lld] (spread=%lld) | r_sh=%lld | w_span=%.4f (min=%u max=%u)\n",
                   lvl.h, it, now_sec() - ts, g_lo, g_hi,
                   (long long)mn_d, (long long)mx_d, (long long)(mx_d - mn_d),
                   (long long)r_shift, (double)(mx_w - mn_w) / (double)SCALE, mn_w, mx_w);
            fflush(stdout);
        }
        if ((mx_d - mn_d) <= stop_spread_d16) break;
    }

    // FINAL READ-ONLY EXACT INTEGER VERIFICATION PASS
    double tv0 = now_sec();
    int64_t v_min_d, v_max_d;
    uint32_t dummy1, dummy2;
    unsigned long long v_orbits, v_pairs;
    do_sweep(1, 0, 0LL, v_min_d, v_max_d, dummy1, dummy2, v_orbits, v_pairs);

    double g_exact = (2.0 * (double)v_min_d) / (double)(16LL * SCALE + v_min_d);
    uint64_t expected_pairs = 1ULL << (4 * lvl.h);

    printf("  [h=%d EXACT VERIFY] dt=%.2fs | R16=%lld / %lld | gamma_4 >= %.12f | orbits=%llu | pairs=%llu (expected=%llu, match=%s) | total=%.2fs\n",
           lvl.h, now_sec() - tv0, (long long)v_min_d, (long long)(16LL * SCALE), g_exact,
           v_orbits, v_pairs, (unsigned long long)expected_pairs,
           (v_pairs == expected_pairs ? "EXACT" : "MISMATCH"), now_sec() - t0);
    fflush(stdout);

    if (out_host_pinned != nullptr) {
        uint16_t* hp = nullptr;
        CUDA_CHECK(cudaHostAlloc(&hp, lvl.total_slots * sizeof(uint16_t), cudaHostAllocMapped));
        CUDA_CHECK(cudaMemcpy(hp, d_w, lvl.total_slots * sizeof(uint16_t), cudaMemcpyDeviceToHost));
        *out_host_pinned = hp;
    }
    if (dump_path != nullptr) {
        double td0 = now_sec();
        printf("  Dumping exact uint16_t witness (%.2f GiB) to %s...\n",
               (double)lvl.total_slots * 2.0 / (1024.0 * 1024.0 * 1024.0), dump_path);
        fflush(stdout);
        FILE* f = fopen(dump_path, "wb");
        if (!f) { fprintf(stderr, "Failed to open %s\n", dump_path); exit(1); }
        const uint64_t chunk = 1ULL << 28; // 268M u16 = 512 MiB
        if (h_w_mapped != nullptr) {
            for (uint64_t off = 0; off < lvl.total_slots; off += chunk) {
                uint64_t n = std::min(chunk, lvl.total_slots - off);
                fwrite(h_w_mapped + off, sizeof(uint16_t), n, f);
            }
        } else {
            std::vector<uint16_t> buf(chunk);
            for (uint64_t off = 0; off < lvl.total_slots; off += chunk) {
                uint64_t n = std::min(chunk, lvl.total_slots - off);
                CUDA_CHECK(cudaMemcpy(buf.data(), d_w + off, n * sizeof(uint16_t), cudaMemcpyDeviceToHost));
                fwrite(buf.data(), sizeof(uint16_t), n, f);
            }
        }
        fclose(f);
        printf("  Dump finished in %.2fs!\n", now_sec() - td0);
        fflush(stdout);
    }

    if (h_w_mapped != nullptr) {
        CUDA_CHECK(cudaFreeHost(h_w_mapped));
    } else {
        CUDA_CHECK(cudaFree(d_w));
    }
    CUDA_CHECK(cudaFree(d_frow));
    CUDA_CHECK(cudaFree(d_row_out));
    CUDA_CHECK(cudaFree(d_min_d16));
    CUDA_CHECK(cudaFree(d_max_d16));
    CUDA_CHECK(cudaFree(d_min_w));
    CUDA_CHECK(cudaFree(d_max_w));
    CUDA_CHECK(cudaFree(d_orbits));
    CUDA_CHECK(cudaFree(d_pairs));

    return SolveResult{v_min_d, v_max_d, (uint64_t)v_orbits, (uint64_t)v_pairs, g_exact};
}

int main(int argc, char** argv) {
    int target_h = (argc >= 2) ? atoi(argv[1]) : 9;
    int max_iters = (argc >= 3) ? atoi(argv[2]) : 75;
    const char* dump_path = (argc >= 4) ? argv[3] : nullptr;

    GroupTablesHost gt;
    gt.init();
    gt.upload_to_gpu();

    if (target_h == 9) {
        LevelTables l8; l8.build(8, gt); l8.upload();
        uint16_t* h8 = nullptr;
        run_level_u16(l8, 80, 12, nullptr, nullptr, nullptr, &h8);
        LevelTables l9; l9.build(9, gt); l9.upload();
        run_level_u16(l9, max_iters, 12, h8, &l8, dump_path, nullptr);
        CUDA_CHECK(cudaFreeHost(h8));
        l8.free_gpu(); l9.free_gpu();
    } else if (target_h == 10) {
        LevelTables l8; l8.build(8, gt); l8.upload();
        uint16_t* h8 = nullptr;
        run_level_u16(l8, 80, 12, nullptr, nullptr, nullptr, &h8);

        LevelTables l9; l9.build(9, gt); l9.upload();
        uint16_t* h9 = nullptr;
        run_level_u16(l9, 75, 12, h8, &l8, nullptr, &h9);
        CUDA_CHECK(cudaFreeHost(h8));
        l8.free_gpu();

        LevelTables l10; l10.build(10, gt); l10.upload();
        SolveResult res10 = run_level_u16(l10, max_iters, 16, h9, &l9, dump_path, nullptr);
        CUDA_CHECK(cudaFreeHost(h9));
        l9.free_gpu(); l10.free_gpu();
        printf("\n*** FINAL h=10 u16 RESULT: R16=%lld / %lld => C_31b >= %.12f ***\n",
               (long long)res10.min_d16, (long long)(16LL * SCALE), res10.gamma_lb);
    }
    return 0;
}
