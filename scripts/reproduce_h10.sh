#!/usr/bin/env bash
set -euo pipefail

# One-command deterministic cold reproduction & dual zero-float verification for C_31b (k=4, h=10).
# Requirements: >= 48 GB CUDA GPU (for GPU witness generation) and >= 48 GB host RAM (for CPU verifier).
# Override WITNESS_PATH (default: /dev/shm/c31b_h10_u16.bin) or ARCH (default: native).

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BUILD_DIR="${BUILD_DIR:-/tmp/c31b_build}"
WITNESS_PATH="${WITNESS_PATH:-/dev/shm/c31b_h10_u16.bin}"
NVCC_ARCH="${NVCC_ARCH:-native}"
JSON_OUT="${JSON_OUT:-${BUILD_DIR}/c31b_h10_verified.json}"

mkdir -p "${BUILD_DIR}"

echo "[1/5] Compiling deterministic CUDA exact-integer solver (lueker_k4_u16_gpu.cu)..."
nvcc -O3 -arch="${NVCC_ARCH}" "${ROOT_DIR}/scripts/lueker_k4_u16_gpu.cu" -o "${BUILD_DIR}/lueker_k4_u16_gpu"

echo "[2/5] Compiling independent pure-C++17 OpenMP zero-float CPU verifier (verify_and_polish_cpu.cpp)..."
g++ -O3 -fopenmp -march=native -std=c++17 "${ROOT_DIR}/scripts/verify_and_polish_cpu.cpp" -o "${BUILD_DIR}/verify_and_polish_cpu"

echo "[3/5] Running deterministic h=8 -> h=9 -> h=10 solver (65 sweeps at h=10) -> ${WITNESS_PATH}..."
"${BUILD_DIR}/lueker_k4_u16_gpu" 10 65 "${WITNESS_PATH}"

echo "[4/5] Computing SHA-256 of deterministic 43.17 GiB uint16_t witness..."
sha256sum "${WITNESS_PATH}"

echo "[5/5] Running 100% independent pure-C++17 zero-float CPU verification + Python exact Fraction check..."
"${BUILD_DIR}/verify_and_polish_cpu" 10 "${WITNESS_PATH}" 0 "${JSON_OUT}"
python3 -I "${ROOT_DIR}/scripts/verify_31b_exact.py" "${JSON_OUT}"

echo "[DONE] Exact verification JSON written to ${JSON_OUT}."
