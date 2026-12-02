# Certified Lower Bound $C_{31b} \ge \frac{14702}{23735} = 0.619422793343\ldots > 0.619422$ for the Four-Letter (DNA) Chvátal–Sankoff Constant

This repository provides a Palomar-ready **Lean 4 + Mathlib4 (`v4.35.0`) formalization** of the exact integer Lueker (2009) Section 2 lower-bound theorem and $S_4 \times \mathbb{Z}_2$ orbit-reduction theorem for the four-letter (DNA) Chvátal–Sankoff constant
$$C_{31b} := \lim_{n \to \infty} \frac{\mathbb{E}[\lambda_{n,4}]}{n},$$
paired with **dual independent zero-float exact-integer verifiers** (CUDA GPU + pure C++17 OpenMP CPU) certifying an $h = 10$ integer potential witness across all **$22{,}906{,}841{,}771$ canonical $S_4 \times \mathbb{Z}_2$ orbits** ($4^{20} = 1{,}099{,}511{,}627{,}776$ string pairs).

## Main Result

| Bound | Exact Fraction | Lookahead $h$ | Canonical Orbits | Margin vs Prior Record |
| ----- | -------------- | ------------- | ---------------- | ---------------------- |
| $0.614333$ ([H2024]) | — | $h = 8$ | $89{,}500{,}331$ | — |
| $0.617356^*$ ([J2026b]) | — | $h = 9$ | $1{,}431{,}743{,}147$ | $+0.003023$ |
| **$0.619422^*$ (This work)** | **$\dfrac{14702}{23735} = 0.6194227933431641\ldots$** | **$h = 10$** | **$22{,}906{,}841{,}771$** | **$+0.002067$ ($+0.3348\%$) over [J2026b]; $+0.005090$ ($+0.8285\%$) over [H2024]** |

## Exact Integer Bellman Formula (Zero Floating-Point Arithmetic)

For lookahead $h \ge 1$, integer scale $S > 0$, and swap-symmetric integer potential $W : \{0,1,2,3\}^h \times \{0,1,2,3\}^h \to \mathbb{Z}$, define the exact integer gap $d_{16}(s, t) \in \mathbb{Z}$:
- **Matched ($s_0 = t_0$):**
  $$d_{16}(s, t) := 16 S + \sum_{a=0}^3 \sum_{b=0}^3 W(s[1:]a,\, t[1:]b) - 16 W(s, t)$$
- **Mismatched ($s_0 \ne t_0$):**
  $$d_{16}(s, t) := 4 \left( \max\left(\sum_{a=0}^3 W(s[1:]a,\, t),\ \sum_{b=0}^3 W(s,\, t[1:]b)\right) - 4 W(s, t) \right)$$

If $R_{16} := \min_{s, t} d_{16}(s, t) > 0$, then **with zero division rounding anywhere**:
$$C_{31b} \ge \frac{2 R_{16}}{16 S + R_{16}} \in \mathbb{Q}.$$

At $h = 10$, $S = 4096 = 2^{12}$, our witness achieves exact uniform gap $R_{16} = 29404$ across all $22{,}906{,}841{,}771$ $S_4 \times \mathbb{Z}_2$ orbits (covering $1{,}099{,}511{,}627{,}776 = 4^{20}$ raw string pairs identically), giving:
$$C_{31b} \ge \frac{2 \times 29404}{16 \times 4096 + 29404} = \frac{58808}{94940} = \frac{14702}{23735} = 0.6194227933431641036444069\ldots$$

## Verification Architecture & Transparency

### 1. Mechanically Verified Inside Lean 4's Kernel (Zero `sorry`, Zero `native_decide`)

Using only standard axioms `[propext, Classical.choice, Quot.sound]`, `Solution.lean` (`QuenchCerts/*`) proves:
- **`QuenchCerts.tendsto_chvatalSankoff4`** ([`QuenchCerts/LcsBasics.lean`](QuenchCerts/LcsBasics.lean)): Fekete's lemma proving $\lim_{n \to \infty} \mathbb{E}[\lambda_{n,4}] / n = \text{chvatalSankoff4}$.
- **`QuenchCerts.lueker_orbit_reduction`** ([`QuenchCerts/LuekerLowerBound.lean`](QuenchCerts/LuekerLowerBound.lean)): Exact $S_4 \times \mathbb{Z}_2$ invariance of `luekerGap`, proving that verifying one representative per orbit certifies all $4^{2h}$ string pairs.
- **`QuenchCerts.lueker_integer_lower_bound`** ([`QuenchCerts/LuekerLowerBound.lean`](QuenchCerts/LuekerLowerBound.lean)): The general exact integer Lueker lower-bound theorem $\frac{2 R_{16}}{16 S + R_{16}} \le C_{31b}$ for arbitrary $h \ge 1, S > 0, R_{16} > 0$, proved via elementary finite-combinatorial stopping-time symmetric renewal blocks (zero measure theory or ergodic theory).
- **`QuenchCerts.c31b_h2_unconditional`** ([`QuenchCerts/Constant_31b.lean`](QuenchCerts/Constant_31b.lean)): End-to-end unconditional kernel-checked instantiation at $h = 2$ ($186/343 = 0.542274\ldots \le C_{31b}$) exercising `lueker_orbit_reduction` and `lueker_integer_lower_bound` with pure `decide` (zero `native_decide`).
- **`QuenchCerts.c31b_ge_u16_of_cert` / `c31b_ge_0619422_of_cert` / `c31b_h10_strictly_improves_*`** ([`QuenchCerts/Constant_31b.lean`](QuenchCerts/Constant_31b.lean)): Exact rational bridge and strict margin theorems taking `IsLuekerCert (by decide : 0 < 10) 4096 29404 W` as explicit hypothesis.

### 2. Dual Independent Zero-Float External Table Checkers ($h = 10$, $43.17$ GiB Witness)

Because a $22{,}906{,}841{,}771$-orbit table ($43.17$ GiB packed `uint16_t`) cannot fit in a proof assistant's kernel, `IsLuekerCert 10 4096 29404 W` is discharged externally by two completely separate zero-float exact-integer implementations (solved via our custom branchless $S_4 \times \mathbb{Z}_2$ double-coset exact-integer GPU solver, not evolutionary/MAP-Elites search):
1. **Deterministic CUDA GPU solver & verifier** (`scripts/lueker_k4_u16_gpu.cu`): exact `int64_t` verification over all $22{,}906{,}841{,}771$ orbits ($10.24\text{ s}$ in VRAM), confirming `R16 = 29404`, `pairs = 1,099,511,627,776 == 4^20`. Zero-initialized (`cudaMemset`) so every output byte is bit-deterministic across cold runs (verified bit-identical across two cold $h = 9$ runs: SHA-256 `a18cd73002b95eb0e91a2e7a136c85b46a73a8d969c2f112d250c85576a15f17`), and calibrated identically against $h = 5$ ([KS2009]), $h = 8$ ([H2024]), and $h = 9$ ([J2026b]).
2. **Independent pure-C++17 OpenMP CPU verifier** (`scripts/verify_and_polish_cpu.cpp`): zero CUDA, zero floating-point arithmetic; independently verifies all $22{,}906{,}841{,}771$ orbits (`R16 = 29404`, `max_d16 = 29520`, `pairs = 1,099,511,627,776 == 4^20`), audits $1{,}000{,}000$ un-quotiented random raw string pairs directly against $S_4 \times \mathbb{Z}_2$ symmetry and raw Bellman inequality (`sym_fails = 0`, `ineq_fails = 0`), and passes explicit `+1 ULP` corruption negative controls (`29404 -> 29388`, rejected).
3. **Standalone zero-dependency Python 3 stdlib verifier** (`scripts/verify_31b_exact.py`, runnable via `python3 -I`): verifies exact Burnside orbit counts, $h = 2$ full $256$-pair DP, exact `fractions.Fraction(2*29404, 16*4096+29404) == 14702/23735`, and 25 exact decimal digits.

## Reproducing

```bash
# 1. Build and check all Lean 4 proofs (requires Lean v4.35.0; zero sorry in Solution, zero native_decide)
lake build

# 2. Run standalone zero-dependency Python 3 stdlib verifier
python3 -I scripts/verify_31b_exact.py

# 3. One-command cold h = 10 deterministic GPU generation + independent CPU zero-float verification
#    (Requires >= 48 GB CUDA GPU for ~7.5 min VRAM solve + >= 48 GB host RAM for ~7 min CPU verify;
#     falls back to slower bit-identical zero-copy pinned host RAM if free VRAM < 43.2 GiB.)
bash scripts/reproduce_h10.sh
```

## License

Apache-2.0 (see `LICENSE`).
