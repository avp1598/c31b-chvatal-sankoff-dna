module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Analysis.Subadditive

/-!
# Four-Letter (DNA) Chvátal–Sankoff Constant ($C_{31b}$): Lower-Bound Challenge

Defines the longest common subsequence length `lcsLen`, the expected LCS length `expectedLCS n`
of two independent uniformly random four-letter strings of length `n`, the Chvátal–Sankoff
constant `chvatalSankoff4`, and the exact integer Lueker Bellman certificate predicates
`luekerGap`, `IsLuekerCert`, and `IsS4Z2Invariant`.

The compared theorems certify:
1. `QuenchCerts.tendsto_chvatalSankoff4`: Fekete convergence `expectedLCS n / n → chvatalSankoff4`.
2. `QuenchCerts.lueker_orbit_reduction`: `S_4 × ℤ_2` orbit reduction for exact integer Lueker tables.
3. `QuenchCerts.lueker_integer_lower_bound`: General exact integer Lueker lower-bound theorem
   `(2 * R16) / (16 * S + R16) ≤ chvatalSankoff4` for arbitrary lookahead `h ≥ 1`.
4. `QuenchCerts.c31b_h2_unconditional`: Unconditional kernel-verified `h = 2` instantiation
   `186 / 343 ≤ chvatalSankoff4` (zero `native_decide`).
5. `QuenchCerts.c31b_ge_u16_of_cert`, `QuenchCerts.c31b_ge_0619422_of_cert`,
   `QuenchCerts.c31b_h10_strictly_improves_j2026b_of_cert`, and
   `QuenchCerts.c31b_h10_strictly_improves_h2024_of_cert`: Exact rational bridges for our
   dual-verified `h = 10` (`22,906,841,771`-orbit, `SCALE = 4096`, `R16 = 29404`) certificate
   `14702 / 23735 = 0.619422793343...`.
-/

@[expose] public section

namespace QuenchCerts

open Finset BigOperators Filter
open scoped Topology

/-- Length of the longest common subsequence of two four-letter strings. -/
def lcsLen : List (Fin 4) → List (Fin 4) → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: u, b :: v =>
      if a = b then lcsLen u v + 1
      else max (lcsLen u (b :: v)) (lcsLen (a :: u) v)

/-- Expected LCS length of two independent uniformly random strings of length `n` over `Fin 4`. -/
noncomputable def expectedLCS (n : ℕ) : ℝ :=
  ((4 : ℝ) ^ (2 * n))⁻¹ *
    ∑ x : Fin n → Fin 4, ∑ y : Fin n → Fin 4, (lcsLen (List.ofFn x) (List.ofFn y) : ℝ)

/-- The four-letter (DNA) Chvátal–Sankoff constant `C_31b = lim_{n → ∞} E[λ_{n,4}] / n`. -/
noncomputable def chvatalSankoff4 : ℝ :=
  sSup ((fun n : ℕ => expectedLCS n / (n : ℝ)) '' Set.Ici 1)

/-- Shift a length-`h` lookahead window left by one symbol and append `a` at the end. -/
def shiftStr {h : ℕ} (s : Fin h → Fin 4) (a : Fin 4) : Fin h → Fin 4 :=
  fun i => if hi : i.val + 1 < h then s ⟨i.val + 1, hi⟩ else a

/-- Exact integer Lueker Bellman gap `d16(s, t)` at scale `S > 0`. -/
def luekerGap {h : ℕ} (hh : 0 < h)
    (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) (S : ℤ)
    (s t : Fin h → Fin 4) : ℤ :=
  if s ⟨0, hh⟩ = t ⟨0, hh⟩ then
    16 * S + (∑ a : Fin 4, ∑ b : Fin 4, W (shiftStr s a) (shiftStr t b)) - 16 * W s t
  else
    4 * (max (∑ a : Fin 4, W (shiftStr s a) t) (∑ b : Fin 4, W s (shiftStr t b)) - 4 * W s t)

/-- A valid swap-symmetric exact integer Lueker lower-bound certificate. -/
def IsLuekerCert {h : ℕ} (hh : 0 < h) (S R16 : ℤ)
    (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) : Prop :=
  0 < S ∧ 0 < R16 ∧
  (∀ s t, W s t = W t s) ∧
  (∀ s t, R16 ≤ luekerGap hh W S s t)

/-- Full `S_4 × ℤ_2` symmetry invariance of a potential table `W`. -/
def IsS4Z2Invariant {h : ℕ} (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) : Prop :=
  (∀ s t, W s t = W t s) ∧
  (∀ (σ : Equiv.Perm (Fin 4)) (s t : Fin h → Fin 4), W (σ ∘ s) (σ ∘ t) = W s t)

theorem tendsto_chvatalSankoff4 :
    Tendsto (fun n : ℕ => expectedLCS n / (n : ℝ)) atTop (𝓝 chvatalSankoff4) := by
  sorry

theorem lueker_orbit_reduction {h : ℕ} (hh : 0 < h) {S R16 : ℤ}
    {W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ}
    (hS : 0 < S) (hR : 0 < R16) (hInv : IsS4Z2Invariant W)
    (hOrb : ∀ s t : Fin h → Fin 4,
      ∃ (σ : Equiv.Perm (Fin 4)) (sw : Bool),
        R16 ≤ luekerGap hh W S
          (if sw then σ ∘ t else σ ∘ s)
          (if sw then σ ∘ s else σ ∘ t)) :
    IsLuekerCert hh S R16 W := by
  sorry

theorem lueker_integer_lower_bound {h : ℕ} (hh : 0 < h) {S R16 : ℤ}
    {W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ}
    (hCert : IsLuekerCert hh S R16 W) :
    (2 * (R16 : ℝ)) / (16 * (S : ℝ) + (R16 : ℝ)) ≤ chvatalSankoff4 := by
  sorry

theorem c31b_h2_unconditional : (186 : ℝ) / 343 ≤ chvatalSankoff4 := by
  sorry

theorem c31b_ge_u16_of_cert
    {W : (Fin 10 → Fin 4) → (Fin 10 → Fin 4) → ℤ}
    (hW : IsLuekerCert (by decide : 0 < 10) 4096 29404 W) :
    (14702 : ℝ) / 23735 ≤ chvatalSankoff4 := by
  sorry

theorem c31b_ge_0619422_of_cert
    {W : (Fin 10 → Fin 4) → (Fin 10 → Fin 4) → ℤ}
    (hW : IsLuekerCert (by decide : 0 < 10) 4096 29404 W) :
    (619422 : ℝ) / 1000000 ≤ chvatalSankoff4 := by
  sorry

theorem c31b_h10_strictly_improves_j2026b_of_cert
    {W : (Fin 10 → Fin 4) → (Fin 10 → Fin 4) → ℤ}
    (hW : IsLuekerCert (by decide : 0 < 10) 4096 29404 W) :
    (617356 : ℝ) / 1000000 * (1 + 3 / 1000) < chvatalSankoff4 := by
  sorry

theorem c31b_h10_strictly_improves_h2024_of_cert
    {W : (Fin 10 → Fin 4) → (Fin 10 → Fin 4) → ℤ}
    (hW : IsLuekerCert (by decide : 0 < 10) 4096 29404 W) :
    (614333 : ℝ) / 1000000 * (1 + 8 / 1000) < chvatalSankoff4 := by
  sorry

end QuenchCerts
