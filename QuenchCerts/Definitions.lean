module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Core Definitions for the Four-Letter Chvátal–Sankoff Constant ($C_{31b}$)

Defines the longest common subsequence length `lcsLen`, the expected LCS length `expectedLCS n`
of two independent uniformly random four-letter strings of length `n`, the Chvátal–Sankoff
constant `chvatalSankoff4`, and the exact integer Lueker Bellman certificate predicates
`luekerGap`, `IsLuekerCert`, and `IsS4Z2Invariant`.
-/

@[expose] public section

namespace QuenchCerts

open Finset BigOperators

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

/-- The four-letter (DNA) Chvátal–Sankoff constant `C_31b = lim_{n → ∞} E[λ_{n,4}] / n`,
    defined via Fekete's superadditive supremum (and proved to be the exact limit in
    `QuenchCerts.tendsto_chvatalSankoff4`). -/
noncomputable def chvatalSankoff4 : ℝ :=
  sSup ((fun n : ℕ => expectedLCS n / (n : ℝ)) '' Set.Ici 1)

/-- Shift a length-`h` lookahead window left by one symbol and append `a` at the end. -/
def shiftStr {h : ℕ} (s : Fin h → Fin 4) (a : Fin 4) : Fin h → Fin 4 :=
  fun i => if hi : i.val + 1 < h then s ⟨i.val + 1, hi⟩ else a

/-- Exact integer Lueker Bellman gap `d16(s, t)` at scale `S > 0` (zero floating-point error):
    - Matched (`s 0 = t 0`): `16 * S + ∑_{a,b} W(shift s a, shift t b) - 16 * W(s, t)`
    - Mismatched (`s 0 ≠ t 0`): `4 * (max (∑_a W(shift s a, t)) (∑_b W(s, shift t b)) - 4 * W(s, t))` -/
def luekerGap {h : ℕ} (hh : 0 < h)
    (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) (S : ℤ)
    (s t : Fin h → Fin 4) : ℤ :=
  if s ⟨0, hh⟩ = t ⟨0, hh⟩ then
    16 * S + (∑ a : Fin 4, ∑ b : Fin 4, W (shiftStr s a) (shiftStr t b)) - 16 * W s t
  else
    4 * (max (∑ a : Fin 4, W (shiftStr s a) t) (∑ b : Fin 4, W s (shiftStr t b)) - 4 * W s t)

/-- A valid swap-symmetric exact integer Lueker lower-bound certificate with scale `S > 0`
    and uniform Bellman gap `R16 > 0`. -/
def IsLuekerCert {h : ℕ} (hh : 0 < h) (S R16 : ℤ)
    (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) : Prop :=
  0 < S ∧ 0 < R16 ∧
  (∀ s t, W s t = W t s) ∧
  (∀ s t, R16 ≤ luekerGap hh W S s t)

/-- Full `S_4 × ℤ_2` symmetry invariance of a potential table `W`:
    invariant under swapping `(s, t)` and under simultaneous alphabet permutations `σ ∈ S_4`. -/
def IsS4Z2Invariant {h : ℕ} (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) : Prop :=
  (∀ s t, W s t = W t s) ∧
  (∀ (σ : Equiv.Perm (Fin 4)) (s t : Fin h → Fin 4), W (σ ∘ s) (σ ∘ t) = W s t)

end QuenchCerts
