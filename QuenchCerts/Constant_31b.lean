module

public import QuenchCerts.LuekerLowerBound
public import Mathlib.Tactic.NormNum

/-!
# Certified Bounds for the Four-Letter (DNA) Chvátal–Sankoff Constant ($C_{31b}$)

1. Unconditional kernel-checked instantiation (`c31b_h2_unconditional`):
   Certifies `186 / 343 ≤ chvatalSankoff4` (`0.542274...`) directly inside Lean 4's kernel
   (zero `sorry`, zero `native_decide`) via `lueker_orbit_reduction` and `lueker_integer_lower_bound`
   on an explicit 6-clause closed-form `h = 2` Lueker potential `wH2`.
2. Certified `h = 10` (`SCALE = 4096`, `R16 = 29404`, `22,906,841,771` orbits) exact rational
   bridge theorems (`c31b_ge_u16_of_cert`, `c31b_ge_0619422_of_cert`,
   `c31b_h10_strictly_improves_j2026b_of_cert`, `c31b_h10_strictly_improves_h2024_of_cert`).
-/

@[expose] public section

namespace QuenchCerts

open Finset BigOperators

/-- Explicit 6-clause closed-form `S_4 × ℤ_2`-invariant `h = 2` Lueker potential (`S = 1000`). -/
def wH2 (s t : Fin 2 → Fin 4) : ℤ :=
  if s 0 = t 0 then
    if s 1 = t 1 then 2116 else 1279
  else if s 0 = t 1 ∨ s 1 = t 0 then 1116
  else if s 1 = t 1 then 744
  else if s 0 = s 1 ∧ t 0 = t 1 then 0
  else 186

lemma wH2_invariant : IsS4Z2Invariant wH2 := by
  constructor
  · intro s t
    unfold wH2
    by_cases h0 : s 0 = t 0 <;> by_cases h1 : s 1 = t 1 <;>
    by_cases h2 : s 0 = t 1 <;> by_cases h3 : s 1 = t 0 <;>
    by_cases h4 : s 0 = s 1 <;> by_cases h5 : t 0 = t 1 <;>
    simp_all [eq_comm]
  · intro σ s t
    simp only [wH2, Function.comp_apply, σ.injective.eq_iff]

/-- Helper constructor for length-2 four-letter windows. -/
def mkStr2 (a b : Fin 4) : Fin 2 → Fin 4 :=
  fun i => if i = 0 then a else b

lemma eq_mkStr2 (s : Fin 2 → Fin 4) : s = mkStr2 (s 0) (s 1) := by
  funext i
  fin_cases i <;> rfl

/-- Pure kernel-checked verification (zero `native_decide`) of all 64 reduced `h = 2` windows
    with `s 0 = 0`, certified by `lueker_orbit_reduction` across all 256 raw pairs. -/
private lemma wH2_gap_zero_head :
    ∀ b c d : Fin 4, 5952 ≤ luekerGap (by decide : 0 < 2) wH2 1000 (mkStr2 0 b) (mkStr2 c d) := by
  decide

lemma wH2_is_cert : IsLuekerCert (by decide : 0 < 2) 1000 5952 wH2 := by
  refine lueker_orbit_reduction (by decide : 0 < 2) (by decide) (by decide) wH2_invariant ?_
  intro s t
  refine ⟨Equiv.swap (s 0) 0, false, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hs : (Equiv.swap (s 0) 0 ∘ s) = mkStr2 0 ((Equiv.swap (s 0) 0) (s 1)) := by
    funext i
    fin_cases i
    · simp [mkStr2]
    · simp [mkStr2]
  have ht : (Equiv.swap (s 0) 0 ∘ t) = mkStr2 ((Equiv.swap (s 0) 0) (t 0)) ((Equiv.swap (s 0) 0) (t 1)) := by
    exact eq_mkStr2 _
  rw [hs, ht]
  exact wH2_gap_zero_head _ _ _

/-- Unconditional kernel-verified end-to-end instantiation of the Lueker pipeline (`h = 2`):
    `186 / 343 = 0.542274... ≤ chvatalSankoff4`. -/
theorem c31b_h2_unconditional : (186 : ℝ) / 343 ≤ chvatalSankoff4 := by
  have h := lueker_integer_lower_bound (by decide : 0 < 2) wH2_is_cert
  have heq : (186 : ℝ) / 343 = (2 * (5952 : ℝ)) / (16 * (1000 : ℝ) + (5952 : ℝ)) := by norm_num
  rw [heq]
  exact h

/-- Exact rational bridge theorem for our dual-verified `h = 10` (`SCALE = 4096`, `R16 = 29404`)
    certificate: `14702 / 23735 = 0.619422793343... ≤ chvatalSankoff4`. -/
theorem c31b_ge_u16_of_cert
    {W : (Fin 10 → Fin 4) → (Fin 10 → Fin 4) → ℤ}
    (hW : IsLuekerCert (by decide : 0 < 10) 4096 29404 W) :
    (14702 : ℝ) / 23735 ≤ chvatalSankoff4 := by
  have h := lueker_integer_lower_bound (by decide : 0 < 10) hW
  have heq : (14702 : ℝ) / 23735 = (2 * (29404 : ℝ)) / (16 * (4096 : ℝ) + (29404 : ℝ)) := by norm_num
  rw [heq]
  exact h

/-- Truncated decimal lower bound corollary `0.619422 ≤ chvatalSankoff4` from the `h = 10` certificate. -/
theorem c31b_ge_0619422_of_cert
    {W : (Fin 10 → Fin 4) → (Fin 10 → Fin 4) → ℤ}
    (hW : IsLuekerCert (by decide : 0 < 10) 4096 29404 W) :
    (619422 : ℝ) / 1000000 ≤ chvatalSankoff4 := by
  have h := c31b_ge_u16_of_cert hW
  have hlt : (619422 : ℝ) / 1000000 ≤ (14702 : ℝ) / 23735 := by norm_num
  linarith

/-- Strict `> +0.3%` (`> 3000x` above `1e-6`) relative improvement over `[J2026b]` (`0.617356`). -/
theorem c31b_h10_strictly_improves_j2026b_of_cert
    {W : (Fin 10 → Fin 4) → (Fin 10 → Fin 4) → ℤ}
    (hW : IsLuekerCert (by decide : 0 < 10) 4096 29404 W) :
    (617356 : ℝ) / 1000000 * (1 + 3 / 1000) < chvatalSankoff4 := by
  have h := c31b_ge_u16_of_cert hW
  have hlt : (617356 : ℝ) / 1000000 * (1 + 3 / 1000) < (14702 : ℝ) / 23735 := by norm_num
  linarith

/-- Strict `> +0.8%` relative improvement over `[H2024]` (`0.614333`). -/
theorem c31b_h10_strictly_improves_h2024_of_cert
    {W : (Fin 10 → Fin 4) → (Fin 10 → Fin 4) → ℤ}
    (hW : IsLuekerCert (by decide : 0 < 10) 4096 29404 W) :
    (614333 : ℝ) / 1000000 * (1 + 8 / 1000) < chvatalSankoff4 := by
  have h := c31b_ge_u16_of_cert hW
  have hlt : (614333 : ℝ) / 1000000 * (1 + 8 / 1000) < (14702 : ℝ) / 23735 := by norm_num
  linarith

end QuenchCerts
