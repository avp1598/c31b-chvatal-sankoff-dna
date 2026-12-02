module

public import QuenchCerts.LcsBasics

/-!
# General Exact Integer Lueker Lower-Bound Theorem and `S_4 × ℤ_2` Orbit Reduction

Proves two general unconditional theorems (zero `sorry`, zero `native_decide`, standard Lean
axioms `[propext, Classical.choice, Quot.sound]` only):

1. `QuenchCerts.lueker_orbit_reduction`:
   If `W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ` is invariant under alphabet permutations
   `σ ∈ S_4` and string swapping `(s, t) ↦ (t, s)`, then `luekerGap hh W S` is invariant under
   `S_4 × ℤ_2`. Checking `R16 ≤ luekerGap` on a single representative per orbit therefore
   certifies all `4^(2h)` string pairs.

2. `QuenchCerts.lueker_integer_lower_bound`:
   For any `h ≥ 1`, any `S > 0`, `R16 > 0`, and any swap-symmetric integer potential table `W`
   satisfying `R16 ≤ luekerGap hh W S s t` for all `(s, t)`,
   $$\frac{2 R_{16}}{16 S + R_{16}} \le C_{31b}.$$

The proof uses elementary finite-combinatorial stopping-time renewal blocks with anti-symmetric
lexicographic tie-breaking (requiring zero measure theory or ergodic theory).
-/

@[expose] public section

namespace QuenchCerts

open Finset BigOperators

/-! ## Section 1: `S_4 × ℤ_2` Orbit-Reduction Lemma -/

lemma shiftStr_comp {h : ℕ} (σ : Equiv.Perm (Fin 4)) (s : Fin h → Fin 4) (a : Fin 4) :
    shiftStr (σ ∘ s) (σ a) = σ ∘ shiftStr s a := by
  funext i
  simp only [Function.comp_apply, shiftStr]
  split_ifs <;> rfl

lemma luekerGap_perm {h : ℕ} (hh : 0 < h)
    {W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ} {S : ℤ}
    (hW : IsS4Z2Invariant W) (σ : Equiv.Perm (Fin 4)) (s t : Fin h → Fin 4) :
    luekerGap hh W S (σ ∘ s) (σ ∘ t) = luekerGap hh W S s t := by
  unfold luekerGap
  have hhead : (σ ∘ s) ⟨0, hh⟩ = (σ ∘ t) ⟨0, hh⟩ ↔ s ⟨0, hh⟩ = t ⟨0, hh⟩ := by
    simp [Function.comp_apply]
  simp only [hhead, hW.2 σ s t]
  split_ifs
  · congr 2
    rw [← Fintype.sum_equiv σ (fun a => ∑ b : Fin 4, W (shiftStr s a) (shiftStr t b))
          (fun a => ∑ b : Fin 4, W (shiftStr (σ ∘ s) a) (shiftStr (σ ∘ t) b))]
    intro a
    rw [← Fintype.sum_equiv σ (fun b => W (shiftStr s a) (shiftStr t b))
          (fun b => W (shiftStr (σ ∘ s) (σ a)) (shiftStr (σ ∘ t) b))]
    intro b
    rw [shiftStr_comp, shiftStr_comp, hW.2 σ]
  · congr 2
    congr 1
    · rw [← Fintype.sum_equiv σ (fun a => W (shiftStr s a) t)
            (fun a => W (shiftStr (σ ∘ s) a) (σ ∘ t))]
      intro a
      rw [shiftStr_comp, hW.2 σ]
    · rw [← Fintype.sum_equiv σ (fun b => W s (shiftStr t b))
            (fun b => W (σ ∘ s) (shiftStr (σ ∘ t) b))]
      intro b
      rw [shiftStr_comp, hW.2 σ]

lemma luekerGap_swap {h : ℕ} (hh : 0 < h)
    {W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ} {S : ℤ}
    (hSym : ∀ s t, W s t = W t s) (s t : Fin h → Fin 4) :
    luekerGap hh W S t s = luekerGap hh W S s t := by
  unfold luekerGap
  have hhead : t ⟨0, hh⟩ = s ⟨0, hh⟩ ↔ s ⟨0, hh⟩ = t ⟨0, hh⟩ := eq_comm
  simp only [hhead, hSym t s]
  split_ifs
  · congr 2
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    exact hSym _ _
  · congr 2
    rw [max_comm]
    congr 1
    · apply Finset.sum_congr rfl; intro a _; exact hSym _ _
    · apply Finset.sum_congr rfl; intro b _; exact hSym _ _

/-- **`S_4 × ℤ_2` Orbit-Reduction Theorem**: If `W` is `S_4 × ℤ_2`-invariant and every string pair
    `(s, t)` lies in the orbit of a representative satisfying `R16 ≤ luekerGap`, then `W` is a
    valid full Lueker certificate across all `4^(2h)` string pairs. -/
theorem lueker_orbit_reduction {h : ℕ} (hh : 0 < h) {S R16 : ℤ}
    {W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ}
    (hS : 0 < S) (hR : 0 < R16) (hInv : IsS4Z2Invariant W)
    (hOrb : ∀ s t : Fin h → Fin 4,
      ∃ (σ : Equiv.Perm (Fin 4)) (sw : Bool),
        R16 ≤ luekerGap hh W S
          (if sw then σ ∘ t else σ ∘ s)
          (if sw then σ ∘ s else σ ∘ t)) :
    IsLuekerCert hh S R16 W := by
  refine ⟨hS, hR, hInv.1, fun s t => ?_⟩
  obtain ⟨σ, sw, hrep⟩ := hOrb s t
  cases sw
  · simpa [luekerGap_perm hh hInv σ s t] using hrep
  · simpa [luekerGap_swap hh hInv.1, luekerGap_perm hh hInv σ s t] using hrep

/-! ## Section 2: Anti-symmetric greedy lookahead steps and renewal blocks -/

/-- Strict lexicographic comparison on equal-length lists over `Fin 4`. -/
def listLt : List (Fin 4) → List (Fin 4) → Bool
  | [], _ => false
  | _, [] => false
  | a :: u, b :: v => if a = b then listLt u v else decide (a < b)

lemma listLt_antisymm :
    ∀ (u v : List (Fin 4)), u.length = v.length → u ≠ v → listLt v u = !listLt u v
  | [], [], _, hne => absurd rfl hne
  | a :: u, b :: v, hlen, hne => by
      simp only [listLt]
      by_cases hab : a = b
      · subst hab
        have huv : u ≠ v := fun h => hne (by rw [h])
        have hlen' : u.length = v.length := by simpa using hlen
        simpa using listLt_antisymm u v hlen' huv
      · have hba : b ≠ a := Ne.symm hab
        simp only [hab, hba, ↓reduceIte]
        have hlt : b < a ↔ ¬ (a < b) := by
          constructor
          · intro h; exact not_lt_of_gt h
          · intro h; exact lt_of_le_of_ne (le_of_not_gt h) hba
        cases h : decide (a < b)
        · have hna : ¬ (a < b) := of_decide_eq_false h
          have hba_lt : b < a := hlt.mpr hna
          simp [decide_eq_true hba_lt]
        · have ha : a < b := of_decide_eq_true h
          have hnba : ¬ (b < a) := not_lt_of_gt ha
          simp [decide_eq_false hnba]

/-- Anti-symmetric greedy tie-breaking rule on mismatched windows `(s, t)`. -/
def chooseX {h : ℕ} (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ)
    (s t : Fin h → Fin 4) : Bool :=
  let rx := ∑ a : Fin 4, W (shiftStr s a) t
  let ry := ∑ b : Fin 4, W s (shiftStr t b)
  if ry < rx then true
  else if rx < ry then false
  else listLt (List.ofFn s) (List.ofFn t)

lemma chooseX_swap {h : ℕ} (hh : 0 < h) {W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ}
    (hSym : ∀ s t, W s t = W t s) {s t : Fin h → Fin 4} (hne : s ⟨0, hh⟩ ≠ t ⟨0, hh⟩) :
    chooseX W t s = !chooseX W s t := by
  unfold chooseX
  have h1 : (∑ a : Fin 4, W (shiftStr t a) s) = ∑ b : Fin 4, W s (shiftStr t b) := by
    apply Finset.sum_congr rfl; intro a _; exact hSym _ _
  have h2 : (∑ b : Fin 4, W t (shiftStr s b)) = ∑ a : Fin 4, W (shiftStr s a) t := by
    apply Finset.sum_congr rfl; intro b _; exact hSym _ _
  rw [h1, h2]
  set rx := ∑ a : Fin 4, W (shiftStr s a) t
  set ry := ∑ b : Fin 4, W s (shiftStr t b)
  by_cases hgt : ry < rx
  · have hlt : ¬ (rx < ry) := not_lt_of_gt hgt
    simp [hgt, hlt]
  · by_cases hlt : rx < ry
    · simp [hgt, hlt]
    · simp only [hgt, hlt, ↓reduceIte]
      have hst : List.ofFn s ≠ List.ofFn t := by
        intro heq
        have hfn : s = t := List.ofFn_injective heq
        exact hne (by rw [hfn])
      exact listLt_antisymm (List.ofFn s) (List.ofFn t) (by simp) hst

lemma chooseX_eq_true_max {h : ℕ} (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ)
    (s t : Fin h → Fin 4) (hc : chooseX W s t = true) :
    max (∑ a : Fin 4, W (shiftStr s a) t) (∑ b : Fin 4, W s (shiftStr t b)) =
      ∑ a : Fin 4, W (shiftStr s a) t := by
  unfold chooseX at hc
  set rx := ∑ a : Fin 4, W (shiftStr s a) t
  set ry := ∑ b : Fin 4, W s (shiftStr t b)
  by_cases hgt : ry < rx
  · exact max_eq_left (le_of_lt hgt)
  · by_cases hlt : rx < ry
    · simp [hgt, hlt] at hc
    · have heq : rx = ry := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      rw [heq, max_self]

lemma chooseX_eq_false_max {h : ℕ} (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ)
    (s t : Fin h → Fin 4) (hc : chooseX W s t = false) :
    max (∑ a : Fin 4, W (shiftStr s a) t) (∑ b : Fin 4, W s (shiftStr t b)) =
      ∑ b : Fin 4, W s (shiftStr t b) := by
  unfold chooseX at hc
  set rx := ∑ a : Fin 4, W (shiftStr s a) t
  set ry := ∑ b : Fin 4, W s (shiftStr t b)
  by_cases hgt : ry < rx
  · simp [hgt] at hc
  · exact max_eq_right (le_of_not_gt hgt)

/-- Output of running `k` greedy lookahead steps from `(s, t)` on remaining streams `(u, v)`. -/
structure StepRes (h : ℕ) where
  m  : ℕ
  dx : ℕ
  dy : ℕ
  s' : Fin h → Fin 4
  t' : Fin h → Fin 4
  u' : List (Fin 4)
  v' : List (Fin 4)

/-- Deterministic `k`-step lookahead matching automaton driven by potential `W`. -/
def runSteps {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) :
    ℕ → (Fin h → Fin 4) → (Fin h → Fin 4) → List (Fin 4) → List (Fin 4) → StepRes h
  | 0, s, t, u, v => ⟨0, 0, 0, s, t, u, v⟩
  | k + 1, s, t, u, v =>
      if s ⟨0, hh⟩ = t ⟨0, hh⟩ then
        match u, v with
        | a :: u₁, b :: v₁ =>
            let r := runSteps hh W k (shiftStr s a) (shiftStr t b) u₁ v₁
            ⟨r.m + 1, r.dx + 1, r.dy + 1, r.s', r.t', r.u', r.v'⟩
        | _, _ => ⟨0, 0, 0, s, t, u, v⟩
      else if chooseX W s t then
        match u with
        | a :: u₁ =>
            let r := runSteps hh W k (shiftStr s a) t u₁ v
            ⟨r.m, r.dx + 1, r.dy, r.s', r.t', r.u', r.v'⟩
        | [] => ⟨0, 0, 0, s, t, u, v⟩
      else
        match v with
        | b :: v₁ =>
            let r := runSteps hh W k s (shiftStr t b) u v₁
            ⟨r.m, r.dx, r.dy + 1, r.s', r.t', r.u', r.v'⟩
        | [] => ⟨0, 0, 0, s, t, u, v⟩

lemma runSteps_dx_le {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) :
    ∀ k s t u v, (runSteps hh W k s t u v).dx ≤ k
  | 0, _, _, _, _ => le_rfl
  | k + 1, s, t, u, v => by
      simp only [runSteps]
      split_ifs
      · cases u with
        | nil => simp
        | cons a u₁ =>
          cases v with
          | nil => simp
          | cons b v₁ =>
            have := runSteps_dx_le hh W k (shiftStr s a) (shiftStr t b) u₁ v₁
            dsimp; omega
      · cases u with
        | nil => simp
        | cons a u₁ =>
          have := runSteps_dx_le hh W k (shiftStr s a) t u₁ v
          dsimp; omega
      · cases v with
        | nil => simp
        | cons b v₁ =>
          have := runSteps_dx_le hh W k s (shiftStr t b) u v₁
          dsimp; omega

lemma runSteps_dy_le {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) :
    ∀ k s t u v, (runSteps hh W k s t u v).dy ≤ k
  | 0, _, _, _, _ => le_rfl
  | k + 1, s, t, u, v => by
      simp only [runSteps]
      split_ifs
      · cases u with
        | nil => simp
        | cons a u₁ =>
          cases v with
          | nil => simp
          | cons b v₁ =>
            have := runSteps_dy_le hh W k (shiftStr s a) (shiftStr t b) u₁ v₁
            dsimp; omega
      · cases u with
        | nil => simp
        | cons a u₁ =>
          have := runSteps_dy_le hh W k (shiftStr s a) t u₁ v
          dsimp; omega
      · cases v with
        | nil => simp
        | cons b v₁ =>
          have := runSteps_dy_le hh W k s (shiftStr t b) u v₁
          dsimp; omega

lemma runSteps_dx_add_dy {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) :
    ∀ k s t u v, k ≤ u.length → k ≤ v.length →
      (runSteps hh W k s t u v).dx + (runSteps hh W k s t u v).dy =
        k + (runSteps hh W k s t u v).m
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, s, t, u, v, hu, hv => by
      simp only [runSteps]
      split_ifs
      · cases u with
        | nil => simp at hu
        | cons a u₁ =>
          cases v with
          | nil => simp at hv
          | cons b v₁ =>
            have ih := runSteps_dx_add_dy hh W k (shiftStr s a) (shiftStr t b) u₁ v₁
              (by simpa using hu) (by simpa using hv)
            dsimp; omega
      · cases u with
        | nil => simp at hu
        | cons a u₁ =>
          have ih := runSteps_dx_add_dy hh W k (shiftStr s a) t u₁ v
            (by simpa using hu) (by omega)
          dsimp; omega
      · cases v with
        | nil => simp at hv
        | cons b v₁ =>
          have ih := runSteps_dx_add_dy hh W k s (shiftStr t b) u v₁
            (by omega) (by simpa using hv)
          dsimp; omega

lemma runSteps_rem_eq {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) :
    ∀ k s t u v, k ≤ u.length → k ≤ v.length →
      let r := runSteps hh W k s t u v
      u = u.take r.dx ++ r.u' ∧ v = v.take r.dy ++ r.v' ∧
        r.u'.length = u.length - r.dx ∧ r.v'.length = v.length - r.dy
  | 0, _, _, u, v, _, _ => by simp [runSteps]
  | k + 1, s, t, u, v, hu, hv => by
      simp only [runSteps]
      split_ifs
      · cases u with
        | nil => simp at hu
        | cons a u₁ =>
          cases v with
          | nil => simp at hv
          | cons b v₁ =>
            have ih := runSteps_rem_eq hh W k (shiftStr s a) (shiftStr t b) u₁ v₁
              (by simpa using hu) (by simpa using hv)
            dsimp at ih ⊢
            exact ⟨congrArg (a :: ·) ih.1, congrArg (b :: ·) ih.2.1, by omega, by omega⟩
      · cases u with
        | nil => simp at hu
        | cons a u₁ =>
          have ih := runSteps_rem_eq hh W k (shiftStr s a) t u₁ v
            (by simpa using hu) (by omega)
          dsimp at ih ⊢
          exact ⟨congrArg (a :: ·) ih.1, ih.2.1, by omega, ih.2.2.2⟩
      · cases v with
        | nil => simp at hv
        | cons b v₁ =>
          have ih := runSteps_rem_eq hh W k s (shiftStr t b) u v₁
            (by omega) (by simpa using hv)
          dsimp at ih ⊢
          exact ⟨ih.1, congrArg (b :: ·) ih.2.1, ih.2.2.1, by omega⟩

lemma ofFn_append_cons {h : ℕ} (hh : 0 < h) (s : Fin h → Fin 4) (a : Fin 4) (u : List (Fin 4)) :
    List.ofFn s ++ (a :: u) = s ⟨0, hh⟩ :: (List.ofFn (shiftStr s a) ++ u) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    cases i with
    | zero =>
      have h0 : 0 < (List.ofFn s).length := by simp [hh]
      rw [List.getElem_append_left h0]
      simp
    | succ j =>
      simp only [List.getElem_cons_succ]
      by_cases hj : j + 1 < h
      · have hL : j + 1 < (List.ofFn s).length := by simpa using hj
        have hR : j < (List.ofFn (shiftStr s a)).length := by simp; omega
        rw [List.getElem_append_left hL, List.getElem_append_left hR]
        simp [shiftStr, hj]
      · by_cases hjh : j + 1 = h
        · have hL : ¬ (j + 1 < (List.ofFn s).length) := by simp; omega
          have hR : j < (List.ofFn (shiftStr s a)).length := by simp; omega
          rw [List.getElem_append_right (by simp; omega), List.getElem_append_left hR]
          simp [shiftStr, hj, show j + 1 - h = 0 by omega]
        · have hL : (List.ofFn s).length ≤ j + 1 := by simp; omega
          have hR : (List.ofFn (shiftStr s a)).length ≤ j := by simp; omega
          rw [List.getElem_append_right hL, List.getElem_append_right hR]
          have hsub : j + 1 - h = (j - h) + 1 := by omega
          simp only [List.length_ofFn, hsub, List.getElem_cons_succ]

lemma runSteps_subseq {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) :
    ∀ k s t u v, k ≤ u.length → k ≤ v.length →
      let r := runSteps hh W k s t u v
      ∃ c : List (Fin 4),
        c.length = r.m ∧
        List.Sublist c ((List.ofFn s ++ u).take (r.dx + h)) ∧
        List.Sublist c ((List.ofFn t ++ v).take (r.dy + h))
  | 0, s, t, u, v, _, _ =>
      ⟨[], rfl, List.nil_sublist _, List.nil_sublist _⟩
  | k + 1, s, t, u, v, hu, hv => by
      simp only [runSteps]
      split_ifs with hhead hch
      · cases u with
        | nil => simp at hu
        | cons a u₁ =>
          cases v with
          | nil => simp at hv
          | cons b v₁ =>
            obtain ⟨c, hlen, hcu, hcv⟩ := runSteps_subseq hh W k (shiftStr s a) (shiftStr t b) u₁ v₁
              (by simpa using hu) (by simpa using hv)
            dsimp at hlen hcu hcv ⊢
            refine ⟨s ⟨0, hh⟩ :: c, by simp [hlen], ?_, ?_⟩
            · rw [ofFn_append_cons hh s a u₁,
                  show (runSteps hh W k (shiftStr s a) (shiftStr t b) u₁ v₁).dx + 1 + h =
                    ((runSteps hh W k (shiftStr s a) (shiftStr t b) u₁ v₁).dx + h) + 1 by omega,
                  List.take_succ_cons]
              exact List.Sublist.cons_cons _ hcu
            · rw [ofFn_append_cons hh t b v₁, ← hhead,
                  show (runSteps hh W k (shiftStr s a) (shiftStr t b) u₁ v₁).dy + 1 + h =
                    ((runSteps hh W k (shiftStr s a) (shiftStr t b) u₁ v₁).dy + h) + 1 by omega,
                  List.take_succ_cons]
              exact List.Sublist.cons_cons _ hcv
      · cases u with
        | nil => simp at hu
        | cons a u₁ =>
          obtain ⟨c, hlen, hcu, hcv⟩ := runSteps_subseq hh W k (shiftStr s a) t u₁ v
            (by simpa using hu) (by omega)
          dsimp at hlen hcu hcv ⊢
          refine ⟨c, hlen, ?_, hcv⟩
          rw [ofFn_append_cons hh s a u₁,
              show (runSteps hh W k (shiftStr s a) t u₁ v).dx + 1 + h =
                ((runSteps hh W k (shiftStr s a) t u₁ v).dx + h) + 1 by omega,
              List.take_succ_cons]
          exact List.Sublist.cons _ hcu
      · cases v with
        | nil => simp at hv
        | cons b v₁ =>
          obtain ⟨c, hlen, hcu, hcv⟩ := runSteps_subseq hh W k s (shiftStr t b) u v₁
            (by omega) (by simpa using hv)
          dsimp at hlen hcu hcv ⊢
          refine ⟨c, hlen, hcu, ?_⟩
          rw [ofFn_append_cons hh t b v₁,
              show (runSteps hh W k s (shiftStr t b) u v₁).dy + 1 + h =
                ((runSteps hh W k s (shiftStr t b) u v₁).dy + h) + 1 by omega,
              List.take_succ_cons]
          exact List.Sublist.cons _ hcv

lemma runSteps_swap {h : ℕ} (hh : 0 < h) {W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ}
    (hSym : ∀ s t, W s t = W t s) :
    ∀ k s t u v,
      let r1 := runSteps hh W k s t u v
      let r2 := runSteps hh W k t s v u
      r2.m = r1.m ∧ r2.dx = r1.dy ∧ r2.dy = r1.dx ∧
        r2.s' = r1.t' ∧ r2.t' = r1.s' ∧ r2.u' = r1.v' ∧ r2.v' = r1.u'
  | 0, _, _, _, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | k + 1, s, t, u, v => by
      dsimp only
      by_cases hhead : s ⟨0, hh⟩ = t ⟨0, hh⟩
      · unfold runSteps
        simp only [hhead, ↓reduceIte]
        cases u with
        | nil => cases v <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | cons a u₁ =>
          cases v with
          | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | cons b v₁ =>
            have ih := runSteps_swap hh hSym k (shiftStr s a) (shiftStr t b) u₁ v₁
            dsimp at ih ⊢
            exact ⟨by omega, by omega, by omega, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2⟩
      · have hhead' : t ⟨0, hh⟩ ≠ s ⟨0, hh⟩ := Ne.symm hhead
        have hch := chooseX_swap hh hSym hhead
        cases hcx : chooseX W s t
        · have hcx' : chooseX W t s = true := by rw [hch, hcx]; rfl
          unfold runSteps
          simp only [hhead, hhead', hcx, hcx', ↓reduceIte, Bool.false_eq_true]
          cases v with
          | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | cons b v₁ =>
            have ih := runSteps_swap hh hSym k s (shiftStr t b) u v₁
            dsimp at ih ⊢
            exact ⟨ih.1, by omega, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2⟩
        · have hcx' : chooseX W t s = false := by rw [hch, hcx]; rfl
          unfold runSteps
          simp only [hhead, hhead', hcx, hcx', ↓reduceIte, Bool.false_eq_true]
          cases u with
          | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | cons a u₁ =>
            have ih := runSteps_swap hh hSym k (shiftStr s a) t u₁ v
            dsimp at ih ⊢
            exact ⟨ih.1, ih.2.1, by omega, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2⟩

/-! ## Section 3: Master Stopping-Time Factorization Theorem (`avgL_runSteps`) -/

/-- Exact finite-sum stopping-time factorization for `runSteps`:
    the suffix `(r.u', r.v')` remaining after `k` steps is uniformly distributed of length
    `(nx - r.dx, ny - r.dy)` and independent of the prefix outputs `(r.m, r.dx, r.dy, r.s', r.t')`. -/
lemma avgL_runSteps {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) :
    ∀ (k nx ny : ℕ), k ≤ nx → k ≤ ny →
      ∀ (s t : Fin h → Fin 4)
        (G : ℕ → ℕ → ℕ → (Fin h → Fin 4) → (Fin h → Fin 4) → List (Fin 4) → List (Fin 4) → ℝ),
        avgL nx ny (fun u v =>
          let r := runSteps hh W k s t u v
          G r.m r.dx r.dy r.s' r.t' r.u' r.v') =
        avgL k k (fun u₀ v₀ =>
          let r := runSteps hh W k s t u₀ v₀
          avgL (nx - r.dx) (ny - r.dy) (fun u' v' => G r.m r.dx r.dy r.s' r.t' u' v'))
  | 0, nx, ny, _, _, s, t, G => by
      simp [runSteps, avgL_zero_zero]
  | k + 1, nx, ny, hnx, hny, s, t, G => by
      obtain ⟨nx', rfl⟩ : ∃ nx', nx = nx' + 1 := ⟨nx - 1, by omega⟩
      obtain ⟨ny', rfl⟩ : ∃ ny', ny = ny' + 1 := ⟨ny - 1, by omega⟩
      have hnx' : k ≤ nx' := by omega
      have hny' : k ≤ ny' := by omega
      by_cases hhead : s ⟨0, hh⟩ = t ⟨0, hh⟩
      · rw [avgL_succ_succ nx' ny', avgL_succ_succ k k]
        congr 1
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        simp only [runSteps, hhead, ↓reduceIte]
        have ih := avgL_runSteps hh W k nx' ny' hnx' hny' (shiftStr s a) (shiftStr t b)
          (fun m dx dy s' t' u' v' => G (m + 1) (dx + 1) (dy + 1) s' t' u' v')
        simpa [Nat.succ_sub_succ] using ih
      · by_cases hch : chooseX W s t = true
        · rw [avgL_succ_left nx' (ny' + 1), avgL_succ_left k (k + 1)]
          congr 1
          apply Finset.sum_congr rfl; intro a _
          simp only [runSteps, hhead, hch, ↓reduceIte]
          have ih := avgL_runSteps hh W k nx' (ny' + 1) hnx' (by omega) (shiftStr s a) t
            (fun m dx dy s' t' u' v' => G m (dx + 1) dy s' t' u' v')
          rw [ih]
          -- Right side has `avgL k (k + 1)` vs `avgL k k`; apply `avgL_runSteps` with `nx = k, ny = k + 1`!
          have hdrop := avgL_runSteps hh W k k (k + 1) le_rfl (by omega) (shiftStr s a) t
            (fun m dx dy s' t' _ _ =>
              avgL (nx' + 1 - (dx + 1)) (ny' + 1 - dy) (fun u' v' => G m (dx + 1) dy s' t' u' v'))
          symm
          calc avgL k (k + 1) (fun u₀ v₀ =>
                let r := runSteps hh W k (shiftStr s a) t u₀ v₀
                avgL (nx' + 1 - (r.dx + 1)) (ny' + 1 - r.dy)
                  (fun u' v' => G r.m (r.dx + 1) r.dy r.s' r.t' u' v'))
              = avgL k k (fun u₀ v₀ =>
                  let r := runSteps hh W k (shiftStr s a) t u₀ v₀
                  avgL (k - r.dx) (k + 1 - r.dy) (fun _ _ =>
                    avgL (nx' + 1 - (r.dx + 1)) (ny' + 1 - r.dy)
                      (fun u' v' => G r.m (r.dx + 1) r.dy r.s' r.t' u' v'))) := hdrop
            _ = avgL k k (fun u₀ v₀ =>
                  let r := runSteps hh W k (shiftStr s a) t u₀ v₀
                  avgL (nx' - r.dx) (ny' + 1 - r.dy)
                    (fun u' v' => G r.m (r.dx + 1) r.dy r.s' r.t' u' v')) := by
                apply avgL_congr k k; intro u₀ v₀ _ _
                simp only [avgL_const, Nat.succ_sub_succ]
        · rw [avgL_succ_right (nx' + 1) ny', avgL_succ_right (k + 1) k]
          congr 1
          apply Finset.sum_congr rfl; intro b _
          simp only [runSteps, hhead, hch, ↓reduceIte, Bool.false_eq_true]
          have ih := avgL_runSteps hh W k (nx' + 1) ny' (by omega) hny' s (shiftStr t b)
            (fun m dx dy s' t' u' v' => G m dx (dy + 1) s' t' u' v')
          rw [ih]
          have hdrop := avgL_runSteps hh W k (k + 1) k (by omega) le_rfl s (shiftStr t b)
            (fun m dx dy s' t' _ _ =>
              avgL (nx' + 1 - dx) (ny' + 1 - (dy + 1)) (fun u' v' => G m dx (dy + 1) s' t' u' v'))
          symm
          calc avgL (k + 1) k (fun u₀ v₀ =>
                let r := runSteps hh W k s (shiftStr t b) u₀ v₀
                avgL (nx' + 1 - r.dx) (ny' + 1 - (r.dy + 1))
                  (fun u' v' => G r.m r.dx (r.dy + 1) r.s' r.t' u' v'))
              = avgL k k (fun u₀ v₀ =>
                  let r := runSteps hh W k s (shiftStr t b) u₀ v₀
                  avgL (k + 1 - r.dx) (k - r.dy) (fun _ _ =>
                    avgL (nx' + 1 - r.dx) (ny' + 1 - (r.dy + 1))
                      (fun u' v' => G r.m r.dx (r.dy + 1) r.s' r.t' u' v'))) := hdrop
            _ = avgL k k (fun u₀ v₀ =>
                  let r := runSteps hh W k s (shiftStr t b) u₀ v₀
                  avgL (nx' + 1 - r.dx) (ny' - r.dy)
                    (fun u' v' => G r.m r.dx (r.dy + 1) r.s' r.t' u' v')) := by
                apply avgL_congr k k; intro u₀ v₀ _ _
                simp only [avgL_const, Nat.succ_sub_succ]

/-- Corollary: `avgL nx ny` of a function depending only on `(m, dx, dy, s', t')` is independent of
    `(nx, ny)` whenever `k ≤ nx` and `k ≤ ny`. -/
lemma avgL_runSteps_indep {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ)
    {k nx ny : ℕ} (hnx : k ≤ nx) (hny : k ≤ ny) (s t : Fin h → Fin 4)
    (F : ℕ → ℕ → ℕ → (Fin h → Fin 4) → (Fin h → Fin 4) → ℝ) :
    avgL nx ny (fun u v =>
      let r := runSteps hh W k s t u v
      F r.m r.dx r.dy r.s' r.t') =
    avgL k k (fun u₀ v₀ =>
      let r := runSteps hh W k s t u₀ v₀
      F r.m r.dx r.dy r.s' r.t') := by
  have h1 := avgL_runSteps hh W k nx ny hnx hny s t (fun m dx dy s' t' _ _ => F m dx dy s' t')
  simpa [avgL_const] using h1

/-! ## Section 4: Bellman Telescoping Inequality -/

lemma avgL_runSteps_bellman {h : ℕ} (hh : 0 < h) {S R16 : ℤ}
    {W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ}
    (hCert : IsLuekerCert hh S R16 W) :
    ∀ (k : ℕ) (s t : Fin h → Fin 4),
      let D : ℝ := ((16 * S + R16 : ℤ) : ℝ)
      let γ2 : ℝ := (R16 : ℝ) / D
      let Φ : (Fin h → Fin 4) → (Fin h → Fin 4) → ℝ := fun a b => (16 : ℝ) / D * (W a b : ℝ)
      Φ s t ≤ avgL k k (fun u v =>
        let r := runSteps hh W k s t u v
        (r.m : ℝ) - γ2 * ((r.dx : ℝ) + (r.dy : ℝ)) + Φ r.s' r.t')
  | 0, s, t => by
      simp [runSteps, avgL_zero_zero]
  | k + 1, s, t => by
      dsimp only
      set D : ℝ := ((16 * S + R16 : ℤ) : ℝ)
      set γ2 : ℝ := (R16 : ℝ) / D
      set Φ : (Fin h → Fin 4) → (Fin h → Fin 4) → ℝ := fun a b => (16 : ℝ) / D * (W a b : ℝ)
      have hDpos : (0 : ℝ) < D := by
        change (0 : ℝ) < ((16 * S + R16 : ℤ) : ℝ)
        exact_mod_cast (by linarith [hCert.1, hCert.2.1] : (0 : ℤ) < 16 * S + R16)
      have hDne' : (16 * (S : ℝ) + (R16 : ℝ)) ≠ 0 := by
        have h1 : (16 * (S : ℝ) + (R16 : ℝ)) = D := by simp [D]
        rw [h1]; exact ne_of_gt hDpos
      have hgap := hCert.2.2.2 s t
      unfold luekerGap at hgap
      by_cases hhead : s ⟨0, hh⟩ = t ⟨0, hh⟩
      · simp only [hhead, ↓reduceIte] at hgap
        rw [avgL_succ_succ k k]
        have hstep :
            ∀ a b : Fin 4,
              (1 : ℝ) - 2 * γ2 + Φ (shiftStr s a) (shiftStr t b) ≤
                avgL k k (fun u v =>
                  let r := runSteps hh W (k + 1) s t (a :: u) (b :: v)
                  (r.m : ℝ) - γ2 * ((r.dx : ℝ) + (r.dy : ℝ)) + Φ r.s' r.t') := by
          intro a b
          simp only [runSteps, hhead, ↓reduceIte]
          have ih := avgL_runSteps_bellman hh hCert k (shiftStr s a) (shiftStr t b)
          dsimp at ih
          have hrew :
              (fun u v =>
                let r := runSteps hh W k (shiftStr s a) (shiftStr t b) u v
                ((r.m + 1 : ℕ) : ℝ) - γ2 * (((r.dx + 1 : ℕ) : ℝ) + ((r.dy + 1 : ℕ) : ℝ)) + Φ r.s' r.t') =
              (fun u v =>
                ((1 : ℝ) - 2 * γ2) +
                  (let r := runSteps hh W k (shiftStr s a) (shiftStr t b) u v
                   (r.m : ℝ) - γ2 * ((r.dx : ℝ) + (r.dy : ℝ)) + Φ r.s' r.t')) := by
            ext u v; push_cast; ring
          rw [hrew, avgL_add, avgL_const]
          linarith
        have hsum :
            (1 / 16 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
              ((1 : ℝ) - 2 * γ2 + Φ (shiftStr s a) (shiftStr t b)) ≤
            (1 / 16 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
              avgL k k (fun u v =>
                let r := runSteps hh W (k + 1) s t (a :: u) (b :: v)
                (r.m : ℝ) - γ2 * ((r.dx : ℝ) + (r.dy : ℝ)) + Φ r.s' r.t') := by
          gcongr with a _ b _
          exact hstep a b
        refine le_trans ?_ hsum
        have hgapR : (R16 : ℝ) ≤
            16 * (S : ℝ) + (∑ a : Fin 4, ∑ b : Fin 4, (W (shiftStr s a) (shiftStr t b) : ℝ)) -
              16 * (W s t : ℝ) := by
          exact_mod_cast hgap
        have halg :
            (1 / 16 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
              ((1 : ℝ) - 2 * γ2 + Φ (shiftStr s a) (shiftStr t b)) - Φ s t =
            (16 * (S : ℝ) + (∑ a : Fin 4, ∑ b : Fin 4, (W (shiftStr s a) (shiftStr t b) : ℝ)) -
              16 * (W s t : ℝ) - (R16 : ℝ)) / D := by
          simp only [Φ, γ2, D, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          push_cast
          field_simp [hDne']
          ring
        have hnn : 0 ≤
            (16 * (S : ℝ) + (∑ a : Fin 4, ∑ b : Fin 4, (W (shiftStr s a) (shiftStr t b) : ℝ)) -
              16 * (W s t : ℝ) - (R16 : ℝ)) / D :=
          div_nonneg (by linarith) (le_of_lt hDpos)
        linarith
      · simp only [hhead, ↓reduceIte] at hgap
        cases hch : chooseX W s t
        · have hmax := chooseX_eq_false_max W s t hch
          rw [hmax] at hgap
          rw [avgL_succ_right (k + 1) k]
          have hstep :
              ∀ b : Fin 4,
                -γ2 + Φ s (shiftStr t b) ≤
                  avgL (k + 1) k (fun u v =>
                    let r := runSteps hh W (k + 1) s t u (b :: v)
                    (r.m : ℝ) - γ2 * ((r.dx : ℝ) + (r.dy : ℝ)) + Φ r.s' r.t') := by
            intro b
            simp only [runSteps, hhead, hch, ↓reduceIte, Bool.false_eq_true]
            rw [avgL_runSteps_indep hh W (by omega : k ≤ k + 1) le_rfl s (shiftStr t b)
                  (fun m dx dy s' t' => (m : ℝ) - γ2 * ((dx : ℝ) + ((dy + 1 : ℕ) : ℝ)) + Φ s' t')]
            have ih := avgL_runSteps_bellman hh hCert k s (shiftStr t b)
            dsimp at ih
            have hrew :
                (fun u v =>
                  let r := runSteps hh W k s (shiftStr t b) u v
                  (r.m : ℝ) - γ2 * ((r.dx : ℝ) + ((r.dy + 1 : ℕ) : ℝ)) + Φ r.s' r.t') =
                (fun u v =>
                  (-γ2) +
                    (let r := runSteps hh W k s (shiftStr t b) u v
                     (r.m : ℝ) - γ2 * ((r.dx : ℝ) + (r.dy : ℝ)) + Φ r.s' r.t')) := by
              ext u v; push_cast; ring
            rw [hrew, avgL_add, avgL_const]
            linarith
          have hsum :
              (1 / 4 : ℝ) * ∑ b : Fin 4, (-γ2 + Φ s (shiftStr t b)) ≤
              (1 / 4 : ℝ) * ∑ b : Fin 4,
                avgL (k + 1) k (fun u v =>
                  let r := runSteps hh W (k + 1) s t u (b :: v)
                  (r.m : ℝ) - γ2 * ((r.dx : ℝ) + (r.dy : ℝ)) + Φ r.s' r.t') := by
            gcongr with b _
            exact hstep b
          refine le_trans ?_ hsum
          have hgapR : (R16 : ℝ) ≤
              4 * ((∑ b : Fin 4, (W s (shiftStr t b) : ℝ)) - 4 * (W s t : ℝ)) := by
            exact_mod_cast hgap
          have halg :
              (1 / 4 : ℝ) * ∑ b : Fin 4, (-γ2 + Φ s (shiftStr t b)) - Φ s t =
              (4 * ((∑ b : Fin 4, (W s (shiftStr t b) : ℝ)) - 4 * (W s t : ℝ)) - (R16 : ℝ)) / D := by
            simp only [Φ, γ2, D, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            push_cast
            field_simp [hDne']
            ring
          have hnn : 0 ≤
              (4 * ((∑ b : Fin 4, (W s (shiftStr t b) : ℝ)) - 4 * (W s t : ℝ)) - (R16 : ℝ)) / D :=
            div_nonneg (by linarith) (le_of_lt hDpos)
          linarith
        · have hmax := chooseX_eq_true_max W s t hch
          rw [hmax] at hgap
          rw [avgL_succ_left k (k + 1)]
          have hstep :
              ∀ a : Fin 4,
                -γ2 + Φ (shiftStr s a) t ≤
                  avgL k (k + 1) (fun u v =>
                    let r := runSteps hh W (k + 1) s t (a :: u) v
                    (r.m : ℝ) - γ2 * ((r.dx : ℝ) + (r.dy : ℝ)) + Φ r.s' r.t') := by
            intro a
            simp only [runSteps, hhead, hch, ↓reduceIte]
            rw [avgL_runSteps_indep hh W le_rfl (by omega : k ≤ k + 1) (shiftStr s a) t
                  (fun m dx dy s' t' => (m : ℝ) - γ2 * (((dx + 1 : ℕ) : ℝ) + (dy : ℝ)) + Φ s' t')]
            have ih := avgL_runSteps_bellman hh hCert k (shiftStr s a) t
            dsimp at ih
            have hrew :
                (fun u v =>
                  let r := runSteps hh W k (shiftStr s a) t u v
                  (r.m : ℝ) - γ2 * (((r.dx + 1 : ℕ) : ℝ) + (r.dy : ℝ)) + Φ r.s' r.t') =
                (fun u v =>
                  (-γ2) +
                    (let r := runSteps hh W k (shiftStr s a) t u v
                     (r.m : ℝ) - γ2 * ((r.dx : ℝ) + (r.dy : ℝ)) + Φ r.s' r.t')) := by
              ext u v; push_cast; ring
            rw [hrew, avgL_add, avgL_const]
            linarith
          have hsum :
              (1 / 4 : ℝ) * ∑ a : Fin 4, (-γ2 + Φ (shiftStr s a) t) ≤
              (1 / 4 : ℝ) * ∑ a : Fin 4,
                avgL k (k + 1) (fun u v =>
                  let r := runSteps hh W (k + 1) s t (a :: u) v
                  (r.m : ℝ) - γ2 * ((r.dx : ℝ) + (r.dy : ℝ)) + Φ r.s' r.t') := by
            gcongr with a _
            exact hstep a
          refine le_trans ?_ hsum
          have hgapR : (R16 : ℝ) ≤
              4 * ((∑ a : Fin 4, (W (shiftStr s a) t : ℝ)) - 4 * (W s t : ℝ)) := by
            exact_mod_cast hgap
          have halg :
              (1 / 4 : ℝ) * ∑ a : Fin 4, (-γ2 + Φ (shiftStr s a) t) - Φ s t =
              (4 * ((∑ a : Fin 4, (W (shiftStr s a) t : ℝ)) - 4 * (W s t : ℝ)) - (R16 : ℝ)) / D := by
            simp only [Φ, γ2, D, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            push_cast
            field_simp [hDne']
            ring
          have hnn : 0 ≤
              (4 * ((∑ a : Fin 4, (W (shiftStr s a) t : ℝ)) - 4 * (W s t : ℝ)) - (R16 : ℝ)) / D :=
            div_nonneg (by linarith) (le_of_lt hDpos)
          linarith

/-! ## Section 5: Independent Symmetric Renewal Blocks (`runBlock` and `runBlocks`) -/

/-- Convert a list of length `h` into a `Fin h → Fin 4` window. -/
def listToStr (h : ℕ) (u : List (Fin 4)) : Fin h → Fin 4 :=
  fun i => u.getD i.val 0

lemma ofFn_listToStr {h : ℕ} {u : List (Fin 4)} (hu : u.length = h) :
    List.ofFn (listToStr h u) = u := by
  apply List.ext_getElem
  · simp [hu]
  · intro i h1 h2
    simp only [List.getElem_ofFn, listToStr, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some]

/-- Output of one or more renewal blocks: matched count `m`, total consumed lengths `px, py`,
    and untouched remaining suffixes `u', v'`. -/
structure BlockRes where
  m  : ℕ
  px : ℕ
  py : ℕ
  u' : List (Fin 4)
  v' : List (Fin 4)

/-- Single renewal block: read initial `h`-symbol windows `(s₀, t₀)`, run `K` greedy steps,
    and discard the final `h` lookahead symbols so `(u', v')` is completely unread. -/
def runBlock {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ)
    (K : ℕ) (u v : List (Fin 4)) : BlockRes :=
  let s₀ := listToStr h (u.take h)
  let t₀ := listToStr h (v.take h)
  let r := runSteps hh W K s₀ t₀ (u.drop h) (v.drop h)
  ⟨r.m, r.dx + h, r.dy + h, r.u', r.v'⟩

/-- Concatenate `N` consecutive renewal blocks on `(u, v)`. -/
def runBlocks {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ)
    (K : ℕ) : ℕ → List (Fin 4) → List (Fin 4) → BlockRes
  | 0, u, v => ⟨0, 0, 0, u, v⟩
  | N + 1, u, v =>
      let b := runBlock hh W K u v
      let rest := runBlocks hh W K N b.u' b.v'
      ⟨b.m + rest.m, b.px + rest.px, b.py + rest.py, rest.u', rest.v'⟩

lemma runBlock_px_bounds {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ)
    (K : ℕ) (u v : List (Fin 4)) :
    h ≤ (runBlock hh W K u v).px ∧ (runBlock hh W K u v).px ≤ K + h := by
  unfold runBlock
  have := runSteps_dx_le hh W K (listToStr h (u.take h)) (listToStr h (v.take h)) (u.drop h) (v.drop h)
  dsimp; omega

lemma runBlock_py_bounds {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ)
    (K : ℕ) (u v : List (Fin 4)) :
    h ≤ (runBlock hh W K u v).py ∧ (runBlock hh W K u v).py ≤ K + h := by
  unfold runBlock
  have := runSteps_dy_le hh W K (listToStr h (u.take h)) (listToStr h (v.take h)) (u.drop h) (v.drop h)
  dsimp; omega

lemma runBlock_swap {h : ℕ} (hh : 0 < h) {W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ}
    (hSym : ∀ s t, W s t = W t s) (K : ℕ) (u v : List (Fin 4)) :
    (runBlock hh W K v u).px = (runBlock hh W K u v).py ∧
    (runBlock hh W K v u).py = (runBlock hh W K u v).px := by
  unfold runBlock
  have hsw := runSteps_swap hh hSym K (listToStr h (u.take h)) (listToStr h (v.take h)) (u.drop h) (v.drop h)
  dsimp at hsw ⊢
  exact ⟨by omega, by omega⟩

lemma runBlock_subseq_and_rem {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ)
    (K : ℕ) (u v : List (Fin 4)) (hu : K + h ≤ u.length) (hv : K + h ≤ v.length) :
    let b := runBlock hh W K u v
    (∃ c : List (Fin 4), c.length = b.m ∧
      List.Sublist c (u.take b.px) ∧ List.Sublist c (v.take b.py)) ∧
    u = u.take b.px ++ b.u' ∧ v = v.take b.py ++ b.v' ∧
    b.u'.length = u.length - b.px ∧ b.v'.length = v.length - b.py := by
  unfold runBlock
  have hu_drop : K ≤ (u.drop h).length := by rw [List.length_drop]; omega
  have hv_drop : K ≤ (v.drop h).length := by rw [List.length_drop]; omega
  have hu_take : (u.take h).length = h := List.length_take_of_le (by omega)
  have hv_take : (v.take h).length = h := List.length_take_of_le (by omega)
  have hu_eq : List.ofFn (listToStr h (u.take h)) ++ u.drop h = u := by
    rw [ofFn_listToStr hu_take, List.take_append_drop]
  have hv_eq : List.ofFn (listToStr h (v.take h)) ++ v.drop h = v := by
    rw [ofFn_listToStr hv_take, List.take_append_drop]
  have hsub := runSteps_subseq hh W K (listToStr h (u.take h)) (listToStr h (v.take h))
    (u.drop h) (v.drop h) hu_drop hv_drop
  have hrem := runSteps_rem_eq hh W K (listToStr h (u.take h)) (listToStr h (v.take h))
    (u.drop h) (v.drop h) hu_drop hv_drop
  dsimp at hsub hrem ⊢
  rw [hu_eq, hv_eq] at hsub
  set r := runSteps hh W K (listToStr h (u.take h)) (listToStr h (v.take h)) (u.drop h) (v.drop h)
  have htake_u : u.take (r.dx + h) = u.take h ++ (u.drop h).take r.dx := by
    rw [show r.dx + h = h + r.dx by omega, List.take_add]
  have htake_v : v.take (r.dy + h) = v.take h ++ (v.drop h).take r.dy := by
    rw [show r.dy + h = h + r.dy by omega, List.take_add]
  refine ⟨hsub, ?_, ?_, ?_, ?_⟩
  · rw [htake_u, List.append_assoc, ← hrem.1, List.take_append_drop]
  · rw [htake_v, List.append_assoc, ← hrem.2.1, List.take_append_drop]
  · have hdu := hrem.2.2.1; rw [List.length_drop] at hdu; omega
  · have hdv := hrem.2.2.2; rw [List.length_drop] at hdv; omega

private lemma sub_ge_mul_of_le {N a b c : ℕ} (h1 : (N + 1) * a ≤ b) (h2 : c ≤ a) :
    N * a ≤ b - c := by
  rw [Nat.succ_mul] at h1
  omega

private lemma le_of_succ_mul_le {N a b : ℕ} (h : (N + 1) * a ≤ b) : a ≤ b := by
  rw [Nat.succ_mul] at h
  omega

private lemma sq_sub_le_sq_of_mem {x μ B : ℝ}
    (hx0 : 0 ≤ x) (hxB : x ≤ B) (hμ0 : 0 ≤ μ) (hμB : μ ≤ B) :
    (x - μ) ^ 2 ≤ B ^ 2 := by
  nlinarith

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

lemma runBlocks_subseq {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) (K : ℕ) :
    ∀ (N : ℕ) (u v : List (Fin 4)),
      N * (K + h) ≤ u.length → N * (K + h) ≤ v.length →
      let B := runBlocks hh W K N u v
      B.m ≤ lcsLen (u.take B.px) (v.take B.py) ∧ B.px ≤ u.length ∧ B.py ≤ v.length
  | 0, u, v, _, _ => by simp [runBlocks, lcsLen]
  | N + 1, u, v, hu, hv => by
      dsimp only [runBlocks]
      have hu1 : K + h ≤ u.length := by rw [Nat.succ_mul] at hu; omega
      have hv1 : K + h ≤ v.length := by rw [Nat.succ_mul] at hv; omega
      obtain ⟨⟨c₁, hc1_len, hc1_u, hc1_v⟩, hu_split, hv_split, hlen_u', hlen_v'⟩ :=
        runBlock_subseq_and_rem hh W K u v hu1 hv1
      set b := runBlock hh W K u v
      have hbx : b.px ≤ K + h := (runBlock_px_bounds hh W K u v).2
      have hby : b.py ≤ K + h := (runBlock_py_bounds hh W K u v).2
      have hu' : N * (K + h) ≤ b.u'.length := by rw [hlen_u']; exact sub_ge_mul_of_le hu hbx
      have hv' : N * (K + h) ≤ b.v'.length := by rw [hlen_v']; exact sub_ge_mul_of_le hv hby
      have ih := runBlocks_subseq hh W K N b.u' b.v' hu' hv'
      set rest := runBlocks hh W K N b.u' b.v'
      dsimp only at ih
      have hpx_take : u.take (b.px + rest.px) = u.take b.px ++ b.u'.take rest.px := by
        have hdrop_u : u.drop b.px = b.u' := by
          conv_lhs => rw [hu_split]
          exact List.drop_left' (List.length_take_of_le (by omega))
        rw [List.take_add, hdrop_u]
      have hpy_take : v.take (b.py + rest.py) = v.take b.py ++ b.v'.take rest.py := by
        have hdrop_v : v.drop b.py = b.v' := by
          conv_lhs => rw [hv_split]
          exact List.drop_left' (List.length_take_of_le (by omega))
        rw [List.take_add, hdrop_v]
      have hm1 : b.m ≤ lcsLen (u.take b.px) (v.take b.py) := by
        rw [← hc1_len]
        exact sublist_length_le_lcsLen _ _ _ hc1_u hc1_v
      refine ⟨?_, by omega, by omega⟩
      rw [hpx_take, hpy_take]
      have hsup := lcsLen_append_ge (u.take b.px) (b.u'.take rest.px) (v.take b.py) (b.v'.take rest.py)
      omega

lemma avgL_runBlock {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ)
    (K nx ny : ℕ) (hnx : K + h ≤ nx) (hny : K + h ≤ ny)
    (G : ℕ → ℕ → ℕ → List (Fin 4) → List (Fin 4) → ℝ) :
    avgL nx ny (fun u v =>
      let b := runBlock hh W K u v
      G b.m b.px b.py b.u' b.v') =
    avgL (K + h) (K + h) (fun u₀ v₀ =>
      let b := runBlock hh W K u₀ v₀
      avgL (nx - b.px) (ny - b.py) (fun u' v' => G b.m b.px b.py u' v')) := by
  have hnx_eq : nx = h + (nx - h) := by omega
  have hny_eq : ny = h + (ny - h) := by omega
  have hkh_eq : K + h = h + K := by omega
  conv_lhs => rw [hnx_eq, hny_eq, avgL_append]
  conv_rhs => rw [hkh_eq, avgL_append]
  apply avgL_congr h h
  intro u₁ v₁ hu₁ hv₁
  have hlhs :
      avgL (nx - h) (ny - h) (fun u₂ v₂ =>
        let b := runBlock hh W K (u₁ ++ u₂) (v₁ ++ v₂)
        G b.m b.px b.py b.u' b.v') =
      avgL (nx - h) (ny - h) (fun u₂ v₂ =>
        let r := runSteps hh W K (listToStr h u₁) (listToStr h v₁) u₂ v₂
        G r.m (r.dx + h) (r.dy + h) r.u' r.v') := by
    apply avgL_congr (nx - h) (ny - h); intro u₂ v₂ _ _
    simp [runBlock, List.take_left' hu₁, List.take_left' hv₁,
      List.drop_left' hu₁, List.drop_left' hv₁]
  have hrhs :
      avgL K K (fun u₂ v₂ =>
        let b := runBlock hh W K (u₁ ++ u₂) (v₁ ++ v₂)
        avgL (nx - b.px) (ny - b.py) (fun u' v' => G b.m b.px b.py u' v')) =
      avgL K K (fun u₂ v₂ =>
        let r := runSteps hh W K (listToStr h u₁) (listToStr h v₁) u₂ v₂
        avgL ((nx - h) - r.dx) ((ny - h) - r.dy) (fun u' v' => G r.m (r.dx + h) (r.dy + h) u' v')) := by
    apply avgL_congr K K; intro u₂ v₂ _ _
    simp only [runBlock, List.take_left' hu₁, List.take_left' hv₁,
      List.drop_left' hu₁, List.drop_left' hv₁]
    congr 1 <;> omega
  rw [hlhs, hrhs]
  exact avgL_runSteps hh W K (nx - h) (ny - h) (by omega) (by omega)
    (listToStr h u₁) (listToStr h v₁)
    (fun m dx dy _ _ u' v' => G m (dx + h) (dy + h) u' v')

lemma avgL_runBlock_sym {h : ℕ} (hh : 0 < h) {W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ}
    (hSym : ∀ s t, W s t = W t s) (K : ℕ) :
    avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).py : ℝ)) =
    avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).px : ℝ)) := by
  rw [← avgL_swap (K + h) (K + h) (fun u v => ((runBlock hh W K u v).px : ℝ))]
  apply avgL_congr (K + h) (K + h)
  intro u v _ _
  exact_mod_cast (runBlock_swap hh hSym K u v).1.symm

lemma avgL_runBlock_mu_ge {h : ℕ} (hh : 0 < h) {W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ}
    (hSym : ∀ s t, W s t = W t s) (K : ℕ) :
    ((K : ℝ) / 2) + (h : ℝ) ≤
      avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).px : ℝ)) := by
  set μ := avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).px : ℝ))
  have h2mu : 2 * μ = avgL (K + h) (K + h) (fun u v =>
      ((runBlock hh W K u v).px : ℝ) + ((runBlock hh W K u v).py : ℝ)) := by
    rw [avgL_add, avgL_runBlock_sym hh hSym K]; ring
  have hle : ((K : ℝ) + 2 * (h : ℝ)) ≤
      avgL (K + h) (K + h) (fun u v =>
        ((runBlock hh W K u v).px : ℝ) + ((runBlock hh W K u v).py : ℝ)) := by
    rw [← avgL_const (K + h) (K + h) ((K : ℝ) + 2 * (h : ℝ))]
    apply avgL_mono (K + h) (K + h)
    intro u v hu hv
    unfold runBlock
    have hsum := runSteps_dx_add_dy hh W K (listToStr h (u.take h)) (listToStr h (v.take h))
      (u.drop h) (v.drop h) (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
    dsimp only
    have hnat : K + 2 * h ≤
        ((runSteps hh W K (listToStr h (u.take h)) (listToStr h (v.take h)) (u.drop h) (v.drop h)).dx + h) +
        ((runSteps hh W K (listToStr h (u.take h)) (listToStr h (v.take h)) (u.drop h) (v.drop h)).dy + h) := by
      omega
    exact_mod_cast hnat
  linarith

lemma avgL_runBlock_bellman {h : ℕ} (hh : 0 < h) {S R16 : ℤ}
    {W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ}
    (hCert : IsLuekerCert hh S R16 W) (K : ℕ) :
    let D : ℝ := ((16 * S + R16 : ℤ) : ℝ)
    let γ : ℝ := (2 * R16 : ℝ) / D
    let Wmax : ℤ := Finset.univ.sup' Finset.univ_nonempty
      (fun p : (Fin h → Fin 4) × (Fin h → Fin 4) => W p.1 p.2)
    let Wmin : ℤ := Finset.univ.inf' Finset.univ_nonempty
      (fun p : (Fin h → Fin 4) × (Fin h → Fin 4) => W p.1 p.2)
    let C0 : ℝ := γ * (h : ℝ) + (16 : ℝ) / D * ((Wmax - Wmin : ℤ) : ℝ)
    γ * avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).px : ℝ)) - C0 ≤
      avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).m : ℝ)) := by
  dsimp only
  set D : ℝ := ((16 * S + R16 : ℤ) : ℝ)
  set γ2 : ℝ := (R16 : ℝ) / D
  set γ : ℝ := (2 * R16 : ℝ) / D
  set Φ : (Fin h → Fin 4) → (Fin h → Fin 4) → ℝ := fun a b => (16 : ℝ) / D * (W a b : ℝ)
  set Wmax : ℤ := Finset.univ.sup' Finset.univ_nonempty
    (fun p : (Fin h → Fin 4) × (Fin h → Fin 4) => W p.1 p.2)
  set Wmin : ℤ := Finset.univ.inf' Finset.univ_nonempty
    (fun p : (Fin h → Fin 4) × (Fin h → Fin 4) => W p.1 p.2)
  set ΔΦ : ℝ := (16 : ℝ) / D * ((Wmax - Wmin : ℤ) : ℝ)
  have hDpos : (0 : ℝ) < D := by
    change (0 : ℝ) < ((16 * S + R16 : ℤ) : ℝ)
    exact_mod_cast (by linarith [hCert.1, hCert.2.1] : (0 : ℤ) < 16 * S + R16)
  have hΦ_diff : ∀ s₀ t₀ s₁ t₁ : Fin h → Fin 4, Φ s₁ t₁ - Φ s₀ t₀ ≤ ΔΦ := by
    intro s₀ t₀ s₁ t₁
    have h1 : W s₁ t₁ ≤ Wmax := Finset.le_sup' (f := fun p : (Fin h → Fin 4) × (Fin h → Fin 4) => W p.1 p.2)
      (Finset.mem_univ (s₁, t₁))
    have h2 : Wmin ≤ W s₀ t₀ := Finset.inf'_le (f := fun p : (Fin h → Fin 4) × (Fin h → Fin 4) => W p.1 p.2)
      (Finset.mem_univ (s₀, t₀))
    have h3 : (W s₁ t₁ : ℝ) - (W s₀ t₀ : ℝ) ≤ ((Wmax - Wmin : ℤ) : ℝ) := by
      push_cast; exact_mod_cast show W s₁ t₁ - W s₀ t₀ ≤ Wmax - Wmin by omega
    have h16pos : (0 : ℝ) ≤ (16 : ℝ) / D := div_nonneg (by norm_num) (le_of_lt hDpos)
    have : Φ s₁ t₁ - Φ s₀ t₀ = (16 : ℝ) / D * ((W s₁ t₁ : ℝ) - (W s₀ t₀ : ℝ)) := by simp [Φ]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h3 h16pos
  have hstep :
      avgL h h (fun u₁ v₁ =>
        avgL K K (fun u₂ v₂ =>
          let r := runSteps hh W K (listToStr h u₁) (listToStr h v₁) u₂ v₂
          (r.m : ℝ) - γ2 * ((r.dx : ℝ) + (r.dy : ℝ)))) ≥ -ΔΦ := by
    rw [← avgL_const h h (-ΔΦ)]
    apply avgL_mono h h
    intro u₁ v₁ _ _
    have hb := avgL_runSteps_bellman hh hCert K (listToStr h u₁) (listToStr h v₁)
    dsimp only at hb
    have hup :
        avgL K K (fun u₂ v₂ =>
          let r := runSteps hh W K (listToStr h u₁) (listToStr h v₁) u₂ v₂
          (r.m : ℝ) - γ2 * ((r.dx : ℝ) + (r.dy : ℝ)) + Φ r.s' r.t') ≤
        avgL K K (fun u₂ v₂ =>
          ((runSteps hh W K (listToStr h u₁) (listToStr h v₁) u₂ v₂).m : ℝ) -
            γ2 * (((runSteps hh W K (listToStr h u₁) (listToStr h v₁) u₂ v₂).dx : ℝ) +
                  ((runSteps hh W K (listToStr h u₁) (listToStr h v₁) u₂ v₂).dy : ℝ)) +
          (Φ (listToStr h u₁) (listToStr h v₁) + ΔΦ)) := by
      apply avgL_mono K K; intro u₂ v₂ _ _
      linarith [hΦ_diff (listToStr h u₁) (listToStr h v₁)
        (runSteps hh W K (listToStr h u₁) (listToStr h v₁) u₂ v₂).s'
        (runSteps hh W K (listToStr h u₁) (listToStr h v₁) u₂ v₂).t']
    have htr : Φ (listToStr h u₁) (listToStr h v₁) ≤
        avgL K K (fun u₂ v₂ =>
          ((runSteps hh W K (listToStr h u₁) (listToStr h v₁) u₂ v₂).m : ℝ) -
            γ2 * (((runSteps hh W K (listToStr h u₁) (listToStr h v₁) u₂ v₂).dx : ℝ) +
                  ((runSteps hh W K (listToStr h u₁) (listToStr h v₁) u₂ v₂).dy : ℝ)) +
          (Φ (listToStr h u₁) (listToStr h v₁) + ΔΦ)) := le_trans hb hup
    rw [avgL_add, avgL_const] at htr
    linarith
  have hcomb :
      avgL (K + h) (K + h) (fun u v =>
        let b := runBlock hh W K u v
        (b.m : ℝ) - γ2 * (((b.px : ℝ) + (b.py : ℝ)) - 2 * (h : ℝ))) =
      avgL h h (fun u₁ v₁ =>
        avgL K K (fun u₂ v₂ =>
          let r := runSteps hh W K (listToStr h u₁) (listToStr h v₁) u₂ v₂
          (r.m : ℝ) - γ2 * ((r.dx : ℝ) + (r.dy : ℝ)))) := by
    rw [show K + h = h + K by omega, avgL_append]
    apply avgL_congr h h; intro u₁ v₁ hu₁ hv₁
    apply avgL_congr K K; intro u₂ v₂ _ _
    simp only [runBlock, List.take_left' hu₁, List.take_left' hv₁,
      List.drop_left' hu₁, List.drop_left' hv₁]
    push_cast; ring
  rw [← hcomb] at hstep
  have hexp :
      avgL (K + h) (K + h) (fun u v =>
        let b := runBlock hh W K u v
        (b.m : ℝ) - γ2 * (((b.px : ℝ) + (b.py : ℝ)) - 2 * (h : ℝ))) =
      avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).m : ℝ)) -
      γ2 * (avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).px : ℝ)) +
            avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).py : ℝ))) +
      2 * γ2 * (h : ℝ) := by
    have hfn :
        (fun u v =>
          let b := runBlock hh W K u v
          (b.m : ℝ) - γ2 * (((b.px : ℝ) + (b.py : ℝ)) - 2 * (h : ℝ))) =
        (fun u v =>
          ((runBlock hh W K u v).m : ℝ) +
          ((-γ2) * (((runBlock hh W K u v).px : ℝ) + ((runBlock hh W K u v).py : ℝ)) +
           2 * γ2 * (h : ℝ))) := by
      ext u v; ring
    rw [hfn, avgL_add, avgL_add, avgL_mul_left, avgL_add, avgL_const]
    ring
  rw [hexp, avgL_runBlock_sym hh hCert.2.2.1 K] at hstep
  have hγ : γ = 2 * γ2 := by simp [γ, γ2]; ring
  rw [hγ]
  linarith

/-! ## Section 6: Multi-block moments (`avgL_runBlocks_*`) -/

lemma avgL_runBlocks_m {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) (K : ℕ) :
    ∀ (N nx ny : ℕ), N * (K + h) ≤ nx → N * (K + h) ≤ ny →
      avgL nx ny (fun u v => ((runBlocks hh W K N u v).m : ℝ)) =
        (N : ℝ) * avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).m : ℝ))
  | 0, nx, ny, _, _ => by simp [runBlocks, avgL_const]
  | N + 1, nx, ny, hnx, hny => by
      have h1 : K + h ≤ nx := le_of_succ_mul_le hnx
      have h2 : K + h ≤ ny := le_of_succ_mul_le hny
      have hrew :
          (fun u v => ((runBlocks hh W K (N + 1) u v).m : ℝ)) =
          (fun u v =>
            let b := runBlock hh W K u v
            (b.m : ℝ) + ((runBlocks hh W K N b.u' b.v').m : ℝ)) := by
        ext u v; simp [runBlocks]
      rw [hrew, avgL_runBlock hh W K nx ny h1 h2
            (fun m _ _ u' v' => (m : ℝ) + ((runBlocks hh W K N u' v').m : ℝ))]
      have hcongr :
          avgL (K + h) (K + h) (fun u₀ v₀ =>
            let b := runBlock hh W K u₀ v₀
            avgL (nx - b.px) (ny - b.py) (fun u' v' =>
              (b.m : ℝ) + ((runBlocks hh W K N u' v').m : ℝ))) =
          avgL (K + h) (K + h) (fun u₀ v₀ =>
            ((runBlock hh W K u₀ v₀).m : ℝ) +
              (N : ℝ) * avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).m : ℝ))) := by
        apply avgL_congr (K + h) (K + h); intro u₀ v₀ _ _
        have hbx := (runBlock_px_bounds hh W K u₀ v₀).2
        have hby := (runBlock_py_bounds hh W K u₀ v₀).2
        rw [avgL_add, avgL_const, avgL_runBlocks_m hh W K N _ _ (sub_ge_mul_of_le hnx hbx) (sub_ge_mul_of_le hny hby)]
      rw [hcongr, avgL_add, avgL_const]
      push_cast; ring

lemma avgL_runBlocks_px {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) (K : ℕ) :
    ∀ (N nx ny : ℕ), N * (K + h) ≤ nx → N * (K + h) ≤ ny →
      avgL nx ny (fun u v => ((runBlocks hh W K N u v).px : ℝ)) =
        (N : ℝ) * avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).px : ℝ))
  | 0, nx, ny, _, _ => by simp [runBlocks, avgL_const]
  | N + 1, nx, ny, hnx, hny => by
      have h1 : K + h ≤ nx := le_of_succ_mul_le hnx
      have h2 : K + h ≤ ny := le_of_succ_mul_le hny
      have hrew :
          (fun u v => ((runBlocks hh W K (N + 1) u v).px : ℝ)) =
          (fun u v =>
            let b := runBlock hh W K u v
            (b.px : ℝ) + ((runBlocks hh W K N b.u' b.v').px : ℝ)) := by
        ext u v; simp [runBlocks]
      rw [hrew, avgL_runBlock hh W K nx ny h1 h2
            (fun _ px _ u' v' => (px : ℝ) + ((runBlocks hh W K N u' v').px : ℝ))]
      have hcongr :
          avgL (K + h) (K + h) (fun u₀ v₀ =>
            let b := runBlock hh W K u₀ v₀
            avgL (nx - b.px) (ny - b.py) (fun u' v' =>
              (b.px : ℝ) + ((runBlocks hh W K N u' v').px : ℝ))) =
          avgL (K + h) (K + h) (fun u₀ v₀ =>
            ((runBlock hh W K u₀ v₀).px : ℝ) +
              (N : ℝ) * avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).px : ℝ))) := by
        apply avgL_congr (K + h) (K + h); intro u₀ v₀ _ _
        have hbx := (runBlock_px_bounds hh W K u₀ v₀).2
        have hby := (runBlock_py_bounds hh W K u₀ v₀).2
        rw [avgL_add, avgL_const, avgL_runBlocks_px hh W K N _ _ (sub_ge_mul_of_le hnx hbx) (sub_ge_mul_of_le hny hby)]
      rw [hcongr, avgL_add, avgL_const]
      push_cast; ring

lemma avgL_runBlocks_py {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) (K : ℕ) :
    ∀ (N nx ny : ℕ), N * (K + h) ≤ nx → N * (K + h) ≤ ny →
      avgL nx ny (fun u v => ((runBlocks hh W K N u v).py : ℝ)) =
        (N : ℝ) * avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).py : ℝ))
  | 0, nx, ny, _, _ => by simp [runBlocks, avgL_const]
  | N + 1, nx, ny, hnx, hny => by
      have h1 : K + h ≤ nx := le_of_succ_mul_le hnx
      have h2 : K + h ≤ ny := le_of_succ_mul_le hny
      have hrew :
          (fun u v => ((runBlocks hh W K (N + 1) u v).py : ℝ)) =
          (fun u v =>
            let b := runBlock hh W K u v
            (b.py : ℝ) + ((runBlocks hh W K N b.u' b.v').py : ℝ)) := by
        ext u v; simp [runBlocks]
      rw [hrew, avgL_runBlock hh W K nx ny h1 h2
            (fun _ _ py u' v' => (py : ℝ) + ((runBlocks hh W K N u' v').py : ℝ))]
      have hcongr :
          avgL (K + h) (K + h) (fun u₀ v₀ =>
            let b := runBlock hh W K u₀ v₀
            avgL (nx - b.px) (ny - b.py) (fun u' v' =>
              (b.py : ℝ) + ((runBlocks hh W K N u' v').py : ℝ))) =
          avgL (K + h) (K + h) (fun u₀ v₀ =>
            ((runBlock hh W K u₀ v₀).py : ℝ) +
              (N : ℝ) * avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).py : ℝ))) := by
        apply avgL_congr (K + h) (K + h); intro u₀ v₀ _ _
        have hbx := (runBlock_px_bounds hh W K u₀ v₀).2
        have hby := (runBlock_py_bounds hh W K u₀ v₀).2
        rw [avgL_add, avgL_const, avgL_runBlocks_py hh W K N _ _ (sub_ge_mul_of_le hnx hbx) (sub_ge_mul_of_le hny hby)]
      rw [hcongr, avgL_add, avgL_const]
      push_cast; ring

lemma avgL_runBlocks_var_px {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) (K : ℕ) :
    ∀ (N nx ny : ℕ), N * (K + h) ≤ nx → N * (K + h) ≤ ny →
      let μ := avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).px : ℝ))
      avgL nx ny (fun u v => (((runBlocks hh W K N u v).px : ℝ) - (N : ℝ) * μ) ^ 2) =
        (N : ℝ) * avgL (K + h) (K + h) (fun u v => (((runBlock hh W K u v).px : ℝ) - μ) ^ 2)
  | 0, nx, ny, _, _ => by simp [runBlocks, avgL_const]
  | N + 1, nx, ny, hnx, hny => by
      dsimp only
      set μ := avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).px : ℝ))
      have h1 : K + h ≤ nx := le_of_succ_mul_le hnx
      have h2 : K + h ≤ ny := le_of_succ_mul_le hny
      have hrew :
          (fun u v => (((runBlocks hh W K (N + 1) u v).px : ℝ) - ((N + 1 : ℕ) : ℝ) * μ) ^ 2) =
          (fun u v =>
            let b := runBlock hh W K u v
            let rpx := ((runBlocks hh W K N b.u' b.v').px : ℝ)
            (((b.px : ℝ) - μ) ^ 2) +
              (2 * ((b.px : ℝ) - μ) * (rpx - (N : ℝ) * μ) + (rpx - (N : ℝ) * μ) ^ 2)) := by
        ext u v; simp only [runBlocks]; push_cast; ring
      rw [hrew, avgL_runBlock hh W K nx ny h1 h2
            (fun _ px _ u' v' =>
              let rpx := ((runBlocks hh W K N u' v').px : ℝ)
              (((px : ℝ) - μ) ^ 2) +
                (2 * ((px : ℝ) - μ) * (rpx - (N : ℝ) * μ) + (rpx - (N : ℝ) * μ) ^ 2))]
      have hcongr :
          avgL (K + h) (K + h) (fun u₀ v₀ =>
            let b := runBlock hh W K u₀ v₀
            avgL (nx - b.px) (ny - b.py) (fun u' v' =>
              let rpx := ((runBlocks hh W K N u' v').px : ℝ)
              (((b.px : ℝ) - μ) ^ 2) +
                (2 * ((b.px : ℝ) - μ) * (rpx - (N : ℝ) * μ) + (rpx - (N : ℝ) * μ) ^ 2))) =
          avgL (K + h) (K + h) (fun u₀ v₀ =>
            (((runBlock hh W K u₀ v₀).px : ℝ) - μ) ^ 2 +
              (N : ℝ) * avgL (K + h) (K + h) (fun u v => (((runBlock hh W K u v).px : ℝ) - μ) ^ 2)) := by
        apply avgL_congr (K + h) (K + h); intro u₀ v₀ _ _
        have hbx := (runBlock_px_bounds hh W K u₀ v₀).2
        have hby := (runBlock_py_bounds hh W K u₀ v₀).2
        have hnx' : N * (K + h) ≤ nx - (runBlock hh W K u₀ v₀).px := sub_ge_mul_of_le hnx hbx
        have hny' : N * (K + h) ≤ ny - (runBlock hh W K u₀ v₀).py := sub_ge_mul_of_le hny hby
        rw [avgL_add, avgL_const, avgL_add, avgL_mul_left, avgL_sub, avgL_const,
            avgL_runBlocks_px hh W K N _ _ hnx' hny',
            avgL_runBlocks_var_px hh W K N _ _ hnx' hny']
        ring
      rw [hcongr, avgL_add, avgL_const]
      push_cast; ring

lemma avgL_runBlocks_var_py {h : ℕ} (hh : 0 < h) (W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ) (K : ℕ) :
    ∀ (N nx ny : ℕ), N * (K + h) ≤ nx → N * (K + h) ≤ ny →
      let μ := avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).py : ℝ))
      avgL nx ny (fun u v => (((runBlocks hh W K N u v).py : ℝ) - (N : ℝ) * μ) ^ 2) =
        (N : ℝ) * avgL (K + h) (K + h) (fun u v => (((runBlock hh W K u v).py : ℝ) - μ) ^ 2)
  | 0, nx, ny, _, _ => by simp [runBlocks, avgL_const]
  | N + 1, nx, ny, hnx, hny => by
      dsimp only
      set μ := avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).py : ℝ))
      have h1 : K + h ≤ nx := le_of_succ_mul_le hnx
      have h2 : K + h ≤ ny := le_of_succ_mul_le hny
      have hrew :
          (fun u v => (((runBlocks hh W K (N + 1) u v).py : ℝ) - ((N + 1 : ℕ) : ℝ) * μ) ^ 2) =
          (fun u v =>
            let b := runBlock hh W K u v
            let rpy := ((runBlocks hh W K N b.u' b.v').py : ℝ)
            (((b.py : ℝ) - μ) ^ 2) +
              (2 * ((b.py : ℝ) - μ) * (rpy - (N : ℝ) * μ) + (rpy - (N : ℝ) * μ) ^ 2)) := by
        ext u v; simp only [runBlocks]; push_cast; ring
      rw [hrew, avgL_runBlock hh W K nx ny h1 h2
            (fun _ _ py u' v' =>
              let rpy := ((runBlocks hh W K N u' v').py : ℝ)
              (((py : ℝ) - μ) ^ 2) +
                (2 * ((py : ℝ) - μ) * (rpy - (N : ℝ) * μ) + (rpy - (N : ℝ) * μ) ^ 2))]
      have hcongr :
          avgL (K + h) (K + h) (fun u₀ v₀ =>
            let b := runBlock hh W K u₀ v₀
            avgL (nx - b.px) (ny - b.py) (fun u' v' =>
              let rpy := ((runBlocks hh W K N u' v').py : ℝ)
              (((b.py : ℝ) - μ) ^ 2) +
                (2 * ((b.py : ℝ) - μ) * (rpy - (N : ℝ) * μ) + (rpy - (N : ℝ) * μ) ^ 2))) =
          avgL (K + h) (K + h) (fun u₀ v₀ =>
            (((runBlock hh W K u₀ v₀).py : ℝ) - μ) ^ 2 +
              (N : ℝ) * avgL (K + h) (K + h) (fun u v => (((runBlock hh W K u v).py : ℝ) - μ) ^ 2)) := by
        apply avgL_congr (K + h) (K + h); intro u₀ v₀ _ _
        have hbx := (runBlock_px_bounds hh W K u₀ v₀).2
        have hby := (runBlock_py_bounds hh W K u₀ v₀).2
        have hnx' : N * (K + h) ≤ nx - (runBlock hh W K u₀ v₀).px := sub_ge_mul_of_le hnx hbx
        have hny' : N * (K + h) ≤ ny - (runBlock hh W K u₀ v₀).py := sub_ge_mul_of_le hny hby
        rw [avgL_add, avgL_const, avgL_add, avgL_mul_left, avgL_sub, avgL_const,
            avgL_runBlocks_py hh W K N _ _ hnx' hny',
            avgL_runBlocks_var_py hh W K N _ _ hnx' hny']
        ring
      rw [hcongr, avgL_add, avgL_const]
      push_cast; ring

/-! ## Section 7: Main General Exact Integer Lueker Lower-Bound Theorem -/

/-- **General Exact Integer Lueker Lower-Bound Theorem**:
    Any valid swap-symmetric integer potential certificate `W` at lookahead `h ≥ 1`, scale `S > 0`,
    and uniform integer Bellman gap `R16 > 0` certifies
    $$\frac{2 R_{16}}{16 S + R_{16}} \le C_{31b}.$$ -/
theorem lueker_integer_lower_bound {h : ℕ} (hh : 0 < h) {S R16 : ℤ}
    {W : (Fin h → Fin 4) → (Fin h → Fin 4) → ℤ}
    (hCert : IsLuekerCert hh S R16 W) :
    (2 * (R16 : ℝ)) / (16 * (S : ℝ) + (R16 : ℝ)) ≤ chvatalSankoff4 := by
  set D : ℝ := ((16 * S + R16 : ℤ) : ℝ)
  set γ : ℝ := (2 * (R16 : ℝ)) / D
  have hD_eq : (16 * (S : ℝ) + (R16 : ℝ)) = D := by simp [D]
  rw [hD_eq]
  have hDpos : (0 : ℝ) < D := by
    change (0 : ℝ) < ((16 * S + R16 : ℤ) : ℝ)
    exact_mod_cast (by linarith [hCert.1, hCert.2.1] : (0 : ℤ) < 16 * S + R16)
  have hγpos : (0 : ℝ) < γ := div_pos (by exact_mod_cast (by linarith [hCert.2.1] : (0 : ℤ) < 2 * R16)) hDpos
  set Wmax : ℤ := Finset.univ.sup' Finset.univ_nonempty
    (fun p : (Fin h → Fin 4) × (Fin h → Fin 4) => W p.1 p.2)
  set Wmin : ℤ := Finset.univ.inf' Finset.univ_nonempty
    (fun p : (Fin h → Fin 4) × (Fin h → Fin 4) => W p.1 p.2)
  set C0 : ℝ := γ * (h : ℝ) + (16 : ℝ) / D * ((Wmax - Wmin : ℤ) : ℝ)
  have hWmm : Wmin ≤ Wmax := by
    have p0 : (Fin h → Fin 4) × (Fin h → Fin 4) := (fun _ => 0, fun _ => 0)
    exact le_trans
      (Finset.inf'_le (f := fun p : (Fin h → Fin 4) × (Fin h → Fin 4) => W p.1 p.2) (Finset.mem_univ p0))
      (Finset.le_sup' (f := fun p : (Fin h → Fin 4) × (Fin h → Fin 4) => W p.1 p.2) (Finset.mem_univ p0))
  have hC0nonneg : 0 ≤ C0 := by
    have h1 : 0 ≤ γ * (h : ℝ) := mul_nonneg (le_of_lt hγpos) (Nat.cast_nonneg h)
    have h2 : 0 ≤ (16 : ℝ) / D * ((Wmax - Wmin : ℤ) : ℝ) :=
      mul_nonneg (div_nonneg (by norm_num) (le_of_lt hDpos))
        (by exact_mod_cast (by omega : (0 : ℤ) ≤ Wmax - Wmin))
    linarith
  -- Show `∀ ε > 0, γ ≤ chvatalSankoff4 + ε`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Step 1: Choose `K ≥ 1` so `2 * C0 / K < ε / 2`
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (4 * C0 / ε)
  set K : ℕ := max K₀ 1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_eps : 2 * C0 / (K : ℝ) < ε / 2 := by
    have h1 : 4 * C0 / ε < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_left K₀ 1)
    rw [div_lt_iff₀ hKpos]
    have h2 : 4 * C0 < (K : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp h1
      linarith
    linarith
  set μ : ℝ := avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).px : ℝ))
  have hμ_ge : (K : ℝ) / 2 + (h : ℝ) ≤ μ := avgL_runBlock_mu_ge hh hCert.2.2.1 K
  have hμ_pos : 0 < μ := by
    have hh0 : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    linarith
  have hμ_le : μ ≤ (K + h : ℝ) := by
    rw [← avgL_const (K + h) (K + h) ((K : ℝ) + (h : ℝ))]
    apply avgL_mono (K + h) (K + h)
    intro u v _ _
    exact_mod_cast (runBlock_px_bounds hh W K u v).2
  have hC0_div : C0 / μ < ε / 2 := by
    have h1 : C0 / μ ≤ C0 / ((K : ℝ) / 2) := by
      have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      exact div_le_div_of_nonneg_left hC0nonneg (by positivity) (by linarith)
    have h2 : C0 / ((K : ℝ) / 2) = 2 * C0 / (K : ℝ) := by ring
    linarith
  -- Step 2: Choose `N = m₀^2 ≥ 1` so `(γ + 2*(K+h)) / (m₀ * μ) < ε / 2`
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((2 * (γ + 2 * (K + h : ℝ))) / (ε * μ))
  set m : ℕ := max m₀ 1
  set N : ℕ := m * m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := Nat.mul_pos (by omega) (by omega)
    exact Nat.cast_pos.mpr this
  have hm_eps : (γ + 2 * (K + h : ℝ)) / ((m : ℝ) * μ) < ε / 2 := by
    have h1 : (2 * (γ + 2 * (K + h : ℝ))) / (ε * μ) < (m : ℝ) :=
      lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_left m₀ 1)
    rw [div_lt_iff₀ (mul_pos hε hμ_pos)] at h1
    rw [div_lt_iff₀ (mul_pos hm_pos hμ_pos)]
    linarith
  -- Step 3: Set `n := Nat.ceil (N * μ)` and `M := max n (N * (K + h))`
  set n : ℕ := Nat.ceil ((N : ℝ) * μ)
  have hn_ge : (N : ℝ) * μ ≤ (n : ℝ) := Nat.le_ceil _
  have hn_pos_nat : 0 < n := Nat.ceil_pos.mpr (mul_pos hN_pos hμ_pos)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hn_lt : (n : ℝ) < (N : ℝ) * μ + 1 := Nat.ceil_lt_add_one (le_of_lt (mul_pos hN_pos hμ_pos))
  set M : ℕ := max n (N * (K + h))
  have hMn : n ≤ M := le_max_left _ _
  have hMN : N * (K + h) ≤ M := le_max_right _ _
  -- Step 4: Pointwise truncation inequality averaged over `(M, M)`
  have hpt :
      ∀ u v : List (Fin 4), u.length = M → v.length = M →
        let B := runBlocks hh W K N u v
        (B.m : ℝ) ≤
          (lcsLen (u.take n) (v.take n) : ℝ) +
          |(B.px : ℝ) - (N : ℝ) * μ| + |(B.py : ℝ) - (N : ℝ) * μ| := by
    intro u v hu hv
    have hsub := runBlocks_subseq hh W K N u v (by omega) (by omega)
    dsimp only at hsub ⊢
    set B := runBlocks hh W K N u v
    have htr := lcsLen_take_ge (u.take B.px) (v.take B.py) n
    have htu : (u.take B.px).take n = u.take (min n B.px) := by
      rw [List.take_take]
    have htv : (v.take B.py).take n = v.take (min n B.py) := by
      rw [List.take_take]
    have hmono : lcsLen ((u.take B.px).take n) ((v.take B.py).take n) ≤ lcsLen (u.take n) (v.take n) := by
      obtain ⟨c, hcu, hcv, hcl⟩ := exists_sublist_lcsLen ((u.take B.px).take n) ((v.take B.py).take n)
      rw [← hcl]
      have hsub_u : List.Sublist ((u.take B.px).take n) (u.take n) := by
        rw [htu]
        exact List.take_sublist_take_left (min_le_left n B.px)
      have hsub_v : List.Sublist ((v.take B.py).take n) (v.take n) := by
        rw [htv]
        exact List.take_sublist_take_left (min_le_left n B.py)
      exact sublist_length_le_lcsLen _ _ _ (hcu.trans hsub_u) (hcv.trans hsub_v)
    have hlen_u : (u.take B.px).length = B.px := List.length_take_of_le (by omega)
    have hlen_v : (v.take B.py).length = B.py := List.length_take_of_le (by omega)
    rw [hlen_u, hlen_v] at htr
    have hnat : B.m ≤ lcsLen (u.take n) (v.take n) + (B.px - n) + (B.py - n) := by omega
    have hreal : (B.m : ℝ) ≤ (lcsLen (u.take n) (v.take n) : ℝ) + ((B.px - n : ℕ) : ℝ) + ((B.py - n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hdx : ((B.px - n : ℕ) : ℝ) ≤ |(B.px : ℝ) - (N : ℝ) * μ| := by
      by_cases hle : B.px ≤ n
      · rw [Nat.sub_eq_zero_of_le hle]; simp
      · have hlt : n < B.px := Nat.lt_of_not_ge hle
        rw [Nat.cast_sub (le_of_lt hlt)]
        have : (B.px : ℝ) - (n : ℝ) ≤ (B.px : ℝ) - (N : ℝ) * μ := by linarith
        exact le_trans this (le_abs_self _)
    have hdy : ((B.py - n : ℕ) : ℝ) ≤ |(B.py : ℝ) - (N : ℝ) * μ| := by
      by_cases hle : B.py ≤ n
      · rw [Nat.sub_eq_zero_of_le hle]; simp
      · have hlt : n < B.py := Nat.lt_of_not_ge hle
        rw [Nat.cast_sub (le_of_lt hlt)]
        have : (B.py : ℝ) - (n : ℝ) ≤ (B.py : ℝ) - (N : ℝ) * μ := by linarith
        exact le_trans this (le_abs_self _)
    linarith
  have havg := avgL_mono M M hpt
  rw [avgL_runBlocks_m hh W K N M M hMN hMN,
      avgL_add, avgL_add, avgL_take_eq hMn hMn (fun u v => (lcsLen u v : ℝ)),
      ← expectedLCS_eq_avgL n] at havg
  -- Bound variance of `B.px` and `B.py` by `N * (K + h)^2`
  have hvar_single_x :
      avgL (K + h) (K + h) (fun u v => (((runBlock hh W K u v).px : ℝ) - μ) ^ 2) ≤ ((K + h : ℝ) ^ 2) := by
    rw [← avgL_const (K + h) (K + h) ((K + h : ℝ) ^ 2)]
    apply avgL_mono (K + h) (K + h)
    intro u v _ _
    have hpx_lo : (0 : ℝ) ≤ ((runBlock hh W K u v).px : ℝ) := Nat.cast_nonneg _
    have hpx_hi : ((runBlock hh W K u v).px : ℝ) ≤ (K + h : ℝ) := by
      exact_mod_cast (runBlock_px_bounds hh W K u v).2
    exact sq_sub_le_sq_of_mem hpx_lo hpx_hi (le_of_lt hμ_pos) hμ_le
  have hvar_single_y :
      avgL (K + h) (K + h) (fun u v => (((runBlock hh W K u v).py : ℝ) - μ) ^ 2) ≤ ((K + h : ℝ) ^ 2) := by
    rw [← avgL_const (K + h) (K + h) ((K + h : ℝ) ^ 2)]
    apply avgL_mono (K + h) (K + h)
    intro u v _ _
    have hpy_lo : (0 : ℝ) ≤ ((runBlock hh W K u v).py : ℝ) := Nat.cast_nonneg _
    have hpy_hi : ((runBlock hh W K u v).py : ℝ) ≤ (K + h : ℝ) := by
      exact_mod_cast (runBlock_py_bounds hh W K u v).2
    exact sq_sub_le_sq_of_mem hpy_lo hpy_hi (le_of_lt hμ_pos) hμ_le
  have habs_x :
      avgL M M (fun u v => |((runBlocks hh W K N u v).px : ℝ) - (N : ℝ) * μ|) ≤ (m : ℝ) * (K + h : ℝ) := by
    have hcs := avgL_cauchy_schwarz M M (fun u v => |((runBlocks hh W K N u v).px : ℝ) - (N : ℝ) * μ|)
    simp_rw [sq_abs] at hcs
    rw [avgL_runBlocks_var_px hh W K N M M hMN hMN] at hcs
    have hle2 : (avgL M M (fun u v => |((runBlocks hh W K N u v).px : ℝ) - (N : ℝ) * μ|)) ^ 2 ≤
        ((m : ℝ) * (K + h : ℝ)) ^ 2 := by
      have hN_eq : (N : ℝ) = (m : ℝ) ^ 2 := by simp [N]; ring
      calc (avgL M M (fun u v => |((runBlocks hh W K N u v).px : ℝ) - (N : ℝ) * μ|)) ^ 2
          ≤ (N : ℝ) * avgL (K + h) (K + h) (fun u v => (((runBlock hh W K u v).px : ℝ) - μ) ^ 2) := hcs
        _ ≤ (N : ℝ) * ((K + h : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hvar_single_x (le_of_lt hN_pos)
        _ = ((m : ℝ) * (K + h : ℝ)) ^ 2 := by rw [hN_eq]; ring
    exact le_of_sq_le_sq_nonneg (by positivity) hle2
  have habs_y :
      avgL M M (fun u v => |((runBlocks hh W K N u v).py : ℝ) - (N : ℝ) * μ|) ≤ (m : ℝ) * (K + h : ℝ) := by
    have hcs := avgL_cauchy_schwarz M M (fun u v => |((runBlocks hh W K N u v).py : ℝ) - (N : ℝ) * μ|)
    simp_rw [sq_abs] at hcs
    have hsym := avgL_runBlock_sym hh hCert.2.2.1 K
    have hvy := avgL_runBlocks_var_py hh W K N M M hMN hMN
    dsimp only at hvy
    rw [hsym] at hvy
    rw [hvy] at hcs
    have hle2 : (avgL M M (fun u v => |((runBlocks hh W K N u v).py : ℝ) - (N : ℝ) * μ|)) ^ 2 ≤
        ((m : ℝ) * (K + h : ℝ)) ^ 2 := by
      have hN_eq : (N : ℝ) = (m : ℝ) ^ 2 := by simp [N]; ring
      calc (avgL M M (fun u v => |((runBlocks hh W K N u v).py : ℝ) - (N : ℝ) * μ|)) ^ 2
          ≤ (N : ℝ) * avgL (K + h) (K + h) (fun u v => (((runBlock hh W K u v).py : ℝ) - μ) ^ 2) := hcs
        _ ≤ (N : ℝ) * ((K + h : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hvar_single_y (le_of_lt hN_pos)
        _ = ((m : ℝ) * (K + h : ℝ)) ^ 2 := by rw [hN_eq]; ring
    exact le_of_sq_le_sq_nonneg (by positivity) hle2
  -- Step 5: Combine with Bellman lower bound and divide by `n`
  have hbell := avgL_runBlock_bellman hh hCert K
  dsimp only at hbell
  have hE_lcs : (N : ℝ) * (γ * μ - C0) - 2 * (m : ℝ) * (K + h : ℝ) ≤ expectedLCS n := by
    have hNm : (N : ℝ) * (γ * μ - C0) ≤
        (N : ℝ) * avgL (K + h) (K + h) (fun u v => ((runBlock hh W K u v).m : ℝ)) :=
      mul_le_mul_of_nonneg_left hbell (le_of_lt hN_pos)
    linarith
  have hfinal_div : γ - ε ≤ expectedLCS n / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have hN_eq : (N : ℝ) = (m : ℝ) * (m : ℝ) := by simp [N]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hdiff_n : γ * ((n : ℝ) - (N : ℝ) * μ) ≤ γ := by
      have h1 : (n : ℝ) - (N : ℝ) * μ ≤ 1 := by linarith
      calc γ * ((n : ℝ) - (N : ℝ) * μ) ≤ γ * 1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hγpos)
        _ = γ := mul_one γ
    have htail : γ + 2 * (m : ℝ) * (K + h : ℝ) ≤ (ε / 2) * (n : ℝ) := by
      have hA : γ + 2 * (K + h : ℝ) < (ε / 2) * ((m : ℝ) * μ) := by
        rwa [div_lt_iff₀ (mul_pos hm_pos hμ_pos)] at hm_eps
      have hB : (m : ℝ) * (γ + 2 * (K + h : ℝ)) ≤ (ε / 2) * ((N : ℝ) * μ) := by
        rw [hN_eq]
        have := mul_le_mul_of_nonneg_left (le_of_lt hA) (le_of_lt hm_pos)
        linarith
      have hC : γ + 2 * (m : ℝ) * (K + h : ℝ) ≤ (m : ℝ) * (γ + 2 * (K + h : ℝ)) := by
        have hγm : γ ≤ (m : ℝ) * γ := by
          calc γ = 1 * γ := (one_mul γ).symm
            _ ≤ (m : ℝ) * γ := mul_le_mul_of_nonneg_right hm1 (le_of_lt hγpos)
        linarith
      have hD : (ε / 2) * ((N : ℝ) * μ) ≤ (ε / 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hn_ge (by linarith)
      linarith
    have hC0_n : (N : ℝ) * C0 ≤ (ε / 2) * (n : ℝ) := by
      have hA : C0 < (ε / 2) * μ := by rwa [div_lt_iff₀ hμ_pos] at hC0_div
      have hB : (N : ℝ) * C0 ≤ (ε / 2) * ((N : ℝ) * μ) := by
        have := mul_le_mul_of_nonneg_left (le_of_lt hA) (le_of_lt hN_pos)
        linarith
      have hC : (ε / 2) * ((N : ℝ) * μ) ≤ (ε / 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hn_ge (by linarith)
      linarith
    linarith
  have hle_cs := expectedLCS_div_le_chvatalSankoff4 hn_pos_nat
  linarith

end QuenchCerts

