module

public import QuenchCerts.Definitions
public import Mathlib.Analysis.Subadditive
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Combinatorial LCS Properties, Finite-List Expectation Operator, and Fekete's Lemma

Establishes:
1. Exact characterization of `lcsLen u v` as the maximum length of a common `List.Sublist` of `u` and `v`,
   superadditivity `lcsLen u₁ v₁ + lcsLen u₂ v₂ ≤ lcsLen (u₁ ++ u₂) (v₁ ++ v₂)`, and prefix-truncation
   Lipschitz bound `lcsLen u v ≤ lcsLen (u.take n) (v.take n) + (u.length - n) + (v.length - n)`.
2. The recursive uniform expectation operator `avgL nx ny f` over `List (Fin 4) × List (Fin 4)` of lengths
   `(nx, ny)`, its linearity, swap symmetry, concatenation factorization, Cauchy–Schwarz inequality,
   and exact equality `expectedLCS n = avgL n n (fun u v => (lcsLen u v : ℝ))`.
3. Fekete's lemma: `Filter.Tendsto (fun n => expectedLCS n / n) Filter.atTop (nhds chvatalSankoff4)`
   and `expectedLCS n / n ≤ chvatalSankoff4` for every `n ≥ 1`.
-/

@[expose] public section

namespace QuenchCerts

open Finset BigOperators Filter
open scoped Topology

/-! ## Section 1: Exact `List.Sublist` characterization of `lcsLen` -/

lemma exists_sublist_lcsLen :
    ∀ (u v : List (Fin 4)),
      ∃ c : List (Fin 4), List.Sublist c u ∧ List.Sublist c v ∧ c.length = lcsLen u v
  | [], v => ⟨[], List.Sublist.slnil, List.nil_sublist v, by simp [lcsLen]⟩
  | a :: u, [] => ⟨[], List.nil_sublist (a :: u), List.Sublist.slnil, by simp [lcsLen]⟩
  | a :: u, b :: v => by
      by_cases hab : a = b
      · obtain ⟨c, hcu, hcv, hlen⟩ := exists_sublist_lcsLen u v
        refine ⟨a :: c, List.Sublist.cons_cons a hcu, ?_, ?_⟩
        · simpa [hab] using List.Sublist.cons_cons b hcv
        · simp [lcsLen, hab, hlen]
      · obtain ⟨c₁, h1u, h1v, hl1⟩ := exists_sublist_lcsLen u (b :: v)
        obtain ⟨c₂, h2u, h2v, hl2⟩ := exists_sublist_lcsLen (a :: u) v
        by_cases hle : lcsLen (a :: u) v ≤ lcsLen u (b :: v)
        · refine ⟨c₁, List.Sublist.cons a h1u, h1v, ?_⟩
          simp [lcsLen, hab, hl1, max_eq_left hle]
        · refine ⟨c₂, h2u, List.Sublist.cons b h2v, ?_⟩
          have hlt : lcsLen u (b :: v) ≤ lcsLen (a :: u) v := le_of_not_ge hle
          simp [lcsLen, hab, hl2, max_eq_right hlt]

lemma sublist_length_le_lcsLen :
    ∀ (u v c : List (Fin 4)), List.Sublist c u → List.Sublist c v → c.length ≤ lcsLen u v
  | [], _, c, hcu, _ => by
      have hc : c = [] := List.sublist_nil.mp hcu
      subst hc; simp [lcsLen]
  | _ :: _, [], c, _, hcv => by
      have hc : c = [] := List.sublist_nil.mp hcv
      subst hc; simp [lcsLen]
  | a :: u, b :: v, c, hcu, hcv => by
      simp only [lcsLen]
      split_ifs with hab
      · cases hcu with
        | cons _ hcu' =>
          cases hcv with
          | cons _ hcv' =>
            have ih := sublist_length_le_lcsLen u v c hcu' hcv'
            omega
          | cons_cons _ hcv' =>
            rename_i c'
            have hcu'' : List.Sublist c' u := (List.sublist_cons_self b c').trans hcu'
            have ih := sublist_length_le_lcsLen u v c' hcu'' hcv'
            simp only [List.length_cons]
            omega
        | cons_cons _ hcu' =>
          rename_i c'
          cases hcv with
          | cons _ hcv' =>
            have hcv'' : List.Sublist c' v := (List.sublist_cons_self a c').trans hcv'
            have ih := sublist_length_le_lcsLen u v c' hcu' hcv''
            simp only [List.length_cons]
            omega
          | cons_cons _ hcv' =>
            have ih := sublist_length_le_lcsLen u v c' hcu' hcv'
            simp only [List.length_cons]
            omega
      · cases hcu with
        | cons _ hcu' =>
          have ih := sublist_length_le_lcsLen u (b :: v) c hcu' hcv
          exact le_trans ih (le_max_left _ _)
        | cons_cons _ hcu' =>
          cases hcv with
          | cons _ hcv' =>
            have ih := sublist_length_le_lcsLen (a :: u) v _ (List.Sublist.cons_cons a hcu') hcv'
            exact le_trans ih (le_max_right _ _)
          | cons_cons _ _ =>
            exact absurd rfl hab

lemma lcsLen_le_left (u v : List (Fin 4)) : lcsLen u v ≤ u.length := by
  obtain ⟨c, hcu, _, hl⟩ := exists_sublist_lcsLen u v
  rw [← hl]
  exact hcu.length_le

lemma lcsLen_le_right (u v : List (Fin 4)) : lcsLen u v ≤ v.length := by
  obtain ⟨c, _, hcv, hl⟩ := exists_sublist_lcsLen u v
  rw [← hl]
  exact hcv.length_le

lemma lcsLen_append_ge (u₁ u₂ v₁ v₂ : List (Fin 4)) :
    lcsLen u₁ v₁ + lcsLen u₂ v₂ ≤ lcsLen (u₁ ++ u₂) (v₁ ++ v₂) := by
  obtain ⟨c₁, h1u, h1v, hl1⟩ := exists_sublist_lcsLen u₁ v₁
  obtain ⟨c₂, h2u, h2v, hl2⟩ := exists_sublist_lcsLen u₂ v₂
  rw [← hl1, ← hl2, ← List.length_append]
  exact sublist_length_le_lcsLen _ _ _ (h1u.append h2u) (h1v.append h2v)

lemma lcsLen_append_le_left (u₁ u₂ v : List (Fin 4)) :
    lcsLen (u₁ ++ u₂) v ≤ lcsLen u₁ v + u₂.length := by
  obtain ⟨c, hcu, hcv, hl⟩ := exists_sublist_lcsLen (u₁ ++ u₂) v
  obtain ⟨c₁, c₂, rfl, hc1, hc2⟩ := List.sublist_append_iff.mp hcu
  have h1 : c₁.length ≤ lcsLen u₁ v :=
    sublist_length_le_lcsLen u₁ v c₁ hc1 ((List.sublist_append_left c₁ c₂).trans hcv)
  have h2 : c₂.length ≤ u₂.length := hc2.length_le
  rw [← hl, List.length_append]
  omega

lemma lcsLen_append_le_right (u v₁ v₂ : List (Fin 4)) :
    lcsLen u (v₁ ++ v₂) ≤ lcsLen u v₁ + v₂.length := by
  obtain ⟨c, hcu, hcv, hl⟩ := exists_sublist_lcsLen u (v₁ ++ v₂)
  obtain ⟨c₁, c₂, rfl, hc1, hc2⟩ := List.sublist_append_iff.mp hcv
  have h1 : c₁.length ≤ lcsLen u v₁ :=
    sublist_length_le_lcsLen u v₁ c₁ ((List.sublist_append_left c₁ c₂).trans hcu) hc1
  have h2 : c₂.length ≤ v₂.length := hc2.length_le
  rw [← hl, List.length_append]
  omega

lemma lcsLen_take_ge (u v : List (Fin 4)) (n : ℕ) :
    lcsLen u v ≤ lcsLen (u.take n) (v.take n) + (u.length - n) + (v.length - n) := by
  have hu : u = u.take n ++ u.drop n := (List.take_append_drop n u).symm
  have hv : v = v.take n ++ v.drop n := (List.take_append_drop n v).symm
  have h1 : lcsLen u v ≤ lcsLen (u.take n) v + (u.drop n).length := by
    conv_lhs => rw [hu]
    exact lcsLen_append_le_left (u.take n) (u.drop n) v
  have h2 : lcsLen (u.take n) v ≤ lcsLen (u.take n) (v.take n) + (v.drop n).length := by
    conv_lhs => rw [hv]
    exact lcsLen_append_le_right (u.take n) (v.take n) (v.drop n)
  rw [List.length_drop] at h1
  rw [List.length_drop] at h2
  omega

/-! ## Section 2: Recursive finite-list uniform expectation operator `avgL` -/

/-- Uniform expectation over a single four-letter list of length `m`. -/
noncomputable def avgR : ℕ → (List (Fin 4) → ℝ) → ℝ
  | 0,     g => g []
  | m + 1, g => (1 / 4 : ℝ) * ∑ b : Fin 4, avgR m (fun v => g (b :: v))

/-- Exact uniform expectation of `f u v` over pairs of four-letter lists `(u, v)` of lengths
    `(nx, ny)`, defined by nested structural recursion so all reduction rules hold by `rfl`. -/
noncomputable def avgL : ℕ → ℕ → (List (Fin 4) → List (Fin 4) → ℝ) → ℝ
  | 0,     m, f => avgR m (f [])
  | n + 1, m, f => (1 / 4 : ℝ) * ∑ a : Fin 4, avgL n m (fun u v => f (a :: u) v)

lemma avgL_zero_zero (f : List (Fin 4) → List (Fin 4) → ℝ) :
    avgL 0 0 f = f [] [] := rfl

lemma avgL_succ_left (n m : ℕ) (f : List (Fin 4) → List (Fin 4) → ℝ) :
    avgL (n + 1) m f = (1 / 4 : ℝ) * ∑ a : Fin 4, avgL n m (fun u v => f (a :: u) v) := rfl

lemma avgL_succ_right : ∀ (n m : ℕ) (f : List (Fin 4) → List (Fin 4) → ℝ),
    avgL n (m + 1) f = (1 / 4 : ℝ) * ∑ b : Fin 4, avgL n m (fun u v => f u (b :: v))
  | 0, _, _ => rfl
  | n + 1, m, f => by
      simp only [avgL_succ_left]
      have ih : ∀ a : Fin 4,
          avgL n (m + 1) (fun u v => f (a :: u) v) =
            (1 / 4 : ℝ) * ∑ b : Fin 4, avgL n m (fun u v => f (a :: u) (b :: v)) :=
        fun a => avgL_succ_right n m (fun u v => f (a :: u) v)
      simp_rw [ih, ← Finset.mul_sum]
      rw [Finset.sum_comm]

lemma avgL_succ_succ (n m : ℕ) (f : List (Fin 4) → List (Fin 4) → ℝ) :
    avgL (n + 1) (m + 1) f =
      (1 / 16 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, avgL n m (fun u v => f (a :: u) (b :: v)) := by
  rw [avgL_succ_left]
  simp_rw [avgL_succ_right, ← Finset.mul_sum]
  ring

lemma avgL_congr : ∀ (n m : ℕ) {f g : List (Fin 4) → List (Fin 4) → ℝ},
    (∀ u v, u.length = n → v.length = m → f u v = g u v) →
    avgL n m f = avgL n m g
  | 0, 0, _, _, h => h [] [] rfl rfl
  | n + 1, m, _, _, h => by
      simp only [avgL_succ_left]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      exact avgL_congr n m (fun u v hu hv => h (a :: u) v (by simp [hu]) hv)
  | 0, m + 1, _, _, h => by
      simp only [avgL_succ_right]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      exact avgL_congr 0 m (fun u v hu hv => h u (b :: v) hu (by simp [hv]))

lemma avgL_const : ∀ (n m : ℕ) (c : ℝ), avgL n m (fun _ _ => c) = c
  | 0, 0, _ => rfl
  | n + 1, m, c => by
      rw [avgL_succ_left]
      simp_rw [avgL_const n m c]
      simp
  | 0, m + 1, c => by
      rw [avgL_succ_right]
      simp_rw [avgL_const 0 m c]
      simp

lemma avgL_add : ∀ (n m : ℕ) (f g : List (Fin 4) → List (Fin 4) → ℝ),
    avgL n m (fun u v => f u v + g u v) = avgL n m f + avgL n m g
  | 0, 0, _, _ => rfl
  | n + 1, m, f, g => by
      simp only [avgL_succ_left, avgL_add n m, Finset.sum_add_distrib, mul_add]
  | 0, m + 1, f, g => by
      simp only [avgL_succ_right, avgL_add 0 m, Finset.sum_add_distrib, mul_add]

lemma avgL_mul_left : ∀ (n m : ℕ) (c : ℝ) (f : List (Fin 4) → List (Fin 4) → ℝ),
    avgL n m (fun u v => c * f u v) = c * avgL n m f
  | 0, 0, _, _ => rfl
  | n + 1, m, c, f => by
      simp only [avgL_succ_left, avgL_mul_left n m c, ← Finset.mul_sum]; ring
  | 0, m + 1, c, f => by
      simp only [avgL_succ_right, avgL_mul_left 0 m c, ← Finset.mul_sum]; ring

lemma avgL_sub (n m : ℕ) (f g : List (Fin 4) → List (Fin 4) → ℝ) :
    avgL n m (fun u v => f u v - g u v) = avgL n m f - avgL n m g := by
  have h1 : (fun u v => f u v - g u v) = (fun u v => f u v + (-1 : ℝ) * g u v) := by
    ext u v; ring
  rw [h1, avgL_add, avgL_mul_left]; ring

lemma avgL_mono : ∀ (n m : ℕ) {f g : List (Fin 4) → List (Fin 4) → ℝ},
    (∀ u v, u.length = n → v.length = m → f u v ≤ g u v) →
    avgL n m f ≤ avgL n m g
  | 0, 0, _, _, h => h [] [] rfl rfl
  | n + 1, m, _, _, h => by
      simp only [avgL_succ_left]
      gcongr with a _
      exact avgL_mono n m (fun u v hu hv => h (a :: u) v (by simp [hu]) hv)
  | 0, m + 1, _, _, h => by
      simp only [avgL_succ_right]
      gcongr with b _
      exact avgL_mono 0 m (fun u v hu hv => h u (b :: v) hu (by simp [hv]))

lemma avgL_nonneg (n m : ℕ) {f : List (Fin 4) → List (Fin 4) → ℝ}
    (h : ∀ u v, u.length = n → v.length = m → 0 ≤ f u v) : 0 ≤ avgL n m f := by
  have := avgL_mono n m h
  rwa [avgL_const] at this

lemma avgL_swap : ∀ (n m : ℕ) (f : List (Fin 4) → List (Fin 4) → ℝ),
    avgL n m (fun u v => f v u) = avgL m n f
  | 0, 0, _ => rfl
  | n + 1, m, f => by
      rw [avgL_succ_left, avgL_succ_right]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      exact avgL_swap n m (fun u v => f u (a :: v))
  | 0, m + 1, f => by
      rw [avgL_succ_right, avgL_succ_left]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      exact avgL_swap 0 m (fun u v => f (b :: u) v)

lemma avgL_append_left : ∀ (n₁ n₂ m : ℕ) (f : List (Fin 4) → List (Fin 4) → ℝ),
    avgL (n₁ + n₂) m f =
      avgL n₁ 0 (fun u₁ _ => avgL n₂ m (fun u₂ v => f (u₁ ++ u₂) v))
  | 0, n₂, m, f => by simp [avgL_zero_zero]
  | n₁ + 1, n₂, m, f => by
      have hsucc : n₁ + 1 + n₂ = (n₁ + n₂) + 1 := by omega
      rw [hsucc, avgL_succ_left, avgL_succ_left]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      exact avgL_append_left n₁ n₂ m (fun u v => f (a :: u) v)

lemma avgL_append_right : ∀ (n m₁ m₂ : ℕ) (f : List (Fin 4) → List (Fin 4) → ℝ),
    avgL n (m₁ + m₂) f =
      avgL 0 m₁ (fun _ v₁ => avgL n m₂ (fun u v₂ => f u (v₁ ++ v₂)))
  | n, 0, m₂, f => by simp [avgL_zero_zero]
  | n, m₁ + 1, m₂, f => by
      have hsucc : m₁ + 1 + m₂ = (m₁ + m₂) + 1 := by omega
      rw [hsucc, avgL_succ_right, avgL_succ_right]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      exact avgL_append_right n m₁ m₂ (fun u v => f u (b :: v))

lemma avgL_append (n₁ n₂ m₁ m₂ : ℕ) (f : List (Fin 4) → List (Fin 4) → ℝ) :
    avgL (n₁ + n₂) (m₁ + m₂) f =
      avgL n₁ m₁ (fun u₁ v₁ => avgL n₂ m₂ (fun u₂ v₂ => f (u₁ ++ u₂) (v₁ ++ v₂))) := by
  induction n₁ generalizing f with
  | zero =>
    simp only [Nat.zero_add]
    rw [avgL_append_right n₂ m₁ m₂ f]
    apply avgL_congr 0 m₁
    intro u₁ v₁ hu₁ _
    have hu : u₁ = [] := List.eq_nil_of_length_eq_zero hu₁
    subst hu
    rfl
  | succ n₁ ih =>
    have hsucc : n₁ + 1 + n₂ = (n₁ + n₂) + 1 := by omega
    rw [hsucc, avgL_succ_left, avgL_succ_left]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    exact ih (fun u v => f (a :: u) v)

lemma avgL_take_eq {n m M N : ℕ} (hn : n ≤ M) (hm : m ≤ N)
    (f : List (Fin 4) → List (Fin 4) → ℝ) :
    avgL M N (fun u v => f (u.take n) (v.take m)) = avgL n m f := by
  have hM : M = n + (M - n) := by omega
  have hN : N = m + (N - m) := by omega
  rw [hM, hN, avgL_append]
  apply avgL_congr n m
  intro u₁ v₁ hu₁ hv₁
  have : ∀ u₂ v₂, f ((u₁ ++ u₂).take n) ((v₁ ++ v₂).take m) = f u₁ v₁ := by
    intro u₂ v₂
    rw [List.take_left' hu₁, List.take_left' hv₁]
  simp_rw [this]
  exact avgL_const (M - n) (N - m) (f u₁ v₁)

lemma avgL_cauchy_schwarz (n m : ℕ) (f : List (Fin 4) → List (Fin 4) → ℝ) :
    (avgL n m f) ^ 2 ≤ avgL n m (fun u v => (f u v) ^ 2) := by
  set μ := avgL n m f
  have h0 : 0 ≤ avgL n m (fun u v => (f u v - μ) ^ 2) :=
    avgL_nonneg n m (fun _ _ _ _ => sq_nonneg _)
  have hexp : (fun u v => (f u v - μ) ^ 2) =
      (fun u v => (f u v) ^ 2 + ((-2 * μ) * f u v + μ ^ 2)) := by
    ext u v; ring
  rw [hexp, avgL_add, avgL_add, avgL_mul_left, avgL_const] at h0
  nlinarith

/-! ## Section 3: Exact equivalence between `avgL` and `expectedLCS` -/

lemma avgL_eq_sum : ∀ (n m : ℕ) (f : List (Fin 4) → List (Fin 4) → ℝ),
    avgL n m f =
      ((4 : ℝ) ^ (n + m))⁻¹ *
        ∑ x : Fin n → Fin 4, ∑ y : Fin m → Fin 4, f (List.ofFn x) (List.ofFn y)
  | 0, 0, f => by
      simp [avgL_zero_zero]
  | n + 1, m, f => by
      rw [avgL_succ_left]
      simp_rw [avgL_eq_sum n m]
      rw [← Finset.mul_sum]
      have hcard :
          ∑ x : Fin (n + 1) → Fin 4, ∑ y : Fin m → Fin 4, f (List.ofFn x) (List.ofFn y) =
            ∑ a : Fin 4, ∑ x : Fin n → Fin 4, ∑ y : Fin m → Fin 4,
              f (a :: List.ofFn x) (List.ofFn y) := by
        let e : (Fin (n + 1) → Fin 4) ≃ Fin 4 × (Fin n → Fin 4) :=
          { toFun := fun x => (x 0, fun i => x i.succ)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun x => by
              funext i
              refine Fin.cases ?_ ?_ i
              · rfl
              · intro j; rfl
            right_inv := fun p => by
              ext
              · rfl
              · rfl }
        rw [Fintype.sum_equiv e _
              (fun p => ∑ y : Fin m → Fin 4, f (p.1 :: List.ofFn p.2) (List.ofFn y))]
        · rw [Fintype.sum_prod_type]
        · intro x
          apply Finset.sum_congr rfl
          intro y _
          congr 1
          exact List.ofFn_succ (f := x)
      rw [hcard, show n + 1 + m = (n + m) + 1 by omega, pow_succ]
      ring
  | 0, m + 1, f => by
      rw [avgL_succ_right]
      simp_rw [avgL_eq_sum 0 m]
      rw [← Finset.mul_sum]
      have hcard :
          ∑ x : Fin 0 → Fin 4, ∑ y : Fin (m + 1) → Fin 4, f (List.ofFn x) (List.ofFn y) =
            ∑ b : Fin 4, ∑ x : Fin 0 → Fin 4, ∑ y : Fin m → Fin 4,
              f (List.ofFn x) (b :: List.ofFn y) := by
        let e : (Fin (m + 1) → Fin 4) ≃ Fin 4 × (Fin m → Fin 4) :=
          { toFun := fun y => (y 0, fun i => y i.succ)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun y => by
              funext i
              refine Fin.cases ?_ ?_ i
              · rfl
              · intro j; rfl
            right_inv := fun p => by
              ext
              · rfl
              · rfl }
        simp only [Fintype.sum_unique, List.ofFn_zero]
        rw [Fintype.sum_equiv e _ (fun p => f [] (p.1 :: List.ofFn p.2))]
        · rw [Fintype.sum_prod_type]
        · intro y
          congr 1
          exact List.ofFn_succ (f := y)
      rw [hcard, Nat.zero_add, Nat.zero_add, pow_succ]
      ring

lemma expectedLCS_eq_avgL (n : ℕ) :
    expectedLCS n = avgL n n (fun u v => (lcsLen u v : ℝ)) := by
  unfold expectedLCS
  rw [avgL_eq_sum, two_mul]

/-! ## Section 4: Superadditivity and Fekete's Lemma (`tendsto_chvatalSankoff4`) -/

lemma expectedLCS_superadditive (n m : ℕ) :
    expectedLCS n + expectedLCS m ≤ expectedLCS (n + m) := by
  rw [expectedLCS_eq_avgL, expectedLCS_eq_avgL, expectedLCS_eq_avgL, avgL_append]
  have h1 :
      avgL n n (fun u₁ v₁ => (lcsLen u₁ v₁ : ℝ)) + avgL m m (fun u₂ v₂ => (lcsLen u₂ v₂ : ℝ)) =
        avgL n n (fun u₁ v₁ => avgL m m (fun u₂ v₂ => (lcsLen u₁ v₁ : ℝ) + (lcsLen u₂ v₂ : ℝ))) := by
    simp_rw [avgL_add, avgL_const]
  rw [h1]
  apply avgL_mono n n
  intro u₁ v₁ _ _
  apply avgL_mono m m
  intro u₂ v₂ _ _
  exact_mod_cast lcsLen_append_ge u₁ u₂ v₁ v₂

lemma expectedLCS_le (n : ℕ) : expectedLCS n ≤ (n : ℝ) := by
  rw [expectedLCS_eq_avgL]
  calc avgL n n (fun u v => (lcsLen u v : ℝ))
      ≤ avgL n n (fun _ _ => (n : ℝ)) := by
        apply avgL_mono n n
        intro u v hu _
        rw [← hu]
        exact_mod_cast lcsLen_le_left u v
    _ = (n : ℝ) := avgL_const n n (n : ℝ)

lemma neg_expectedLCS_subadditive : Subadditive (fun n : ℕ => -expectedLCS n) := by
  intro n m
  linarith [expectedLCS_superadditive n m]

lemma neg_expectedLCS_bddBelow : BddBelow (Set.range (fun n : ℕ => (-expectedLCS n) / (n : ℝ))) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [le_div_iff₀ hpos]
    linarith [expectedLCS_le n]

lemma chvatalSankoff4_eq_neg_lim :
    chvatalSankoff4 = -neg_expectedLCS_subadditive.lim := by
  unfold chvatalSankoff4
  rw [Subadditive.lim, ← Real.sSup_neg]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_neg]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, by ring⟩
  · rintro ⟨n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    have hdiv : expectedLCS n / (n : ℝ) = -((-expectedLCS n) / (n : ℝ)) := by ring
    linarith

/-- Fekete's lemma: `expectedLCS n / n` converges to `chvatalSankoff4` as `n → ∞`. -/
theorem tendsto_chvatalSankoff4 :
    Tendsto (fun n : ℕ => expectedLCS n / (n : ℝ)) atTop (𝓝 chvatalSankoff4) := by
  have h := neg_expectedLCS_subadditive.tendsto_lim neg_expectedLCS_bddBelow
  have hneg := h.neg
  rw [← chvatalSankoff4_eq_neg_lim] at hneg
  refine hneg.congr fun n => ?_
  ring

/-- For every `n ≥ 1`, `expectedLCS n / n ≤ chvatalSankoff4`. -/
lemma expectedLCS_div_le_chvatalSankoff4 {n : ℕ} (hn : 0 < n) :
    expectedLCS n / (n : ℝ) ≤ chvatalSankoff4 := by
  rw [chvatalSankoff4_eq_neg_lim]
  have h := neg_expectedLCS_subadditive.lim_le_div neg_expectedLCS_bddBelow (Nat.ne_of_gt hn)
  have : -expectedLCS n / (n : ℝ) = -(expectedLCS n / (n : ℝ)) := by ring
  linarith

end QuenchCerts
