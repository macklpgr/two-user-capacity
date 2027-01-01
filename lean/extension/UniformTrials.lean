import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite uniform sampling. Swapping an entry of a random book with a fresh
letter gives both the marginal law and independence at distinct entries. -/
noncomputable section
namespace ZCorner.Trials
open Finset Fintype Filter Topology
open scoped Classical BigOperators

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

theorem pair_mean (f : A × B → ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a,b) := by
  rw [← Finset.expect_product, univ_product_univ]

variable [Nonempty A]

theorem refresh [DecidableEq I] (i : I) (f : (I → A) → ℝ) :
    (𝔼 w, f w) = 𝔼 w, 𝔼 a, f (Function.update w i a) := by
  let swap : (I → A) × A → (I → A) × A := fun p =>
    (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨w, a⟩
    simp [swap]
  have h := Fintype.expect_equiv (Equiv.mk swap swap inv inv)
    (fun p => f (Function.update p.1 i p.2)) (fun p => f p.1) (fun _ => rfl)
  rw [pair_mean, pair_mean (fun p : (I → A) × A => f p.1)] at h
  simpa only [Fintype.expect_const] using h.symm

theorem entry [DecidableEq I] (i : I) (f : A → ℝ) :
    (𝔼 w : I → A, f (w i)) = 𝔼 a, f a := by
  rw [refresh i]
  simp only [Function.update_self, Fintype.expect_const]

theorem entries [DecidableEq I] {i j : I} (h : i ≠ j) (f : A → A → ℝ) :
    (𝔼 w : I → A, f (w i) (w j)) = 𝔼 a, 𝔼 b, f a b := by
  rw [refresh j]
  simp only [Function.update_of_ne h, Function.update_self]
  exact entry i (fun a => 𝔼 b, f a b)

omit [Nonempty A] in
theorem independent_product [DecidableEq I] (f : I → A → ℝ) :
    (𝔼 w : I → A, ∏ i, f i (w i)) = ∏ i, 𝔼 a, f i a := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow,
    Finset.prod_div_distrib, Finset.prod_const, card_univ, Fintype.prod_sum]

omit [Nonempty A] in
theorem paired_words {k : ℕ} (f : (Fin k → A × B) → ℝ) :
    (𝔼 a : Fin k → A, 𝔼 b : Fin k → B, f (fun i => (a i, b i))) = 𝔼 w, f w := by
  rw [← pair_mean (fun p : (Fin k → A) × (Fin k → B) => f (fun i => (p.1 i, p.2 i)))]
  exact Fintype.expect_equiv
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => A) (fun _ => B)).symm _ _ (fun _ => rfl)

theorem variance (f : A → ℝ) (hf : (𝔼 a, f a) = 0) (k : ℕ) :
    (𝔼 w : Fin k → A, (∑ i, f (w i)) ^ 2) = k * (𝔼 a, f a ^ 2) := by
  have expand (w : Fin k → A) : (∑ i, f (w i))^2 = ∑ i, ∑ j, f (w i) * f (w j) := by
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [expand, expect_sum_comm]
  have off : ∀ i j : Fin k, j ≠ i → (𝔼 w : Fin k → A, f (w i) * f (w j)) = 0 := by
    intro i j h
    rw [entries h.symm (fun a b => f a * f b)]
    simp only [← Finset.mul_expect, hf, mul_zero, expect_const_zero]
  have diag : ∀ i : Fin k, (∑ j, 𝔼 w : Fin k → A, f (w i) * f (w j)) = 𝔼 a, f a * f a := by
    intro i
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ h => off i j h)]
    exact entry i (fun a => f a * f a)
  simp only [diag, sq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Lower-tail weak law for a real statistic of an arbitrary finite sample. -/
theorem weak_law (f : A → ℝ) {r ε : ℝ} (hr : r < 𝔼 a, f a) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (𝔼 w : Fin k → A,
      if (∑ i, f (w i)) < k * r then (1 : ℝ) else 0) < ε := by
  let μ := 𝔼 a, f a
  let g := fun a => f a - μ
  have hg : (𝔼 a, g a) = 0 := by
    simp only [g, expect_sub_distrib, Fintype.expect_const, μ, sub_self]
  have hd : 0 < μ - r := sub_pos.mpr hr
  have lim : Tendsto (fun k : ℕ => ((𝔼 a, g a ^ 2) / (μ-r)^2) / k)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ((eventually_gt_atTop 0).and (lim.eventually_lt_const he)).mono ?_
  rintro k ⟨hk,hk'⟩
  have hpos : 0 < (k : ℝ) * (μ-r) := by positivity
  refine lt_of_le_of_lt ?_ hk'
  calc
    _ ≤ 𝔼 w : Fin k → A, (∑ i, g (w i))^2 / (k * (μ-r))^2 := by
      apply expect_le_expect
      intro w _
      split
      next h =>
        apply (one_le_div (by positivity)).mpr
        rw [← neg_sq (∑ i, g (w i))]
        apply pow_le_pow_left₀ hpos.le
        simp only [g, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      next => positivity
    _ = _ := by
      rw [← Finset.expect_div, variance _ hg]
      field_simp

end ZCorner.Trials
