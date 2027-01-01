import FibreEntropy

/-! The two information terms expressed using entropies of output words. -/
noncomputable section
namespace ZCorner.FiniteLaw
open Finset Trials
open scoped Classical BigOperators

variable {A B O : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem entropy_mean (x : A → O) :
    entropy x = 𝔼 i, Real.log ((Fintype.card A : ℝ) / (cell x i).card) / Real.log 2 := by
  unfold entropy bits
  conv_lhs => lhs; rw [← Fintype.expect_const (ι := A) (Real.log (Fintype.card A) / Real.log 2)]
  rw [← expect_sub_distrib]
  apply expect_congr rfl
  intro i _
  rw [Real.log_div (by positivity) (Nat.cast_pos.mpr (cell_pos _ _)).ne', sub_div]

omit [Nonempty A] [Nonempty B] in
theorem mass (f : A → B → O) (p : A × B) :
    Link.marginal f (f p.1 p.2) =
      (cell (fun t : A × B => f t.1 t.2) p).card / (Fintype.card A : ℝ) := by
  rw [Link.marginal, Fintype.expect_eq_sum_div_card]
  congr 1
  unfold Link.row cell
  simp only [← sum_boole (R := ℝ)]
  rw [Fintype.sum_prod_type]

theorem split_info (f : A → B → O) :
    Link.information f = entropy (fun p : A × B => f p.1 p.2) - 𝔼 a, entropy (f a) := by
  rw [Link.information_eq, entropy_mean, pair_mean (fun p : A × B =>
    Real.log ((Fintype.card B : ℝ) / Link.row f p.1 (f p.1 p.2)) / Real.log 2)]
  congr 1
  · apply expect_congr rfl
    intro p _
    rw [mass f p, Fintype.card_prod, Nat.cast_mul, div_div_eq_mul_div, mul_comm]
  · simp only [entropy_mean,Link.row,cell]

theorem noiseless (x : A → O) :
    Link.information (fun a (_ : B) => x a) = entropy x := by
  rw [Link.information_eq,entropy_mean,pair_mean,pair_mean]
  have h (a : A) : Link.marginal (fun i (_ : B) => x i) (x a) =
      ((cell x a).card : ℝ) * Fintype.card B / Fintype.card A := by
    rw [Link.marginal,Fintype.expect_eq_sum_div_card]
    congr 1
    have r (i : A) : Link.row (fun j (_ : B) => x j) i (x a) =
        if x i = x a then (Fintype.card B : ℝ) else 0 := by
      by_cases e : x i = x a <;> simp [Link.row,e]
    simp only [r, ← sum_filter, sum_const,nsmul_eq_mul,cell]
  have r (i : A) : Link.row (fun j (_ : B) => x j) i (x i) = (Fintype.card B : ℝ) := by
    simp [Link.row]
  simp only [h,r,Fintype.expect_const,div_self (by positivity : (Fintype.card B : ℝ) ≠ 0),
    Real.log_one,zero_div,sub_zero]
  apply expect_congr rfl
  intro a _
  have : (0 : ℝ) < (cell x a).card := Nat.cast_pos.mpr (cell_pos _ _)
  congr 2
  field_simp

end ZCorner.FiniteLaw
