import Ensemble

/-! Information densities on the finite product of two uniform seed
spaces. Repetitions in each encoder allow arbitrary rational input laws. -/
noncomputable section
namespace ZCorner.Link
open Finset Filter Topology Trials
open scoped Classical BigOperators

variable {A B O : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A → B → O)

/-- Number of second seeds giving a particular output at fixed first seed. -/
def row (a : A) (o : O) : ℝ := ((univ.filter fun b => f a b = o).card : ℝ)
def marginal (o : O) := 𝔼 a, row f a o

omit [Fintype A] [Nonempty A] [Nonempty B] in
theorem row_nonneg (a : A) (o : O) : 0 ≤ row f a o := Nat.cast_nonneg _

omit [Fintype A] [Nonempty A] [Nonempty B] in
theorem row_live (a : A) (b : B) : 0 < row f a (f a b) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

omit [Nonempty A] [Nonempty B] in
theorem marginal_nonneg (o : O) : 0 ≤ marginal f o :=
  expect_nonneg fun _ _ => row_nonneg _ _ _

omit [Nonempty A] [Nonempty B] in
theorem marginal_live (a : A) (b : B) : 0 < marginal f (f a b) :=
  expect_pos' (fun _ _ => row_nonneg _ _ _) ⟨a,mem_univ _,row_live _ _ _⟩

def likelihood : Link A B O where
  out := f
  weight := fun a o => row f a o / marginal f o
  nonneg a o := div_nonneg (row_nonneg _ _ _) (marginal_nonneg _ _)
  live a b := div_pos (row_live _ _ _) (marginal_live _ _ _)
  norm o := by
    rw [← Finset.expect_div]
    exact div_self_le_one (marginal f o)

def information := (likelihood f).mean / Real.log 2

omit [Nonempty A] in
/-- Output entropy minus mean conditional output entropy, in bits. -/
theorem information_eq :
    information f =
      (𝔼 p : A × B, Real.log ((Fintype.card B : ℝ) / marginal f (f p.1 p.2)) / Real.log 2) -
      (𝔼 p : A × B, Real.log ((Fintype.card B : ℝ) / row f p.1 (f p.1 p.2)) / Real.log 2) := by
  unfold information mean
  rw [Finset.expect_div, ← expect_sub_distrib]
  apply expect_congr rfl
  rintro ⟨a,b⟩ _
  change Real.log (row f a (f a b) / marginal f (f a b)) / Real.log 2 = _
  have hb : (Fintype.card B : ℝ) ≠ 0 := by positivity
  have hr := (row_live f a b).ne'
  have hm := (marginal_live f a b).ne'
  simp only [Real.log_div hr hm, Real.log_div hb hm, Real.log_div hb hr]
  ring

variable [Fintype O]

omit [Nonempty A] [Nonempty B] in
theorem by_output (g : A → O → ℝ) :
    (𝔼 p : A × B, g p.1 (f p.1 p.2)) =
      (∑ o, 𝔼 a, row f a o * g a o) / Fintype.card B := by
  rw [pair_mean, ← expect_sum_comm, Finset.expect_div]
  apply expect_congr rfl
  intro a _
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  simp only [row, ← nsmul_eq_mul, ← Finset.sum_const, sum_filter]
  rw [sum_comm]
  simp

omit [Nonempty A] [Nonempty B] in
/-- No normalized decoding weight has larger mean log score than the
likelihood ratio. At each output this is the log tangent inequality. -/
theorem optimal (L : Link A B O) (h : L.out = f) :
    L.mean ≤ (likelihood f).mean := by
  unfold mean score
  rw [h]
  change (𝔼 p : A × B, Real.log (L.weight p.1 (f p.1 p.2))) ≤
    𝔼 p : A × B, Real.log ((likelihood f).weight p.1 (f p.1 p.2))
  rw [by_output f (fun a o => Real.log (L.weight a o)),
    by_output f (fun a o => Real.log ((likelihood f).weight a o))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro o _
  rw [← sub_nonpos, ← expect_sub_distrib]
  calc
    _ ≤ 𝔼 a, (marginal f o * L.weight a o - row f a o) := by
      apply expect_le_expect
      intro a _
      have hw := L.nonneg a o
      have hm := marginal_nonneg f o
      rcases (row_nonneg f a o).eq_or_lt with hz | hr
      · rw [← hz, zero_mul, zero_mul, sub_zero, sub_zero]
        exact mul_nonneg hm hw
      obtain ⟨b,hb⟩ := card_pos.mp (Nat.cast_pos.mp hr : 0 <
        (univ.filter fun b => f a b = o).card)
      obtain rfl := (mem_filter.mp hb).2
      have hl := L.live a b
      rw [h] at hl
      have hp := marginal_live f a b
      have hq := div_pos hr hp
      have hh := Real.log_le_sub_one_of_pos (div_pos hl hq)
      rw [Real.log_div hl.ne' hq.ne'] at hh
      rw [← mul_sub]
      refine (mul_le_mul_of_nonneg_left hh hr.le).trans_eq ?_
      field_simp
    _ ≤ 0 := by
      rw [expect_sub_distrib, ← Finset.mul_expect]
      exact sub_nonpos.mpr (mul_le_of_le_one_right (marginal_nonneg f o) (L.norm o))

/-- Half the mass on the guess and half uniform. -/
def guess (d : O → A) : Link A B O where
  out := f
  weight := fun a o => (1 + if d o = a then (Fintype.card A : ℝ) else 0) / 2
  nonneg := by intro a o; split <;> positivity
  live := by intro a b; split <;> positivity
  norm := by
    intro o
    rw [← Finset.expect_div, expect_add_distrib, Fintype.expect_const,
      Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq, ite_eq_left (mem_univ _),
      div_self (by positivity)]
    norm_num

theorem fano (d : O → A) (good : A × B → Prop)
    (h : ∀ p, good p → d (f p.1 p.2) = p.1) :
    (𝔼 p, if good p then (1:ℝ) else 0) * bits (Fintype.card A) - 1 ≤ information f := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine le_trans ?_ (div_le_div_of_nonneg_right (optimal f (guess f d) rfl) hl.le)
  unfold mean
  rw [Finset.expect_div, Finset.expect_mul]
  conv_lhs => rhs; rw [← Fintype.expect_const (ι := A × B) (1:ℝ)]
  rw [← expect_sub_distrib]
  apply expect_le_expect
  intro p _
  have hc : (0:ℝ) < Fintype.card A := by positivity
  change _ ≤ Real.log ((1 + if d (f p.1 p.2) = p.1 then (Fintype.card A : ℝ) else 0) / 2) /
    Real.log 2
  rw [Real.log_div (by split <;> positivity) (by norm_num), sub_div, div_self hl.ne']
  refine sub_le_sub ?_ le_rfl
  split
  next hp =>
    rw [ite_eq_left (h p hp), one_mul]
    exact div_le_div_of_nonneg_right (Real.log_le_log hc (by linarith)) hl.le
  next =>
    rw [zero_mul]
    exact div_nonneg (Real.log_nonneg (by split <;> linarith)) hl.le

end ZCorner.Link
