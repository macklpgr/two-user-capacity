import UniformTrials

/-! Threshold decoding for two independent uniform random codebooks.
Weights may vanish off the support of the actual link. -/
noncomputable section
namespace ZCorner
open Finset Fintype Filter Topology Trials
open scoped Classical BigOperators

structure Link (A B O : Type) [Fintype A] where
  out : A → B → O
  weight : A → O → ℝ
  nonneg : ∀ a o, 0 ≤ weight a o
  live : ∀ a b, 0 < weight a (out a b)
  norm : ∀ o, (𝔼 a, weight a o) ≤ 1

namespace Link
variable {A B O : Type} [Fintype A] (L : Link A B O) {k : ℕ}

def score (p : A × B) := Real.log (L.weight p.1 (L.out p.1 p.2))
def mean [Fintype B] := 𝔼 p, L.score p

def output (a : Fin k → A) (b : Fin k → B) := fun i => L.out (a i) (b i)
def test (a : Fin k → A) (o : Fin k → O) := ∏ i, L.weight (a i) (o i)

theorem test_nonneg (a : Fin k → A) (o : Fin k → O) : 0 ≤ L.test a o :=
  prod_nonneg fun _ _ => L.nonneg _ _

theorem test_mean (o : Fin k → O) : (𝔼 a, L.test a o) ≤ 1 := by
  unfold test
  rw [independent_product (fun i a => L.weight a (o i))]
  exact Finset.prod_le_one₀ (fun _ _ => expect_nonneg fun _ _ => L.nonneg _ _)
    (fun i _ => L.norm (o i))

theorem test_true (a : Fin k → A) (b : Fin k → B) :
    L.test a (L.output a b) = Real.exp (∑ i, L.score (a i,b i)) := by
  rw [Real.exp_sum]
  exact prod_congr rfl fun i _ => (Real.exp_log (L.live (a i) (b i))).symm

variable {I : Type} [Fintype I] [Nonempty I]

def read (t : ℝ) (book : I → Fin k → A) (o : Fin k → O) : I :=
  if h : ∃ j, Real.exp (k*t) ≤ L.test (book j) o then h.choose else Classical.ofNonempty

def miss (t : ℝ) (book : I → Fin k → A) (i : I) (b : Fin k → B) : ℝ :=
  if L.read t book (L.output (book i) b) = i then 0 else 1

def low (t : ℝ) (w : Fin k → A × B) : ℝ :=
  if (∑ j, L.score (w j)) < k*t then 1 else 0

theorem union_bound (t : ℝ) (book : I → Fin k → A) (i : I) (b : Fin k → B) :
    L.miss t book i b ≤ L.low t (fun j => (book i j, b j)) +
      ∑ j ∈ univ.erase i, L.test (book j) (L.output (book i) b) / Real.exp (k*t) := by
  have nn : ∀ j : I, 0 ≤ L.test (book j) (L.output (book i) b) / Real.exp (k*t) :=
    fun _ => div_nonneg (L.test_nonneg _ _) (Real.exp_pos _).le
  unfold miss low
  split
  · exact add_nonneg (by split <;> norm_num) (sum_nonneg fun j _ => nn j)
  next h =>
    split
    · exact le_add_of_nonneg_right (sum_nonneg fun j _ => nn j)
    next hgood =>
      have hex : ∃ j, Real.exp (k*t) ≤ L.test (book j) (L.output (book i) b) :=
        ⟨i, by rw [test_true, Real.exp_le_exp]; exact le_of_not_gt hgood⟩
      rw [read, dite_eq_left hex] at h
      rw [zero_add]
      exact ((one_le_div (Real.exp_pos _)).mpr hex.choose_spec).trans
        (single_le_sum (f := fun j => L.test (book j) (L.output (book i) b) /
          Real.exp (k*t)) (fun j _ => nn j) (mem_erase.mpr ⟨h,mem_univ _⟩))

variable [Nonempty A] [Fintype B] [Nonempty B]

omit [Nonempty I] [Fintype B] [Nonempty B] in
theorem false_mean (b : Fin k → B) {i j : I} (h : j ≠ i) :
    (𝔼 book : I → Fin k → A, L.test (book j) (L.output (book i) b)) ≤ 1 := by
  rw [entries h.symm (fun a a' => L.test a' (L.output a b))]
  exact expect_le univ_nonempty fun a _ => L.test_mean _

theorem packing (t : ℝ) (i : I) :
    (𝔼 book : I → Fin k → A, 𝔼 b : Fin k → B, L.miss t book i b) ≤
      (𝔼 w : Fin k → A × B, L.low t w) +
        ((Fintype.card I : ℝ) - 1) / Real.exp (k*t) := by
  refine (expect_le_expect (fun book _ => expect_le_expect
    (fun b _ => L.union_bound t book i b))).trans ?_
  simp only [expect_add_distrib]
  apply add_le_add
  · rw [entry i (fun a : Fin k → A => 𝔼 b : Fin k → B, L.low t (fun j => (a j,b j))),
      paired_words (L.low t)]
  · rw [expect_comm]
    apply expect_le univ_nonempty
    intro b _
    rw [expect_sum_comm]
    calc
      _ ≤ ∑ _j ∈ univ.erase i, 1 / Real.exp (k*t) := by
        apply sum_le_sum
        intro j hj
        rw [← Finset.expect_div]
        exact div_le_div_of_nonneg_right (L.false_mean b (mem_erase.mp hj).1)
          (Real.exp_pos _).le
      _ = _ := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
          Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card I), Nat.cast_one, ← mul_div_assoc,
          mul_one]

end Link
end ZCorner
