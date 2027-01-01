import EntropySampling

/-! A selector may depend on the rest of the second input.
No independence across positions is used. -/
noncomputable section
namespace ZCorner.FiniteLaw
open Finset
open scoped Classical BigOperators

variable {J Ω K X : Type} [Fintype J] [Nonempty J]

theorem atom_bound (s : J → Fin 16) (a : Fin 16) :
    atom (fun j => s j = a) ≤ 1/4 + (bits 16 - entropy s) / 2 := by
  let w := fun b : Fin 16 => ((if b = a then (3:ℝ) else 0) + 1) / 19
  have hw (b) : 0 < w b := by unfold w; split <;> norm_num
  have total : ∑ b, w b = 1 := by
    simp only [w, div_eq_mul_inv, ← sum_mul,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    norm_num
  let y := fun _ : J => ()
  have hn (i : J) : ∑ j ∈ cell y i, w (s j) / (cell (pair s y) j).card ≤ 1 := by
    rw [local_sum]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => (hw b).le)).trans_eq total
  have he := cross s y (fun i => w (s i)) (fun i => hw _) hn
  rw [trivial] at he
  have eq (j : J) : -Real.log (w (s j)) / Real.log 2 =
      bits 19 - 2 * (if s j = a then (1:ℝ) else 0) := by
    have b : bits 4 = 2 := by
      rw [show 4 = 2^2 by decide,bits_pow,bits_two]; norm_num
    by_cases h : s j = a
    · simp only [w,ite_eq_left h,show (3:ℝ)+1 = 4 by norm_num,Real.log_div
        (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (19:ℝ) ≠ 0),neg_sub,sub_div]
      norm_num [bits] at b ⊢
      linarith
    · simp [w,h,bits]
  simp only [eq,expect_sub_distrib,Fintype.expect_const,← Finset.mul_expect] at he
  have ub := bits_mono (show 0 < 19^2 by decide) (show 19^2 ≤ 2^9 by decide)
  rw [bits_pow,bits_pow,bits_two] at ub
  have b : bits 16 = 4 := by
    rw [show 16 = 2^4 by decide,bits_pow,bits_two]; norm_num
  have atEq : atom (fun j => s j = a) = 𝔼 j, if s j = a then (1:ℝ) else 0 := by
    apply expect_congr rfl
    intro j _
    by_cases h : s j = a <;> simp [h]
  rw [atEq,b]
  norm_num at ub
  linarith only [he,ub]

variable [Fintype Ω] [Nonempty Ω] [Fintype K] {n : ℕ}

def picked (x : Ω → Fin n × Fin 16 → K) (s : Fin n → Fin 16) :=
  fun i t => x i (t,s t)

theorem selector [Nonempty K] (x : Ω → Fin n × Fin 16 → K) (v : Ω → X) (s : J → Fin n → Fin 16) :
    (𝔼 j, (n * bits (Fintype.card K) - given (picked x (s j)) v)) ≤
      1/4 * (n * 16 * bits (Fintype.card K) - given x v) +
        8 * (n * bits 16 - entropy s) * bits (Fintype.card K) := by
  let sel := fun j => univ.image (fun t => (t,s j t))
  let d := fun p : Fin n × Fin 16 => (bits 16 - entropy (fun j => s j p.1)) / 2
  have hd (p) : 0 ≤ d p := by
    refine div_nonneg (sub_nonneg.mpr ?_) (by norm_num)
    simpa only [Fintype.card_fin] using maximum (fun j => s j p.1)
  have ha (p) : atom (fun j => p ∈ sel j) ≤ 1/4 + d p := by
    have eq : (fun j => p ∈ sel j) = (fun j => s j p.1 = p.2) := by
      funext j
      rcases p with ⟨t,b⟩
      simp [sel]
    rw [eq]
    exact atom_bound _ _
  have h := sampling x v sel d hd ha univ
  have he (j) : deficit x v (univ ∩ sel j) =
      n * bits (Fintype.card K) - given (picked x (s j)) v := by
    have hi : Function.Injective (fun t => (t,s j t)) := fun _ _ eq => (Prod.mk.inj eq).1
    have hc : (sel j).card = n := by
      unfold sel
      rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
    rw [univ_inter,deficit,hc]
    congr 1
    apply given_congr
    intro i l
    rw [part_eq,funext_iff]
    simp [sel,picked]
  have dsum : ∑ p, d p ≤ 8 * (n * bits 16 - entropy s) := by
    simp only [Fintype.sum_prod_type,d,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
      ← mul_sum,div_eq_mul_inv,← sum_mul, sum_sub_distrib]
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [coord_total s]
  simp only [he] at h
  simp only [deficit,full_given,card_univ,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right dsum (Channel.bits_nonneg
    Fintype.card_pos)))

end ZCorner.FiniteLaw
#print axioms ZCorner.FiniteLaw.selector
