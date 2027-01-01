import SelectorCost

/-! Two readings suffice for the entropy bound in Section 5.2.
Condition on earlier input slots and use the cheapest reading at each slot. -/
noncomputable section
namespace ZCorner.FiniteLaw
open Finset
open scoped Classical BigOperators
variable {J Ω S K V : Type} [Fintype J] [Nonempty J]

theorem tag_atom (s : J → Fin 8) (a : Fin 8) :
    atom (fun j => s j = a) ≤ 1/4 + (bits 8 - entropy s) / 2 := by
  let w := fun b : Fin 8 => ((if b = a then (3:ℝ) else 0) + 1) / 11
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
      bits 11 - 2 * (if s j = a then (1:ℝ) else 0) := by
    have b : bits 4 = 2 := by
      rw [show 4 = 2^2 by decide,bits_pow,bits_two]; norm_num
    by_cases h : s j = a
    · simp only [w,ite_eq_left h,show (3:ℝ)+1 = 4 by norm_num,Real.log_div
        (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (11:ℝ) ≠ 0),neg_sub,sub_div]
      norm_num [bits] at b ⊢
      linarith
    · simp [w,h,bits]
  simp only [eq,expect_sub_distrib,Fintype.expect_const,← Finset.mul_expect] at he
  have ub := bits_mono (show 0 < 11^2 by decide) (show 11^2 ≤ 2^7 by decide)
  rw [bits_pow,bits_pow,bits_two] at ub
  have b : bits 8 = 3 := by
    rw [show 8 = 2^3 by decide,bits_pow,bits_two]; norm_num
  have atEq : atom (fun j => s j = a) = 𝔼 j, if s j = a then (1:ℝ) else 0 := by
    apply expect_congr rfl
    intro j _
    by_cases h : s j = a <;> simp [h]
  rw [atEq,b]
  norm_num at ub
  linarith only [he,ub]

variable [Fintype Ω] [Nonempty Ω] [Fintype K] [Nonempty K]

theorem two_at (x : Ω → K × K) (z : J → Ω → K) (t : J → Fin 8) (v : Ω → V)
    (h : ∀ i j, t i ≠ t j → Determines (pair (z i) (z j)) x) :
    given x v ≤ 2 * (𝔼 j, given (z j) v) +
      4 * bits (Fintype.card K) * (bits 8 - entropy t) := by
  let e := fun j => given (z j) v
  let b := given x v
  let d := bits 8 - entropy t
  have hd : 0 ≤ d := sub_nonneg.mpr (by simpa only [Fintype.card_fin] using maximum t)
  have hb : b ≤ 2 * bits (Fintype.card K) := by
    have hh := (given_le x v).trans (maximum x)
    rw [Fintype.card_prod,bits_mul Fintype.card_pos Fintype.card_pos] at hh
    unfold b
    linarith
  have he (i j : J) (hne : t i ≠ t j) : b ≤ e i + e j := by
    have hm : Determines (pair (z i) (pair (z j) v)) (pair x v) := by
      intro l r hh
      have h₁ : z i l = z i r := congrArg Prod.fst hh
      have h₂ : z j l = z j r := congrArg (fun p => p.2.1) hh
      have h₃ : v l = v r := congrArg (fun p => p.2.2) hh
      exact Prod.ext (h i j hne l r (Prod.ext h₁ h₂)) h₃
    have h' := conditioned (z i) (y := pair (z j) v) (z := v)
      (fun _ _ he => congrArg Prod.snd he)
    unfold b e given
    unfold given at h'
    linarith only [h',entropy_mono hm]
  change b ≤ 2 * (𝔼 j, e j) + 4 * bits (Fintype.card K) * d
  obtain ⟨i,_,hi⟩ := exists_min_image univ e univ_nonempty
  have hm : e i ≤ 𝔼 j, e j := le_expect univ_nonempty hi
  have hn : 0 ≤ e i := given_nonneg _ _
  have hp := mul_nonneg (Channel.bits_nonneg (Fintype.card_pos (α := K))) hd
  by_cases big : b ≤ 2 * e i
  · linarith
  have hq (j : J) : b - e i - (if t j = t i then (1:ℝ) else 0) * (b - 2 * e i) ≤ e j := by
    split
    next => linarith only [hi j (mem_univ _)]
    next h' => linarith only [he j i h']
  have hu := expect_le_expect (s := univ) fun j _ => hq j
  rw [expect_sub_distrib,Fintype.expect_const,← Finset.expect_mul] at hu
  have ha : (𝔼 j, if t j = t i then (1:ℝ) else 0) ≤ 1/4 + d/2 := by
    refine le_trans ?_ (tag_atom t (t i))
    apply expect_le_expect
    intro j _
    by_cases hh : t j = t i <;> simp [hh]
  have hh := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ b - 2 * e i)
  linarith only [hh,hu,big,hp,mul_le_mul_of_nonneg_right hb hd,mul_nonneg hn hd]

variable [Fintype S]

theorem two_readings (x : Ω → S → K × K) (z : J → Ω → S → K) (t : J → S → Fin 8)
    (proj : ∀ j s, Determines (fun i => x i s) (fun i => z j i s))
    (sep : ∀ s j l, t j s ≠ t l s →
      Determines (pair (fun i => z j i s) (fun i => z l i s)) (fun i => x i s)) :
    entropy x ≤ 2 * (𝔼 j, entropy (z j)) +
      4 * bits (Fintype.card K) * (Fintype.card S * bits 8 - entropy t) := by
  let q := fun _ : Ω => ()
  have hi (r : Finset S) : given (part x r) q ≤ 2 * (𝔼 j, given (part (z j) r) q) +
      4 * bits (Fintype.card K) * ∑ s ∈ r, (bits 8 - entropy (fun j => t j s)) := by
    induction r using Finset.induction_on with
    | empty => simp [empty_given]
    | @insert s r hs ih =>
      let v := pair (part x r) q
      have hd (j) : Determines v (pair (part (z j) r) q) := by
        intro i l e
        have ex : part x r i = part x r l := congrArg Prod.fst e
        exact Prod.ext ((part_eq _ _ _ _).mpr fun a ha =>
          proj j a i l ((part_eq _ _ _ _).mp ex a ha)) rfl
      have h := two_at (fun i => x i s) (fun j i => z j i s) (fun j => t j s) v (sep s)
      have hu := expect_le_expect (s := univ) fun j _ =>
        conditioned (fun i => z j i s) (hd j)
      simp only [step, expect_add_distrib, sum_insert hs]
      unfold v at h hu
      linarith only [h,hu,ih]
  specialize hi univ
  simp only [full_given] at hi
  simp only [q,trivial,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hi
  exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (coord_total t)) (mul_nonneg (by norm_num)
      (Channel.bits_nonneg Fintype.card_pos))))

end ZCorner.FiniteLaw
#print axioms ZCorner.FiniteLaw.two_readings
