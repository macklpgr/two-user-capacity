import MaskedConverse

/-! The entropy charge for unmatched rows. The set of rows may vary
with the auxiliary observation. Each unmatched slot still carries a
catalogue symbol, even when both field arrays there have low entropy. -/
noncomputable section
namespace ZCorner.FiniteLaw
open Finset
open scoped Classical BigOperators

variable {Ω S K D X B : Type} [Fintype Ω] [Fintype S] [Fintype K] [Fintype D]
    [Nonempty D] [Field K]

def mixture (σ : D → K) (u v : Ω → S → K) (d : Ω → S → D) :=
  fun i s => u i s + σ (d i s) * v i s

def restricted (off : Ω → Finset S) (u v : Ω → S → K) :=
  fun i s => if s ∈ off i then (u i s, v i s) else (0,0)

def missing (off : Ω → Finset S) := 𝔼 i, ((off i).card : ℝ)

variable (σ : D → K) (u v : Ω → S → K) (d : Ω → S → D)
    (ξ : Ω → X) (off : Ω → Finset S)

private theorem witness {Y Z : Type} {x : Ω → Y} {y : Ω → Z} {i : Ω} {a : Y}
    (ha : a ∈ choices x y i) : ∃ j, y j = y i ∧ x j = a := by
  obtain ⟨j,hj,e⟩ := mem_image.mp ha
  exact ⟨j,of_cell hj,e⟩

omit [Nonempty D] in
theorem catalogue_count (h : Determines ξ off) (i : Ω) :
    (choices (mixture σ u v d) (pair (restricted off u v) ξ) i).card ≤
      Fintype.card K ^ (Fintype.card S - (off i).card) * Fintype.card D ^ (off i).card := by
  let R := (↥((off i)ᶜ : Finset S) → K) × (↥(off i) → D)
  let decode := fun (r : R) (s : S) =>
    if hs : s ∈ off i then u i s + σ (r.2 ⟨s,hs⟩) * v i s
    else r.1 ⟨s,mem_compl.mpr hs⟩
  have subset : choices (mixture σ u v d) (pair (restricted off u v) ξ) i ⊆
      univ.image decode := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := witness ha
    have eq : off j = off i := h j i (congrArg Prod.snd hj)
    have data : restricted off u v j = restricted off u v i := congrArg Prod.fst hj
    refine mem_image.mpr ⟨(fun s => mixture σ u v d j s.val, fun s => d j s.val),
      mem_univ _,?_⟩
    funext s
    by_cases hs : s ∈ off i
    · have hh := congrFun data s
      simp only [restricted,eq,ite_eq_left hs,Prod.mk.injEq] at hh
      simp only [decode, dite_eq_left hs,mixture,hh.1,hh.2]
    · simp only [decode, dite_eq_right hs]
  refine (card_le_card subset).trans (card_image_le.trans ?_)
  simp only [card_univ,R,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,card_compl,le_refl]

variable [Nonempty Ω]

omit [Nonempty Ω] in
theorem chain {W : Type} (x : Ω → W) (y : Ω → B) (z : Ω → X) :
    given x z ≤ given y z + given x (pair y z) := by
  have h : Determines (pair x (pair y z)) (pair x z) := by
    intro i j he
    have hx : x i = x j := congrArg Prod.fst he
    have hz : z i = z j := congrArg (fun p => p.2.2) he
    exact Prod.ext hx hz
  unfold given
  linarith only [entropy_mono h]

/-- The positive coefficient in Lemma 10 comes from paying for the
entire catalogue on each omitted row. -/
theorem unmatched_entropy (h : Determines ξ off) :
    missing off * (bits (Fintype.card K) - bits (Fintype.card D)) ≤
      Fintype.card S * bits (Fintype.card K) - given (mixture σ u v d) ξ +
        given (restricted off u v) ξ := by
  let z := mixture σ u v d
  let a := restricted off u v
  let p := bits (Fintype.card K)
  let q := bits (Fintype.card D)
  have hc (i : Ω) : bits (choices z (pair a ξ) i).card ≤
      Fintype.card S * p - (off i).card * (p-q) := by
    refine (bits_mono (choices_pos _ _ _) (catalogue_count σ u v d ξ off h i)).trans ?_
    rw [bits_mul (by positivity) (by positivity), bits_pow, bits_pow,
      Nat.cast_sub (card_le_univ _)]
    unfold p q
    exact le_of_eq (by ring)
  have hm := (support z (pair a ξ)).trans (expect_le_expect fun i _ => hc i)
  rw [expect_sub_distrib,Fintype.expect_const,← Finset.expect_mul] at hm
  change given z (pair a ξ) ≤ Fintype.card S * p - missing off * (p-q) at hm
  change missing off * (p-q) ≤ Fintype.card S * p - given z ξ + given a ξ
  linarith only [hm,chain z a ξ]

end ZCorner.FiniteLaw

namespace ZCorner.FiniteLaw
open Finset
open scoped Classical BigOperators

variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem fst_entropy (x : I → X) :
    entropy (fun p : I × J => x p.1) = entropy x := by
  have h := split_info (fun i (_ : J) => x i)
  rw [noiseless] at h
  have he (i : I) : entropy (fun _ : J => x i) = 0 := by simp [entropy,cell]
  simpa only [he,expect_const_zero,sub_zero] using h.symm

theorem snd_entropy (x : I → X) :
    entropy (fun p : J × I => x p.2) = entropy x := by
  rw [← fst_entropy (J := J) x, entropy_mean, entropy_mean]
  apply Fintype.expect_equiv (Equiv.prodComm J I)
  intro p
  have hh : (cell (fun p : J × I => x p.2) p).card =
      (cell (fun p : I × J => x p.1) p.swap).card := by
    apply card_equiv (Equiv.prodComm J I)
    intro q
    simp [cell]
  simp only [hh,Fintype.card_prod,Equiv.prodComm_apply,mul_comm]

theorem keep_entropy (x : I → X) :
    entropy (fun p : J × I => (p.1,x p.2)) = bits (Fintype.card J) + entropy x := by
  have e (p : J × I) :
      (cell (fun t : J × I => (t.1,x t.2)) p).card = (cell x p.2).card := by
    have h : cell (fun t : J × I => (t.1,x t.2)) p = {p.1} ×ˢ cell x p.2 := by
      ext q
      simp only [cell,mem_filter,mem_univ,true_and,Prod.mk.injEq,mem_product,mem_singleton]
    rw [h,card_product,card_singleton,one_mul]
  simp only [entropy,e,Fintype.card_prod,bits_mul Fintype.card_pos Fintype.card_pos,
    Trials.pair_mean (fun t : J × I => bits (cell x t.2).card), Fintype.expect_const,add_sub_assoc]

/-- A fresh second seed gives no additional information about the auxiliary
variable after the first arrays are known. -/
theorem fresh (x : I → X) (a : I → Y) (z : J × I → Z)
    (hz : Determines (fun p : J × I => (p.1,a p.2)) z) :
    entropy z - given z (fun p => x p.2) ≤ entropy x - given x a := by
  let w := fun p : J × I => x p.2
  let v := fun p : J × I => (p.1,a p.2)
  have he : entropy (pair w z) = entropy (pair z w) :=
    entropy_eq fun i j => by simp only [pair,Prod.mk.injEq,and_comm]
  have hk : entropy (pair w v) = bits (Fintype.card J) + entropy (pair x a) := by
    rw [← keep_entropy (J := J) (pair x a)]
    exact entropy_eq fun i j => by simp only [w,v,pair,Prod.mk.injEq,and_left_comm]
  have h := conditioned w hz
  change given w v ≤ given w z at h
  have hv : entropy v = _ := keep_entropy (J := J) a
  have hw : entropy w = _ := snd_entropy (J := J) x
  change entropy z - given z w ≤ entropy x - given x a
  unfold given at h ⊢
  linarith only [h,he,hk,hv,hw]

end ZCorner.FiniteLaw
#print axioms ZCorner.FiniteLaw.unmatched_entropy
