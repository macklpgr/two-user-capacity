import FibreEntropy

/-! Sampling a subword with an independent, possibly correlated selector.
Each coordinate is charged using its entropy given all earlier coordinates. -/
noncomputable section
namespace ZCorner.FiniteLaw
open Finset
open scoped Classical BigOperators

variable {Ω J S X K V : Type} [Fintype Ω] [Nonempty Ω]

omit [Nonempty Ω] in
theorem given_nonneg (x : Ω → X) (v : Ω → V) : 0 ≤ given x v :=
  sub_nonneg.mpr (entropy_mono fun _ _ h => congrArg Prod.snd h)

theorem trivial (x : Ω → X) : given x (fun _ => ()) = entropy x := by
  have h : entropy (pair x (fun _ => ())) = entropy x :=
    entropy_eq fun i j => by simp [pair]
  rw [given,h]
  simp [entropy,cell]

theorem given_le (x : Ω → X) (v : Ω → V) : given x v ≤ entropy x :=
  (conditioned x (y := v) (z := fun _ => ()) (fun _ _ _ => rfl)).trans_eq (trivial x)

omit [Nonempty Ω] in
theorem given_congr {x : Ω → X} {y : Ω → K} (v : Ω → V)
    (h : ∀ i j, x i = x j ↔ y i = y j) : given x v = given y v := by
  unfold given
  rw [entropy_eq (x := pair x v) (y := pair y v) (fun i j => by simp only [pair,Prod.mk.injEq,h])]

def part (x : Ω → S → K) (s : Finset S) := fun i (j : ↥s) => x i j.val

omit [Fintype Ω] [Nonempty Ω] in
theorem part_eq (x : Ω → S → K) (s : Finset S) (i j : Ω) :
    part x s i = part x s j ↔ ∀ t ∈ s, x i t = x j t := by
  constructor
  · exact fun h t ht => congrFun h ⟨t,ht⟩
  · exact fun h => funext fun t => h t t.property

omit [Nonempty Ω] in
theorem empty_given (x : Ω → S → K) (v : Ω → V) : given (part x ∅) v = 0 := by
  have h : entropy (pair (part x ∅) v) = entropy v :=
    entropy_eq fun i j => by simp [pair,part_eq]
  rw [given,h,sub_self]

omit [Nonempty Ω] in
theorem step [DecidableEq S] (x : Ω → S → K) (v : Ω → V) (s : Finset S) (t : S) :
    given (part x (insert t s)) v = given (part x s) v +
      given (fun i => x i t) (pair (part x s) v) := by
  have h : entropy (pair (part x (insert t s)) v) =
      entropy (pair (fun i => x i t) (pair (part x s) v)) := by
    apply entropy_eq
    intro i j
    simp only [pair,Prod.mk.injEq,part_eq,forall_mem_insert,and_assoc]
  unfold given
  rw [h]
  ring

omit [Nonempty Ω] in
theorem full_given [Fintype S] (x : Ω → S → K) (v : Ω → V) :
    given (part x univ) v = given x v :=
  given_congr v fun i j => by rw [part_eq]; simp [funext_iff]

theorem coord_total [Fintype S] (x : Ω → S → K) :
    entropy x ≤ ∑ t, entropy (fun i => x i t) := by
  have h (s : Finset S) : given (part x s) (fun _ => ()) ≤ ∑ t ∈ s, entropy (fun i => x i t) := by
    induction s using Finset.induction_on with
    | empty => rw [empty_given,sum_empty]
    | @insert t s ht ih =>
      rw [step,sum_insert ht,add_comm]
      exact add_le_add (given_le _ _) ih
  specialize h univ
  rw [full_given,trivial] at h
  exact h

variable [Fintype K] [Fintype J]
def deficit (x : Ω → S → K) (v : Ω → V) (s : Finset S) :=
  (s.card : ℝ) * bits (Fintype.card K) - given (part x s) v

def atom (p : J → Prop) := 𝔼 j, if p j then (1:ℝ) else 0

theorem sampling [DecidableEq S] (x : Ω → S → K) (v : Ω → V) (sel : J → Finset S)
    (d : S → ℝ) (hd : ∀ t, 0 ≤ d t)
    (ha : ∀ t, atom (fun j => t ∈ sel j) ≤ 1/4 + d t) (s : Finset S) :
    (𝔼 j, deficit x v (s ∩ sel j)) ≤
      1/4 * deficit x v s + (∑ t ∈ s, d t) * bits (Fintype.card K) := by
  induction s using Finset.induction_on with
  | empty =>
    have hz (j : J) : (∅ : Finset S) ∩ sel j = ∅ := by ext; simp
    simp only [hz]
    simp only [deficit,empty_given,card_empty,Nat.cast_zero,zero_mul,sub_zero,
      expect_const_zero,mul_zero,sum_empty,add_zero,le_refl]
  | @insert t s ht ih =>
    let b := bits (Fintype.card K)
    let a := fun i => x i t
    let c := fun r => pair (part x r) v
    let e := b - given a (c s)
    have ep : 0 ≤ e := sub_nonneg.mpr ((given_le a (c s)).trans (maximum a))
    have eb : e ≤ b := sub_le_self _ (given_nonneg _ _)
    have inc (r : Finset S) (hr : t ∉ r) : deficit x v (insert t r) =
        deficit x v r + (b - given a (c r)) := by
      unfold deficit
      rw [step,card_insert_of_notMem hr,Nat.cast_add,Nat.cast_one]
      unfold b a c
      ring
    have bound (j : J) : deficit x v (insert t s ∩ sel j) ≤
        deficit x v (s ∩ sel j) + (if t ∈ sel j then (1:ℝ) else 0) * e := by
      by_cases hj : t ∈ sel j
      · have eq : insert t s ∩ sel j = insert t (s ∩ sel j) := by
          ext l
          by_cases hl : l = t <;> simp [hl,hj]
        rw [eq,inc _ (fun h => ht (mem_inter.mp h).1),ite_eq_left hj,one_mul]
        have h : Determines (c s) (c (s ∩ sel j)) := by
          intro i l he
          have hh : part x s i = part x s l := congrArg Prod.fst he
          have hv : v i = v l := congrArg Prod.snd he
          exact Prod.ext ((part_eq _ _ _ _).mpr fun z hz =>
            (part_eq _ _ _ _).mp hh z (mem_inter.mp hz).1) hv
        exact add_le_add le_rfl (sub_le_sub le_rfl (conditioned a h))
      · have eq : insert t s ∩ sel j = s ∩ sel j := by
          ext l
          by_cases hl : l = t <;> simp [hl,hj]
        rw [eq,ite_eq_right hj,zero_mul,add_zero]
    refine (expect_le_expect (fun j _ => bound j)).trans ?_
    rw [expect_add_distrib, ← Finset.expect_mul, inc _ ht,sum_insert ht]
    have h₁ := mul_le_mul_of_nonneg_right (ha t) ep
    have h₂ := mul_le_mul_of_nonneg_left eb (hd t)
    have he : (𝔼 j, if t ∈ sel j then (1:ℝ) else 0) = atom (fun j => t ∈ sel j) := by
      apply expect_congr rfl
      intro j _
      by_cases hj : t ∈ sel j <;> simp [hj]
    rw [he]
    change _ ≤ 1/4 * (deficit x v s + e) + (d t + ∑ z ∈ s, d z) * b
    change _ ≤ 1/4 * deficit x v s + (∑ z ∈ s, d z) * b at ih
    linarith only [h₁,h₂,ih]

end ZCorner.FiniteLaw
