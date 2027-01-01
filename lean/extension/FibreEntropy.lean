import AverageFormula

/-! Entropy of observations of one uniform finite seed. The conditional
bounds work on the actual fibres, including for non-injective encoders. -/
noncomputable section
namespace ZCorner.FiniteLaw
open Finset
open scoped Classical BigOperators

variable {Ω X Y Z : Type} [Fintype Ω]

def cell (x : Ω → X) (i : Ω) := univ.filter fun j => x j = x i
def pair (x : Ω → X) (y : Ω → Y) := fun i => (x i,y i)
def choices (x : Ω → X) (y : Ω → Y) (i : Ω) := (cell y i).image x
def entropy (x : Ω → X) := bits (Fintype.card Ω) - 𝔼 i, bits (cell x i).card
def given (x : Ω → X) (y : Ω → Y) := entropy (pair x y) - entropy y
def Determines (x : Ω → X) (y : Ω → Y) := ∀ i j, x i = x j → y i = y j

theorem mem_cell (x : Ω → X) (i : Ω) : i ∈ cell x i :=
  mem_filter.mpr ⟨mem_univ _,rfl⟩

theorem of_cell {x : Ω → X} {i j : Ω} (h : j ∈ cell x i) : x j = x i :=
  (mem_filter.mp h).2

theorem cell_pos (x : Ω → X) (i : Ω) : 0 < (cell x i).card :=
  card_pos.mpr ⟨i,mem_cell _ _⟩

theorem cell_eq {x : Ω → X} {i j : Ω} (h : x i = x j) : cell x i = cell x j := by
  simp only [cell,h]

theorem entropy_mono {x : Ω → X} {y : Ω → Y} (h : Determines x y) :
    entropy y ≤ entropy x := by
  unfold entropy
  refine sub_le_sub le_rfl (expect_le_expect fun i _ =>
    bits_mono (cell_pos x i) (card_le_card ?_))
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,h j i (mem_filter.mp hj).2⟩

theorem entropy_eq {x : Ω → X} {y : Ω → Y}
    (h : ∀ i j, x i = x j ↔ y i = y j) : entropy x = entropy y :=
  le_antisymm (entropy_mono fun i j => (h i j).mpr) (entropy_mono fun i j => (h i j).mp)

theorem given_eq (x : Ω → X) (y : Ω → Y) :
    given x y = 𝔼 i, (bits (cell y i).card - bits (cell (pair x y) i).card) := by
  rw [given, entropy, entropy, expect_sub_distrib]
  ring

theorem choices_pos (x : Ω → X) (y : Ω → Y) (i : Ω) :
    0 < (choices x y i).card := card_pos.mpr ⟨_,mem_image_of_mem x (mem_cell y i)⟩

theorem local_sum (x : Ω → X) (y : Ω → Y) (i : Ω) (w : X → ℝ) :
    ∑ j ∈ cell y i, w (x j) / (cell (pair x y) j).card =
      ∑ a ∈ choices x y i, w a := by
  rw [← sum_fiberwise_of_maps_to (s := cell y i) (t := choices x y i)
    (g := x) (fun _ hj => mem_image_of_mem x hj)]
  apply sum_congr rfl
  intro a ha
  obtain ⟨l,hl,rfl⟩ := mem_image.mp ha
  have he : (cell y i).filter (fun j => x j = x l) = cell (pair x y) l := by
    have h := (mem_filter.mp hl).2
    ext j
    simp [pair,cell,h,and_comm]
  rw [he]
  calc
    _ = ∑ _j ∈ cell (pair x y) l, w (x l) / (cell (pair x y) l).card := by
      apply sum_congr rfl
      intro j hj
      have hh := of_cell hj
      rw [cell_eq hh, show x j = x l from congrArg Prod.fst hh]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_pos.mpr (cell_pos _ _)).ne']

theorem within_cells [Nonempty Ω] (y : Ω → Y) (f : Ω → ℝ)
    (h : ∀ i, ∑ j ∈ cell y i, f j ≤ (cell y i).card) : (𝔼 i, f i) ≤ 1 := by
  rw [Fintype.expect_eq_sum_div_card]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul, show (Fintype.card Ω : ℝ) = ∑ _i : Ω, (1:ℝ) by simp]

  rw [← sum_fiberwise_of_maps_to (s := univ) (g := y) (t := univ.image y)
    (fun _ hj => mem_image_of_mem y hj) f,
    ← sum_fiberwise_of_maps_to (s := univ) (g := y) (t := univ.image y)
    (fun _ hj => mem_image_of_mem y hj) (fun _ => (1:ℝ))]
  apply sum_le_sum
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  have he : (univ.filter fun j => y j = y i) = cell y i := by ext j; simp [cell]
  rw [he,sum_const,nsmul_eq_mul,mul_one]
  exact h i

theorem cross (x : Ω → X) (y : Ω → Y) (w : Ω → ℝ)
    (live : ∀ i, 0 < w i)
    (norm : ∀ i, ∑ j ∈ cell y i, w j / (cell (pair x y) j).card ≤ 1) [Nonempty Ω] :
    given x y ≤ 𝔼 i, -Real.log (w i) / Real.log 2 := by
  let r := fun j => (cell y j).card * (w j / (cell (pair x y) j).card)
  have hr : (𝔼 j, r j) ≤ 1 := by
    apply within_cells y
    intro i
    calc
      _ = (cell y i).card * ∑ j ∈ cell y i, w j / (cell (pair x y) j).card := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        unfold r
        rw [cell_eq (mem_filter.mp hj).2]
      _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) (norm i)
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rw [given_eq, ← sub_nonpos, ← expect_sub_distrib]
  calc
    _ ≤ 𝔼 i, (r i - 1) / Real.log 2 := by
      apply expect_le_expect
      intro i _
      have a : (0:ℝ) < (cell y i).card := Nat.cast_pos.mpr (cell_pos _ _)
      have b : (0:ℝ) < (cell (pair x y) i).card := Nat.cast_pos.mpr (cell_pos _ _)
      have e := Real.log_le_sub_one_of_pos (mul_pos a (div_pos (live i) b))
      rw [Real.log_mul a.ne' (div_pos (live i) b).ne',Real.log_div (live i).ne' b.ne'] at e
      unfold bits r
      rw [← sub_div, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith only [e]) hl.le
    _ ≤ 0 := by
      rw [← Finset.expect_div, expect_sub_distrib, Fintype.expect_const]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hl.le

variable [Nonempty Ω]

theorem support (x : Ω → X) (y : Ω → Y) :
    given x y ≤ 𝔼 i, bits (choices x y i).card := by
  let w := fun i => ((choices x y i).card : ℝ)⁻¹
  have hp (i : Ω) : (0:ℝ) < (choices x y i).card := Nat.cast_pos.mpr (choices_pos _ _ _)
  have norm (i : Ω) : ∑ j ∈ cell y i, w j / (cell (pair x y) j).card ≤ 1 := by
    calc
      _ = ∑ j ∈ cell y i, w i / (cell (pair x y) j).card := by
        apply sum_congr rfl
        intro j hj
        simp only [w,choices,cell_eq (mem_filter.mp hj).2]
      _ ≤ 1 := by
        rw [local_sum x y i (fun _ => w i),sum_const,nsmul_eq_mul]
        exact (mul_inv_cancel₀ (hp i).ne').le
  simpa only [w,Real.log_inv,neg_neg,bits] using cross x y w (fun i => inv_pos.mpr (hp i)) norm


theorem conditioned (x : Ω → X) {y : Ω → Y} {z : Ω → Z} (h : Determines y z) :
    given x y ≤ given x z := by
  let c := fun (i : Ω) (a : X) => ((cell z i).filter fun j => x j = a).card
  let w := fun i => (c i (x i) : ℝ) / (cell z i).card
  have eq (i : Ω) : c i (x i) = (cell (pair x z) i).card := by
    unfold c
    congr 1
    ext j
    simp [pair,cell,and_comm]
  have hw (i : Ω) : 0 < w i := by
    unfold w
    rw [eq]
    exact div_pos (Nat.cast_pos.mpr (cell_pos _ _)) (Nat.cast_pos.mpr (cell_pos _ _))
  have norm (i : Ω) : ∑ j ∈ cell y i, w j / (cell (pair x y) j).card ≤ 1 := by
    calc
      _ = ∑ j ∈ cell y i, (c i (x j) / ((cell z i).card : ℝ)) / (cell (pair x y) j).card := by
        apply sum_congr rfl
        intro j hj
        simp only [w,c,cell_eq (h j i (of_cell hj))]
      _ = (∑ a ∈ choices x y i, (c i a : ℝ)) / (cell z i).card := by
        rw [local_sum x y i (fun a => (c i a : ℝ) / (cell z i).card)]
        simp only [div_eq_mul_inv,sum_mul]
      _ ≤ 1 := by
        apply (div_le_one (Nat.cast_pos.mpr (cell_pos _ _))).mpr
        have sub : choices x y i ⊆ choices x z i := by
          intro a ha
          obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
          exact mem_image_of_mem x (mem_filter.mpr ⟨mem_univ _,h j i (of_cell hj)⟩)
        refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)).trans_eq ?_
        have total := sum_fiberwise_of_maps_to (s := cell z i) (t := choices x z i)
          (g := x) (fun _ hj => mem_image_of_mem x hj) (fun _ => (1:ℝ))
        simpa only [c, sum_const,nsmul_eq_mul,mul_one] using total
  refine (cross x y w hw norm).trans_eq ?_
  rw [given_eq]
  apply expect_congr rfl
  intro i _
  unfold w bits
  rw [eq, Real.log_div (Nat.cast_pos.mpr (cell_pos _ _)).ne'
    (Nat.cast_pos.mpr (cell_pos _ _)).ne',neg_sub,sub_div]

theorem increment {x : Ω → X} {y : Ω → Y} {z : Ω → Z} [Fintype Z]
    (h : Determines (pair z y) x) :
    entropy x ≤ entropy y + bits (Fintype.card Z) := by
  have step : given z y ≤ bits (Fintype.card Z) :=
    (support z y).trans (expect_le univ_nonempty fun i _ =>
      bits_mono (choices_pos _ _ _) (card_le_univ _))
  unfold given at step
  linarith only [step, entropy_mono h]

theorem maximum [Fintype X] (x : Ω → X) : entropy x ≤ bits (Fintype.card X) := by
  let y := fun _ : Ω => ()
  have h : entropy y = 0 := by simp [entropy,cell,y]
  have g : Determines (pair x y) x := fun _ _ he => congrArg Prod.fst he
  simpa only [h,zero_add] using increment g

end ZCorner.FiniteLaw
