import InformationEntropy
import Transfer

/-! Section 5. Work at one fixed second word, with unrestricted
dependence among the first sender's coordinates. -/
noncomputable section
namespace ZCorner.Game
open FiniteLaw
open scoped Classical BigOperators

variable {G : Game} {n : ℕ} {A : Type}

def visible (a : A → Fin n → G.Input₁) := fun i k => (a i k).1
def auxWord (a : A → Fin n → G.Input₁) := fun i k => (a i k).1.2.2
def vWord (a : A → Fin n → G.Input₁) := fun i k => (a i k).1.2.1
def output (a : A → Fin n → G.Input₁) (y : Fin n → G.Input₂) :=
  fun i k => G.out₂ (a i k) (y k)
def noise (a : A → Fin n → G.Input₁) (y : Fin n → G.Input₂) :=
  fun i k => G.interferes (a i k) (y k)
def arrays (a : A → Fin n → G.Input₁) (y : Fin n → G.Input₂) :=
  fun i k => ((output a y i k).2.2.1, (output a y i k).2.2.2.1)

def ell (G : Game) (n : ℕ) := n * (G.d * bits (Fintype.card G.K))
def supplementary (G : Game) (n : ℕ) := n * (1 + 16 * bits G.modulus)
def rewardCount (y : Fin n → G.Input₂) : ℝ :=
  (Finset.univ.filter fun i => G.reward (G.base (y i).1).1 = true).card
def imageCost (y : Fin n → G.Input₂) := n * bits (G.M+1) - G.bonus * rewardCount y
def badCount (a : A → Fin n → G.Input₁) (y : Fin n → G.Input₂) (i : A) : ℝ :=
  (Finset.univ.filter fun k => ¬G.good (a i k).2.1 (y k).1).card

variable (a : A → Fin n → G.Input₁) (y : Fin n → G.Input₂)

theorem noise_read : Determines (output a y) (noise a y) := by
  intro i j h
  funext k
  unfold noise
  rw [← G.subtract, ← G.subtract]
  exact congrArg (fun o : G.Output₂ => o.2.2.2.2 - (y k).2.2.2) (congrFun h k)

theorem arrays_read : Determines (output a y) (arrays a y) := by
  intro i j h
  unfold arrays
  rw [h]

theorem recover_visible :
    Determines (pair (vWord a) (pair (auxWord a) (arrays a y))) (visible a) := by
  intro i j h
  have hv : vWord a i = vWord a j := congrArg Prod.fst h
  have hw : auxWord a i = auxWord a j := congrArg (fun p => p.2.1) h
  have hz : arrays a y i = arrays a y j := congrArg (fun p => p.2.2) h
  funext k
  refine Prod.ext ?_ (Prod.ext (congrFun hv k) (congrFun hw k))
  have hh := congrArg Prod.snd (congrFun hz k)
  change (y k).2.2.1 + G.mix (G.a (y k).1) (a i k).1.1 (vWord a i k) =
    (y k).2.2.1 + G.mix (G.a (y k).1) (a j k).1.1 (vWord a j k) at hh
  rw [hv] at hh
  funext g
  exact add_right_cancel (congrFun (add_left_cancel hh) g)

variable [Fintype A] [Nonempty A]

def fieldLoss := G.ell n - entropy (visible a) + entropy (pair (auxWord a) (arrays a y))
def sharedLoss := given (auxWord a) (noise a y) - given (auxWord a) (output a y)
def maskLoss := G.supplementary n - imageCost y - given (auxWord a) (noise a y)

theorem field_nonneg : 0 ≤ fieldLoss a y := by
  have h := increment (recover_visible a y)
  have he : bits (Fintype.card (Fin n → G.Vec)) = G.ell n := by
    simp only [Vec,Fintype.card_fun,Fintype.card_fin,bits_pow,ell]
  rw [he] at h
  unfold fieldLoss
  linarith

theorem shared_nonneg : 0 ≤ sharedLoss a y :=
  sub_nonneg.mpr (conditioned _ (noise_read a y))

private theorem in_choices {Ω X Y : Type} [Fintype Ω] {x : Ω → X} {z : Ω → Y} {v : X} {i : Ω}
    (h : v ∈ choices x z i) : ∃ j ∈ cell z i, x j = v := Finset.mem_image.mp h

theorem mask_bound : (𝔼 i, badCount a y i) ≤ maskLoss a y := by
  have hs := support (auxWord a) (noise a y)
  have h (i : A) : bits (choices (auxWord a) (noise a y) i).card ≤
      G.supplementary n - imageCost y - badCount a y i := by
    have hc : ∀ W ∈ choices (auxWord a) (noise a y) i, G.compatible y (noise a y i) W := by
      intro W hW
      obtain ⟨j,hj,rfl⟩ := in_choices hW
      exact fun k => ⟨a j k,rfl,congrFun (of_cell hj) k⟩
    have hb : (Finset.univ.filter fun k => (noise a y i k).1 ≠ 2) =
        (Finset.univ.filter fun k => ¬G.good (a i k).2.1 (y k).1) := by
      ext k
      simp only [Finset.mem_filter,noise,G.bad_iff]
    have z := G.fibre_bits y (noise a y i) _ (Finset.card_pos.mp (choices_pos _ _ _)) hc
    rw [hb] at z
    exact z
  have hh := hs.trans (Finset.expect_le_expect (fun i _ => h i))
  rw [Finset.expect_sub_distrib,Fintype.expect_const] at hh
  unfold maskLoss
  linarith

omit [Nonempty A] in
theorem accounting :
    entropy (visible a) - entropy (output a y) ≤
      G.ell n + G.supplementary n - imageCost y -
        (fieldLoss a y + sharedLoss a y + maskLoss a y) := by
  have dh : Determines (pair (auxWord a) (output a y)) (pair (auxWord a) (arrays a y)) :=
    by
      intro i j h
      have hw : auxWord a i = auxWord a j := congrArg Prod.fst h
      exact Prod.ext hw (arrays_read a y i j (congrArg Prod.snd h))
  unfold fieldLoss sharedLoss maskLoss given
  linarith only [entropy_mono dh]

end ZCorner.Game
