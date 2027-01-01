import FieldReadings
import RewardExtremes

/-! From Proposition 5 to the finite block converse with explicit constants. -/
noncomputable section
namespace ZCorner.Game
open FiniteLaw Fintype Filter Topology
open scoped Classical BigOperators

variable {G : Game} {n : ℕ} (C : G.channel.Scheme n)

def xv (i : C.I) (t : Fin n) :=
  let x := (show G.Input₁ from C.a i t).1
  (x.1,x.2.1)

def exposed (p : C.J × C.I) (t : Fin n) :=
  ((received C p t).1,(received C p t).2.2.1)

def frontLoss := bits (card (Fin n → Tags G.d × G.Vec)) - entropy (exposed C)
def jLoss := G.ell n - entropy (xv C) + 𝔼 j, entropy (z C j)
def delta := frontLoss C + jLoss C + badTimes C
def leak := 𝔼 j, (G.supplementary n - given (w C) (z C j))
def factorCost (G : Game) := 6 + 2 * bits (card G.K) + 16 * bits G.modulus

theorem front_le : frontLoss C ≤ losses C := by
  have := C.ni
  have := C.nj
  let r := fun p t => ((received C p t).2.1,(received C p t).2.2.2)
  have h : Determines (pair r (exposed C)) (received C) := by
    intro p q he
    have hr : r p = r q := congrArg Prod.fst he
    have ht : exposed C p = exposed C q := congrArg Prod.snd he
    funext t
    have h₁ := congrArg Prod.fst (congrFun ht t)
    have h₂ := congrArg Prod.fst (congrFun hr t)
    have h₃ := congrArg Prod.snd (congrFun ht t)
    have h₄ := congrArg Prod.snd (congrFun hr t)
    exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ h₄))
  have hc : card (Fin n → G.Output₂) = card (Fin n → Tags G.d × G.Vec) *
      card (Fin n → Fin 16 × G.Vec × ZMod 3 × G.Cyclic) := by
    simp only [Output₂,card_fun,card_prod,card_fin]
    rw [← mul_pow]
    ring
  refine le_trans ?_ (output_le_losses C)
  unfold frontLoss outputLoss
  rw [hc,bits_mul (by positivity) (by positivity)]
  linarith only [increment h]

theorem field_le : (𝔼 j, fieldLoss (G := G) C.a (C.b j)) ≤ losses C := by
  have := C.ni
  have := C.nj
  have ho : 0 ≤ outputLoss C := sub_nonneg.mpr (FiniteLaw.maximum (received C))
  refine le_add_of_nonneg_of_le ho (Finset.expect_le_expect ?_)
  intro j _
  have hm : 0 ≤ maskLoss (G := G) C.a (C.b j) :=
    le_trans (Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _) (mask_bound _ _)
  exact (le_add_of_nonneg_right (shared_nonneg _ _)).trans (le_add_of_nonneg_right hm)

theorem leak_fields :
    G.ell n - entropy (visible (G := G) C.a) + G.supplementary n +
      (𝔼 j, entropy (z C j)) ≤ leak C + losses C := by
  have := C.nj
  refine le_trans ?_ (add_le_add le_rfl (field_le C))
  unfold leak fieldLoss given
  simp only [Finset.expect_sub_distrib,Finset.expect_add_distrib,Fintype.expect_const]
  unfold w z
  exact le_of_eq (by ring)

theorem j_le : jLoss C ≤ leak C + losses C := by
  have := C.ni
  have h : Determines (pair (w C) (xv C)) (visible (G := G) C.a) := by
    intro i l he
    have hw : w C i = w C l := congrArg Prod.fst he
    have hx : xv C i = xv C l := congrArg Prod.snd he
    funext t
    have h₁ := congrArg Prod.fst (congrFun hx t)
    have h₂ := congrArg Prod.snd (congrFun hx t)
    exact Prod.ext h₁ (Prod.ext h₂ (congrFun hw t))
  have hi := increment h
  have hc : bits (card (Fin n → G.Aux)) = G.supplementary n := by
    simp only [Aux,Cyclic,card_fun,card_prod,card_fin,card_bool,ZMod.card]
    have := G.m_pos
    have hmod : 0 < G.modulus := Nat.pos_of_ne_zero (NeZero.ne _)
    rw [bits_pow,bits_mul (by decide) (by positivity),bits_two,bits_pow]
    simp [supplementary]
  change entropy (visible (G := G) C.a) ≤ entropy (xv C) + bits (card (Fin n → G.Aux)) at hi
  rw [hc] at hi
  unfold jLoss
  linarith only [hi,leak_fields C]

theorem raw_visible : Determines (pair (w C) (raw C)) (visible (G := G) C.a) := by
  intro i l he
  have hw : w C i = w C l := congrArg Prod.fst he
  have hx : raw C i = raw C l := congrArg Prod.snd he
  funext t
  refine Prod.ext (funext fun g => ?_) (Prod.ext (funext fun g => ?_) (congrFun hw t))
  · have eq := congrArg Prod.fst (congrFun hx (true,t,g))
    exact eq
  · have eq := congrArg Prod.snd (congrFun hx (true,t,g))
    exact eq

theorem raw_loss (hL : 0 < G.L) (hs : Function.Injective G.sigma) :
    G.supplementary n - given (w C) (raw C) ≤ 2 * leak C +
      (2 + 4 * bits (card G.K)) * losses C := by
  have := C.ni
  have hu := FiniteLaw.maximum (visible (G := G) C.a)
  have eq : bits (card (Fin n → G.Visible)) = 2 * G.ell n + G.supplementary n := by
    rw [card_fun,card_fin,bits_pow,G.visible_bits]
    unfold C₁ ell supplementary
    ring
  rw [eq] at hu
  have ht := mul_le_mul_of_nonneg_left ((tag_loss C).trans (output_le_losses C))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Channel.bits_nonneg (Fintype.card_pos (α := G.K))))
  unfold given
  linarith only [hu,entropy_mono (raw_visible C),leak_fields C,two_fields C hL hs,ht]

theorem delta_le (hL : 0 < G.L) (hs : Function.Injective G.sigma) :
    delta C ≤ G.factorCost * losses C := by
  have e : leak C ≤ losses C + 1/4 * (G.supplementary n - given (w C) (raw C)) +
      8 * losses C * bits G.modulus := leakage C (raw C) (raw_z C)
  unfold delta factorCost
  linarith only [e,raw_loss C hL hs,j_le C,front_le C,losses_bound C]

end ZCorner.Game
#print axioms ZCorner.Game.delta_le
