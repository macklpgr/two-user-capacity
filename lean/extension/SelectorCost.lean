import SlotCharge
import SelectorBound

/-! Selection and cyclic leakage for an arbitrary scheme. -/
noncomputable section
namespace ZCorner.Game
open FiniteLaw Fintype
open scoped Classical BigOperators

variable {G : Game} {n : ℕ} {X : Type} (C : G.channel.Scheme n)

def selectors (j : C.J) (t : Fin n) := (show G.Input₂ from C.b j t).2.1
def cycles (i : C.I) (p : Fin n × Fin 16) := (auxWord (G := G) C.a i p.1).2 p.2
def flags (i : C.I) (t : Fin n) := (auxWord (G := G) C.a i t).1
def w (i : C.I) := auxWord (G := G) C.a i
def z (j : C.J) := arrays (G := G) C.a (C.b j)
def obs (j : C.J) := output (G := G) C.a (C.b j)
def selected (j : C.J) := picked (cycles C) (selectors C j)

theorem selector_deficit : n * bits 16 - entropy (selectors C) ≤ outputLoss C := by
  have := C.ni
  have := C.nj
  let r := fun p t => ((received C p t).1,(received C p t).2.2)
  have h : Determines (pair r (fun p : C.J × C.I => selectors C p.1)) (received C) := by
    intro p q he
    have hr : r p = r q := congrArg Prod.fst he
    have hs : selectors C p.1 = selectors C q.1 := congrArg Prod.snd he
    funext t
    have h₁ := congrArg Prod.fst (congrFun hr t)
    have h₂ := congrArg Prod.snd (congrFun hr t)
    exact Prod.ext h₁ (Prod.ext (congrFun hs t) h₂)
  have hi := increment h
  rw [fst_entropy] at hi
  have hc : card (Fin n → G.Output₂) = 16^n *
      card (Fin n → Tags G.d × G.Vec × G.Vec × ZMod 3 × G.Cyclic) := by
    simp only [Output₂,card_fun,card_prod,card_fin]
    rw [← mul_pow]
    ring
  unfold outputLoss
  rw [hc,bits_mul (by positivity) (by positivity),bits_pow]
  linarith only [hi]

theorem select (v : C.I → X) :
    (𝔼 j, (n * bits G.modulus - given (selected C j) v)) ≤
      1/4 * (G.supplementary n - given (w C) v) + 8 * outputLoss C * bits G.modulus := by
  have := C.ni
  have := C.nj
  have h : Determines (pair (flags C) (pair (cycles C) v)) (pair (w C) v) := by
    intro i l he
    have hf : flags C i = flags C l := congrArg Prod.fst he
    have hx : cycles C i = cycles C l := congrArg (fun t => t.2.1) he
    have hv : v i = v l := congrArg (fun t => t.2.2) he
    refine Prod.ext ?_ hv
    funext t
    exact Prod.ext (congrFun hf t) (funext fun b => congrFun hx (t,b))
  have hi := increment h
  rw [card_fun,card_bool,card_fin,bits_pow,bits_two] at hi
  have hs := selector (cycles C) v (selectors C)
  rw [show card G.Cyclic = G.modulus from ZMod.card _] at hs
  refine hs.trans (add_le_add ?_ ?_)
  · unfold supplementary given
    linarith only [hi]
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (selector_deficit C) (by norm_num))
      (Channel.bits_nonneg (Nat.pos_of_ne_zero (NeZero.ne _)))

def residue (j : C.J) (i : C.I) (t : Fin n) :=
  (G.splitSymbol (G.base (show G.Input₂ from C.b j t).1).1 (selected C j i t)).2

theorem residue_bound (j : C.J) :
    bits (card ((t : Fin n) → Fin (G.size (G.base (show G.Input₂ from C.b j t).1).1))) =
      n * bits G.modulus - imageCost (G := G) (C.b j) := by
  let l := fun t => (G.base (show G.Input₂ from C.b j t).1).1
  have he (t) : bits (G.size (l t)) =
      bits G.M + G.bonus * (if G.reward (l t) then (1:ℝ) else 0) := by
    unfold size bonus
    split <;> ring
  simp only [card_pi,card_fin]
  rw [bits_prod _ (fun t => G.size_pos (l t))]
  simp only [he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,card_fin,
    nsmul_eq_mul,← Finset.mul_sum,Finset.sum_boole]
  unfold imageCost rewardCount modulus
  rw [bits_mul G.m_pos (Nat.succ_pos _)]
  unfold l
  ring

theorem read_selected (j : C.J) :
    Determines (pair (residue C j) (obs C j)) (pair (selected C j) (z C j)) := by
  intro i l he
  have hr : residue C j i = residue C j l := congrArg Prod.fst he
  have ho : obs C j i = obs C j l := congrArg Prod.snd he
  refine Prod.ext ?_ (arrays_read (G := G) C.a (C.b j) i l ho)
  funext t
  let label := (G.base (show G.Input₂ from C.b j t).1).1
  apply (G.splitSymbol label).injective
  refine Prod.ext ?_ (congrFun hr t)
  apply (G.same_interference label _ _).mp
  have hn := noise_read (G := G) C.a (C.b j) i l ho
  have h := congrArg Prod.snd (congrFun hn t)
  exact h

theorem leakage_at (j : C.J) :
    G.supplementary n - given (w C) (z C j) ≤
      maskLoss (G := G) C.a (C.b j) + sharedLoss (G := G) C.a (C.b j) +
        (n * bits G.modulus - given (selected C j) (z C j)) := by
  have := C.ni
  have hi := chain (w C) (residue C j) (obs C j)
  have hh := conditioned (w C) (read_selected C j)
  have hb := (given_le (residue C j) (obs C j)).trans (FiniteLaw.maximum (residue C j))
  rw [residue_bound] at hb
  have hw : Determines (pair (w C) (z C j)) (pair (w C) (pair (selected C j) (z C j))) := by
    intro i l h
    have ha : w C i = w C l := congrArg Prod.fst h
    have hz : z C j i = z C j l := congrArg Prod.snd h
    refine Prod.ext ha (Prod.ext ?_ hz)
    funext t
    exact congrArg (fun b : G.Aux => b.2 (selectors C j t)) (congrFun ha t)
  have hl : given (selected C j) (z C j) + given (w C) (pair (selected C j) (z C j)) ≤
      given (w C) (z C j) := by
    unfold given
    linarith only [entropy_mono hw]
  have he : maskLoss (G := G) C.a (C.b j) + sharedLoss (G := G) C.a (C.b j) =
      G.supplementary n - imageCost (G := G) (C.b j) - given (w C) (obs C j) := by
    unfold w obs maskLoss sharedLoss
    ring
  rw [he]
  linarith only [hi,hh,hb,hl]

theorem leakage (v : C.I → X) (hv : ∀ j, Determines v (z C j)) :
    (𝔼 j, (G.supplementary n - given (w C) (z C j))) ≤
      losses C + 1/4 * (G.supplementary n - given (w C) v) +
        8 * losses C * bits G.modulus := by
  have := C.ni
  have := C.nj
  have ho : 0 ≤ outputLoss C := sub_nonneg.mpr (FiniteLaw.maximum (received C))
  have hp := output_le_losses C
  have h₁ : (𝔼 j, (maskLoss (G := G) C.a (C.b j) + sharedLoss (G := G) C.a (C.b j))) ≤
      losses C := by
    refine le_add_of_nonneg_of_le ho (Finset.expect_le_expect ?_)
    intro j _
    linarith only [field_nonneg (G := G) C.a (C.b j)]
  have h₂ := select C v
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 8))
    (Channel.bits_nonneg (Nat.pos_of_ne_zero (NeZero.ne G.modulus)))
  refine (Finset.expect_le_expect (fun j _ => leakage_at C j)).trans ?_
  rw [Finset.expect_add_distrib,add_assoc]
  refine add_le_add h₁ (le_trans ?_ (h₂.trans (add_le_add le_rfl h₃)))
  exact Finset.expect_le_expect fun j _ => sub_le_sub le_rfl (conditioned _ (hv j))

end ZCorner.Game
#print axioms ZCorner.Game.select
#print axioms ZCorner.Game.leakage
