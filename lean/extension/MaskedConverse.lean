import GameLoss

/-! Loss accounting for the released channel with two uniform messages. -/
noncomputable section
namespace ZCorner.Game
open FiniteLaw Fintype
open scoped Classical BigOperators

variable {G : Game} {n : ℕ}

theorem output_bits (G : Game) (n : ℕ) :
    bits (card (Fin n → G.Output₂)) + G.ell n + G.supplementary n - n * bits (G.M+1) =
      n * G.Q := by
  have hm := G.m_pos
  have hG : 0 < G.modulus := Nat.pos_of_ne_zero (NeZero.ne _)
  have hK : 0 < card G.K := card_pos
  simp only [Output₂,Tags,Vec,Cyclic,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_prod,ZMod.card]
  rw [bits_pow, bits_mul (by positivity) (by positivity),
    bits_mul (by positivity) (by positivity), bits_mul (by positivity) (by positivity),
    bits_mul (by positivity) (by positivity), bits_mul (by positivity) (by positivity),
    bits_mul (by positivity) (by positivity), bits_pow, bits_pow]
  unfold Q C₁ ell supplementary modulus
  rw [bits_mul hm (Nat.succ_pos _)]
  ring

variable (C : G.channel.Scheme n)

def received (p : C.J × C.I) := output (G := G) C.a (C.b p.1) p.2
def outputLoss := bits (card (Fin n → G.Output₂)) - entropy (received C)
def losses := outputLoss C + 𝔼 j, (fieldLoss (G := G) C.a (C.b j) +
  sharedLoss (G := G) C.a (C.b j) + maskLoss (G := G) C.a (C.b j))
def rewards := 𝔼 j, rewardCount (G := G) (C.b j)
def badTimes := 𝔼 j, 𝔼 i, badCount (G := G) C.a (C.b j) i

theorem losses_bound : badTimes C ≤ losses C := by
  have := C.ni
  have := C.nj
  have ho : 0 ≤ outputLoss C := sub_nonneg.mpr (FiniteLaw.maximum (received C))
  unfold losses
  refine le_add_of_nonneg_of_le ho (Finset.expect_le_expect ?_)
  intro j _
  exact (mask_bound (G := G) C.a (C.b j)).trans
    (le_add_of_nonneg_left (add_nonneg (field_nonneg _ _) (shared_nonneg _ _)))

theorem info_decompose :
    C.totalInfo = entropy (received C) + 𝔼 j,
      (entropy (visible (G := G) C.a) - entropy (output (G := G) C.a (C.b j))) := by
  have := C.ni
  have := C.nj
  have hx : Link.information C.readX = entropy (visible (G := G) C.a) :=
    noiseless (B := C.J) (visible (G := G) C.a)
  have hy : Link.information C.readY = entropy (received C) -
      𝔼 j, entropy (output (G := G) C.a (C.b j)) := split_info C.readY
  rw [Channel.Scheme.totalInfo,hx,hy,Finset.expect_sub_distrib,Fintype.expect_const]
  ring

theorem masked_info :
    C.totalInfo ≤ n * G.Q + G.bonus * rewards C - losses C := by
  have := C.nj
  rw [info_decompose]
  refine (add_le_add le_rfl (Finset.expect_le_expect fun j _ =>
    accounting (G := G) C.a (C.b j))).trans ?_
  unfold imageCost
  rw [Finset.expect_sub_distrib,Finset.expect_sub_distrib,Fintype.expect_const,
    Finset.expect_sub_distrib,Fintype.expect_const,← Finset.mul_expect]
  unfold rewards losses outputLoss
  linarith only [G.output_bits n]

theorem masked_fano :
    (1 - C.error) * bits (card C.I * card C.J) ≤
      n * G.Q + G.bonus * rewards C - losses C + 2 :=
  C.fano_sum.trans (add_le_add_left (masked_info C) 2)

end ZCorner.Game
#print axioms ZCorner.Game.masked_info
#print axioms ZCorner.Game.losses_bound
#print axioms ZCorner.Game.masked_fano
