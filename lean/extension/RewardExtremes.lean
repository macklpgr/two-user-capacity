import MaskedConverse

/-! Consequences that do not require the five-mixture inverse theorem. -/
noncomputable section
namespace ZCorner.Game
open Fintype Filter Topology Assignment
open scoped Classical BigOperators
variable {G : Game}

theorem bonus_range (G : Game) : 0 ≤ G.bonus ∧ G.bonus ≤ 1 := by
  have hi := G.m_pos
  have ht := bits_mono (Nat.succ_pos G.M) (show G.M+1 ≤ G.M*2 by omega)
  rw [bits_mul hi (by decide),bits_two] at ht
  exact ⟨sub_nonneg.mpr (bits_mono hi (Nat.le_succ _)),by unfold bonus; linarith⟩

theorem universal_block (G : Game) : G.channel.BlockBound (G.Q + G.bonus) := by
  intro n _ C
  have := C.nj
  have hr : rewards C ≤ n := by
    apply Finset.expect_le Finset.univ_nonempty
    intro j _
    unfold rewardCount
    exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (card_fin _))
  have hb : 0 ≤ badTimes C :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _
  refine (masked_fano C).trans ?_
  linarith only [hb,losses_bound C,mul_le_mul_of_nonneg_left hr G.bonus_range.1]

/-- No locally passing table can claim a reward. The other times each
cost at least one bit, enough to pay for their full reward. -/
theorem unrewarded_block
    (h : ∀ τ : G.Table, G.good (G.base τ).1 τ → G.reward (G.base τ).1 = false) :
    G.channel.BlockBound G.Q := by
  intro n _ C
  have := C.ni
  have hr : rewards C ≤ badTimes C := by
    apply Finset.expect_le_expect
    intro j _
    apply Finset.le_expect Finset.univ_nonempty
    intro i _
    unfold rewardCount badCount
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro hg
    have ht := h _ ⟨rfl,hg.2⟩
    exact Bool.false_ne_true (ht.symm.trans (Finset.mem_filter.mp hk).2)
  have hn : 0 ≤ rewards C := Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _
  have pay := (mul_le_of_le_one_left hn G.bonus_range.2).trans (hr.trans (losses_bound C))
  exact (masked_fano C).trans (by linarith only [pay])

theorem exact_of_unit (A : Assignment G 1) (h : ∀ i, A.Pass i)
    (bound : G.channel.BlockBound (G.Q + G.bonus * A.rewards)) :
    let B := G.Q + G.bonus * A.rewards
    G.channel.Achievable G.C₁ (B-G.C₁) ∧ G.channel.capacity₀ = B ∧
      G.channel.capacityMax = B ∧ G.channel.capacityAvg = B := by
  have hh : A.failures = 0 := by simp [Assignment.failures,h]
  have r := A.code.pair.achievable (by decide)
  have e₁ : A.code.pair.rate₁ = G.C₁ := verbatim_rate G (show 0 < 1 by decide)
  have e₂ : A.code.pair.rate₂ = G.Q + G.bonus * A.rewards - G.C₁ := by
    change A.code.rate₂ = _
    rw [assignment_rate A (by decide),hh]
    push_cast
    ring
  rw [e₁,e₂] at r
  exact ⟨r,Channel.exact_sums r bound⟩

theorem rewarded_unit (A : Assignment G 1) (h : ∀ i, A.Pass i)
    (hr : G.reward (A.label 0) = true) :
    G.channel.Achievable G.C₁ (G.Q + G.bonus - G.C₁) ∧
    G.channel.capacity₀ = G.Q + G.bonus ∧ G.channel.capacityMax = G.Q + G.bonus ∧
    G.channel.capacityAvg = G.Q + G.bonus := by
  have hr' : A.rewards = 1 := by
    have h' : ∀ i, G.reward (A.label i) = true := fun i => by
      rw [Subsingleton.elim i 0]; exact hr
    simp [Assignment.rewards,h']
  have hit := exact_of_unit A h
  simp only [hr',Nat.cast_one,mul_one] at hit
  exact hit G.universal_block

theorem unrewarded_unit (A : Assignment G 1) (h : ∀ i, A.Pass i)
    (hr : ∀ τ : G.Table, G.good (G.base τ).1 τ → G.reward (G.base τ).1 = false) :
    G.channel.Achievable G.C₁ (G.Q - G.C₁) ∧ G.channel.capacity₀ = G.Q ∧
      G.channel.capacityMax = G.Q ∧ G.channel.capacityAvg = G.Q := by
  obtain ⟨y⟩ := A.code.live
  have h' (i : Fin 1) : G.reward (A.label i) = false := by
    have good := A.pass_good y i (h i)
    have hr' := hr (A.table y i) ⟨rfl,good.2⟩
    exact (congrArg G.reward good.1).trans hr'
  have hz : A.rewards = 0 := by simp [Assignment.rewards,h']
  have hit := exact_of_unit A h
  simp only [hz,Nat.cast_zero,mul_zero,add_zero] at hit
  exact hit (unrewarded_block hr)

end ZCorner.Game
#print axioms ZCorner.Game.universal_block
#print axioms ZCorner.Game.unrewarded_block
#print axioms ZCorner.Game.rewarded_unit
#print axioms ZCorner.Game.unrewarded_unit
