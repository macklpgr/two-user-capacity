import ArrayTransfer
import AverageApproximation

/-! The remaining input from Sections 3 and 4 is a statement only about
input arrays, their mixtures, the visible tags and local tests. -/
noncomputable section
namespace ZCorner.Game
open Filter Topology

def ArrayEstimate (G : Game) (r c : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ C : G.channel.Scheme n, rewards C ≤ n * r + c * delta C

variable {G : Game} {r c : ℝ}
theorem block_of_arrays (hL : 0 < G.L) (hs : Function.Injective G.sigma)
    (hc : 0 ≤ c) (small : G.bonus * c * G.factorCost ≤ 1)
    (ha : G.ArrayEstimate r c) : G.channel.BlockBound (G.Q + G.bonus * r) := by
  intro n hn C
  have hb := G.bonus_range.1
  have h := mul_le_mul_of_nonneg_left (ha n hn C) hb
  have d := mul_le_mul_of_nonneg_left (delta_le C hL hs) (mul_nonneg hb hc)
  have nn : 0 ≤ badTimes C :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _
  have pay := mul_le_of_le_one_left (nn.trans (losses_bound C)) small
  linarith only [masked_fano C,h,d,pay]

theorem sums_of_arrays (hL : 0 < G.L) (hs : Function.Injective G.sigma)
    (hc : 0 ≤ c) (small : G.bonus * c * G.factorCost ≤ 1)
    (ha : G.ArrayEstimate r c) {length : ℕ → ℕ}
    (A : (j : ℕ) → Assignment G (length j)) (pos : ∀ j, 0 < length j)
    (rewards : Tendsto (fun j => (A j).rewards / (length j : ℝ)) atTop (𝓝 r))
    (failures : Tendsto (fun j => (A j).failures / (length j : ℝ)) atTop (𝓝 0)) :
    G.channel.capacity₀ = G.Q + G.bonus * r ∧
    G.channel.capacityMax = G.Q + G.bonus * r ∧
    G.channel.capacityAvg = G.Q + G.bonus * r :=
  sums_of_block_bound A pos rewards failures (block_of_arrays hL hs hc small ha)

end ZCorner.Game
#print axioms ZCorner.Game.block_of_arrays
#print axioms ZCorner.Game.sums_of_arrays
