import Approximation
import Fibre

/-!
Interface to the unformalized converse. Each theorem here makes the
finite-block hypothesis explicit. The coding and finite-search theorems
do not assume that hypothesis.
-/

noncomputable section
namespace ZCorner
open Filter Topology Fintype
variable {G : Game} {length : ℕ → ℕ} {r : ℝ}

theorem support_of_block_bound (bound : G.channel.BlockBound (G.Q + G.bonus * r))
    {x y a b : ℝ} (h : G.channel.Average x y) (hab : b ≤ a) (hb : 0 < b) :
    a*x + b*y ≤ a*G.C₁ + b*(G.Q + G.bonus * r - G.C₁) ∧
    (b < a → a*x + b*y = a*G.C₁ + b*(G.Q + G.bonus * r - G.C₁) →
      x = G.C₁ ∧ y = G.Q + G.bonus * r - G.C₁) := by
  have eq : bits (card G.channel.X) = G.C₁ := G.visible_bits
  have rewrite : (a-b)*bits (card G.channel.X) + b*(G.Q + G.bonus*r) =
      a*G.C₁ + b*(G.Q + G.bonus*r - G.C₁) := by rw [eq]; ring
  refine ⟨(h.support bound hab hb).trans_eq rewrite, ?_⟩
  intro strict tight
  have hit := h.unique bound strict hb (tight.trans rewrite.symm)
  rw [eq] at hit
  exact hit

variable (A : (j : ℕ) → Assignment G (length j)) (pos : ∀ j, 0 < length j)
    (rewards : Tendsto (fun j => (A j).rewards / (length j : ℝ)) atTop (𝓝 r))
    (failures : Tendsto (fun j => (A j).failures / (length j : ℝ)) atTop (𝓝 0))

include A pos rewards failures

theorem sums_of_block_bound (bound : G.channel.BlockBound (G.Q + G.bonus * r)) :
    G.channel.capacity₀ = G.Q + G.bonus * r ∧
    G.channel.capacityMax = G.Q + G.bonus * r ∧
    G.channel.capacityAvg = G.Q + G.bonus * r :=
  Channel.exact_sums (achievable_corner A pos rewards failures) bound

theorem limit_of_block_bound (bound : G.channel.BlockBound (G.Q + G.bonus * r)) :
    Tendsto (fun k => (G.channel.lower k : ℝ)) atTop (𝓝 (G.Q + G.bonus * r)) := by
  let C := (A 0).code.pair
  obtain ⟨i⟩ := C.ni
  obtain ⟨j⟩ := C.nj
  have ha : Nonempty G.channel.A := ⟨C.a i ⟨0,pos 0⟩⟩
  have hb : Nonempty G.channel.B := ⟨C.b j ⟨0,pos 0⟩⟩
  have lim := Channel.lower_limit ha hb
  rwa [(sums_of_block_bound A pos rewards failures bound).1] at lim

end ZCorner
