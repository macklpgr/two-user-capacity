import Approximation

/-! Tiny computational smoke tests of the finite search.
These run separately from the proofs and supply no proof terms. -/
namespace ZCorner.Examples

def binary (g : Bool → Bool → Bool) : Channel where
  A := Bool
  B := Bool
  X := Bool
  Y := Bool
  f := id
  g := g

def clean := binary (fun _ b => b)
def noise := binary (fun a b => a ^^ b)

#guard clean.search 1 3 2
#guard !(clean.search 1 2 1)
#guard noise.search 1 1 2
#guard !(noise.search 1 1 1)

#guard clean.lower 1 == 1
#guard noise.lower 1 == 0

end ZCorner.Examples
