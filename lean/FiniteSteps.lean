import Std

/-!
Finite steps in “Noncomputable sum capacity of a deterministic Z-interference
channel”. The loop calculation uses Boolean parity. The finite digit
estimates use integers after multiplication by a common denominator.
The game reduction, analytic limits and entropy arguments are separate.
-/

namespace FiniteSteps

/-! Lemma 11. In a repeated question the two slots have the same answer.
    Each triple is the first coefficient, second coefficient and answer bit.
    Both evaluators include the constant once, including on an empty row. -/

def twoSlots (j : Bool) : List (Bool × Bool × Bool) → Bool
  | [] => j
  | (u, v, a) :: rest => ((u && a) ^^ (v && a)) ^^ twoSlots j rest

def oneSlot (j : Bool) : List (Bool × Bool × Bool) → Bool
  | [] => j
  | (u, v, a) :: rest => ((u ^^ v) && a) ^^ oneSlot j rest

theorem repeatedQuestion (j : Bool) (row : List (Bool × Bool × Bool)) :
    twoSlots j row = oneSlot j row := by
  induction row with
  | nil => rfl
  | cons term rest ih =>
    obtain ⟨u, v, a⟩ := term
    rw [twoSlots, oneSlot, ih]
    cases u <;> cases v <;> cases a <;> rfl

/-! Section 6.1. After conjugation by the slot shift, H acts by an
    involution on the first copy of each slot. T swaps copies at slot 0.
    Numbering here starts at zero. The maps preserve the slot index. -/

section Slots

variable {α : Type} (p : Nat → α → α) (inv : ∀ i x, p i (p i x) = x)

def applyH (slot : Nat) (z : Bool × α) : Bool × α :=
  if z.1 then (true, p slot z.2) else z

def swapAtZero (slot : Nat) (z : Bool × α) : Bool × α :=
  if slot = 0 then (!z.1, z.2) else z

include inv in
theorem hInvolution (i : Nat) (z : Bool × α) :
    applyH p i (applyH p i z) = z := by
  rcases z with ⟨b, x⟩
  cases b <;> simp [applyH, inv]

theorem swapInvolution (i : Nat) (z : Bool × α) :
    swapAtZero i (swapAtZero i z) = z := by
  cases i <;> simp [swapAtZero]

include inv in
theorem commutator (i : Nat) (z : Bool × α) :
    applyH p i (swapAtZero i (applyH p i (swapAtZero i z))) =
      if i = 0 then (z.1, p 0 z.2) else z := by
  rcases z with ⟨b, x⟩
  cases i <;> cases b <;> simp [applyH, swapAtZero, inv]

end Slots

/-! Section 8.3. For the tail weights below a given digit, consecutive
    admissible weights are separated by a factor of at least 8².
    The tail may omit any digits. -/

def spaced (w : Nat) : List Nat → Prop
  | [] => True
  | t :: ts => 64 * t ≤ w ∧ spaced t ts

theorem tailBound (w : Nat) (ts : List Nat) (ok : spaced w ts) :
    63 * ts.sum ≤ w := by
  induction ts generalizing w with
  | nil => simp
  | cons t ts ih =>
    rw [spaced] at ok
    have rest := ih t ok.2
    rw [List.sum_cons, Nat.mul_add]
    omega

/-- After removing earlier digits the oracle estimate can be negative.
    The comparison recovers the digit even at the outer error tolerance. -/
theorem decodeDigit (w : Nat) (positive : 0 < w) (ts : List Nat)
    (ok : spaced w ts) (present : Bool) (estimate : Int)
    (accurate : let exactValue : Int := (if present then (w : Int) else 0) + ts.sum;
                -(w : Int) ≤ 8 * (estimate - exactValue) ∧
                8 * (estimate - exactValue) ≤ (w : Int)) :
    (2 * estimate > (w : Int)) ↔ present = true := by
  have bound := tailBound w ts ok
  cases present <;> simp at accurate ⊢ <;> omega

end FiniteSteps
