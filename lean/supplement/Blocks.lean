import Rates

/-!
A full first-output code and its repetition at an arbitrary block length.
Remainder coordinates still carry their first messages.
-/
noncomputable section
namespace ZCorner
open Assignment Fintype
open scoped Classical

structure FullCode (G : Game) (n : ℕ) where
  Payload : Type
  [finite : Fintype Payload]
  live : Nonempty Payload
  enc₁ : Full G n → Fin n → G.Input₁
  enc₂ : Payload → Fin n → G.Input₂
  dec : (Fin n → G.Output₂) → Payload
  first : ∀ x i, G.out₁ (enc₁ x i) = x i
  second : ∀ x y, dec (fun i => G.out₂ (enc₁ x i) (enc₂ y i)) = y

attribute [instance] FullCode.finite

variable {G : Game} {n : ℕ}

def Assignment.code (A : Assignment G n) : FullCode G n where
  Payload := A.Message
  live := Fintype.card_pos_iff.mp A.message_pos
  enc₁ := A.encode₁
  enc₂ := A.encode₂
  dec := A.decode
  first _ _ := rfl
  second := A.zero_error

/-- Rearrange the coordinates into complete blocks and a remainder. -/
def layout (n m : ℕ) : Fin m ≃ (Fin n × Fin (m/n)) ⊕ Fin (m%n) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod]
    exact (Nat.div_add_mod m n).symm)

def block {α : Type} {m : ℕ} (x : Fin m → α) (j : Fin (m/n)) (i : Fin n) :=
  x ((layout n m).symm (.inl (i,j)))

namespace FullCode
variable (C : FullCode G n)

include C in
theorem onto (h : 0 < n) : Function.Surjective G.out₁ := by
  intro v
  exact ⟨C.enc₁ (fun _ => v) ⟨0,h⟩, C.first _ _⟩

def pad₁ (h : 0 < n) (m : ℕ) (x : Full G m) (k : Fin m) : G.Input₁ :=
  Sum.elim (fun p => C.enc₁ (block x p.2) p.1)
    (fun _ => C.enc₁ (fun _ => x k) ⟨0,h⟩) (layout n m k)

def pad₂ (h : 0 < n) (m : ℕ) (y : Fin (m/n) → C.Payload) (k : Fin m) : G.Input₂ :=
  Sum.elim (fun p => C.enc₂ (y p.2) p.1)
    (fun _ => C.enc₂ (Classical.choice C.live) ⟨0,h⟩) (layout n m k)

theorem pad_first (h : 0 < n) (m : ℕ) (x : Full G m) (k : Fin m) :
    G.out₁ (C.pad₁ h m x k) = x k := by
  unfold pad₁
  cases e : layout n m k with
  | inl p =>
    rcases p with ⟨i,j⟩
    change G.out₁ (C.enc₁ (block x j) i) = x k
    rw [C.first]
    simp only [block, ← e, Equiv.symm_apply_apply]
  | inr r => exact C.first (fun _ => x k) ⟨0,h⟩

theorem pad_second (h : 0 < n) (m : ℕ) (x : Full G m) (y : Fin (m/n) → C.Payload)
    (j : Fin (m/n)) :
    C.dec (block (fun k => G.out₂ (C.pad₁ h m x k) (C.pad₂ h m y k)) j) = y j := by
  refine Eq.trans (congrArg C.dec ?_) (C.second (block x j) (y j))
  funext i
  simp only [block, pad₁, pad₂, Equiv.apply_symm_apply, Sum.elim_inl]

def pad (h : 0 < n) (m : ℕ) : FullCode G m where
  Payload := Fin (m/n) → C.Payload
  live := ⟨fun _ => Classical.choice C.live⟩
  enc₁ := C.pad₁ h m
  enc₂ := C.pad₂ h m
  dec := fun z j => C.dec (block z j)
  first := C.pad_first h m
  second := fun x y => funext (C.pad_second h m x y)

theorem pad_bits (h : 0 < n) (m : ℕ) :
    bits (card (C.pad h m).Payload) = (m/n : ℕ) * bits (card C.Payload) := by
  change bits (card (Fin (m/n) → C.Payload)) = _
  rw [Fintype.card_fun, Fintype.card_fin, bits_pow]

end FullCode
end ZCorner
