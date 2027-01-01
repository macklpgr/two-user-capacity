import Region

/-!
A finite exhaustive search. Neither the decision procedure nor the size
comparison requires a real-valued operation. An index i represents exactly
i messages, and the zero case is excluded.
-/

namespace ZCorner.Channel
open Fintype

abbrev Tables (T : Channel) (n i j : ℕ) : Prop :=
  ∃ (a : Fin i → Fin n → T.A) (b : Fin j → Fin n → T.B)
    (d : (Fin n → T.X) → Fin i) (e : (Fin n → T.Y) → Fin j),
    (∀ x, d (fun t => T.f (a x t)) = x) ∧
    (∀ x y, e (fun t => T.g (a x t) (b y t)) = y)

abbrev Found (T : Channel) (n p q : ℕ) : Prop :=
  ∃ (i : Fin (card T.X ^ n + 1)) (j : Fin (card T.Y ^ n + 1)),
    0 < i.val ∧ 0 < j.val ∧ 2^(p*n) < (i.val * j.val)^q ∧ T.Tables n i.val j.val

instance (T : Channel) (n i j : ℕ) : Decidable (T.Tables n i j) := by
  unfold Tables
  infer_instance

instance (T : Channel) (n p q : ℕ) : Decidable (T.Found n p q) := by
  unfold Found
  infer_instance

def search (T : Channel) (n p q : ℕ) : Bool := decide (T.Found n p q)

variable {T : Channel} {n : ℕ}

theorem Pair.tables (C : T.Pair n) : T.Tables n (card C.I) (card C.J) := by
  let u := Fintype.equivFin C.I
  let v := Fintype.equivFin C.J
  refine ⟨fun i => C.a (u.symm i), fun j => C.b (v.symm j),
    fun z => u (C.d z), fun z => v (C.e z), ?_, ?_⟩
  · intro i
    exact (congrArg u (C.first _)).trans (u.apply_symm_apply _)
  · intro i j
    exact (congrArg v (C.second _ _)).trans (v.apply_symm_apply _)

theorem search_spec (T : Channel) (n p q : ℕ) :
    T.search n p q = true ↔ ∃ C : T.Pair n, 2^(p*n) < (card C.I * card C.J)^q := by
  unfold search
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,hi,hj,h,a,b,d,e,h₁,h₂⟩
    let C : T.Pair n := {
      I := Fin i.val
      J := Fin j.val
      ni := ⟨⟨0,hi⟩⟩
      nj := ⟨⟨0,hj⟩⟩
      a := a
      b := b
      d := d
      e := e
      first := h₁
      second := h₂ }
    exact ⟨C, by simpa only [C, Fintype.card_fin] using h⟩
  · rintro ⟨C,h⟩
    exact ⟨⟨_, Nat.lt_succ_of_le C.first_bound⟩, ⟨_, Nat.lt_succ_of_le C.second_bound⟩,
      Fintype.card_pos_iff.mpr C.ni, Fintype.card_pos_iff.mpr C.nj, h, C.tables⟩

end ZCorner.Channel
