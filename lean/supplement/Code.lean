import Model

/-!
The joint code of Section 2.4. The two encoding functions take separate
messages. The second decoder is a total function of its own output word.
-/
noncomputable section
namespace ZCorner
open scoped Classical

def readFin {q N : ℕ} (h : 0 < q) (z : ZMod N) : Fin q :=
  ⟨z.val % q, Nat.mod_lt _ h⟩

/-- All representatives 0,...,q-1 survive arbitrary multiples of q in Z/N. -/
theorem cosets {q N : ℕ} [NeZero N] (hq : 0 < q) (hd : q ∣ N)
    (u : Fin q) (w : ZMod N) :
    readFin hq ((u.val : ZMod N) + (q : ZMod N) * w) = u := by
  let : NeZero q := ⟨hq.ne'⟩
  let f := ZMod.castHom hd (ZMod q)
  let z : ZMod N := (u.val : ZMod N) + (q : ZMod N) * w
  have eq : (z.val : ZMod q) = u.val := calc
    (z.val : ZMod q) = f (z.val : ZMod N) := (map_natCast f z.val).symm
    _ = f z := by rw [ZMod.natCast_zmod_val]
    _ = u.val := by simp [z]
  apply Fin.ext
  change z.val % q = u.val
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt u.isLt] using congrArg ZMod.val eq

structure Assignment (G : Game) (n : ℕ) where
  π : Fin G.d → Equiv.Perm (Fin n)
  label : Fin n → G.Λ

namespace Assignment
variable {G : Game} {n : ℕ} (A : Assignment G n)

def atWord {k : ℕ} (i : Fin n) (w : Word G.d k) :=
  FreeGroup.lift A.π w.val i

theorem at_centre (k : ℕ) (i : Fin n) : A.atWord i (centre G.d k) = i := by
  simp [atWord, centre]

theorem at_shift (i : Fin n) (w : Word G.d G.L) (g : Fin G.d) :
    A.atWord i (shift w g) = A.atWord (A.π g i) w := by
  simp only [atWord, shift, map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply]

def Pass (i : Fin n) : Prop :=
  ∀ t ∈ G.rules, t.passes (fun w => A.label (A.atWord i w)) (A.atWord i)

def height (i : Fin n) := if A.Pass i then 3 else 1

theorem height_pos (i : Fin n) : 0 < A.height i := by
  unfold height
  split <;> decide

abbrev Packet (i : Fin n) := Tags G.d × Fin 16 × G.Vec ×
  Fin (A.height i) × Fin (G.size (A.label i))

abbrev Message := (i : Fin n) → A.Packet i
abbrev Full (G : Game) (n : ℕ) := Fin n → G.Visible

def table (y : A.Message) (i : Fin n) : G.Table :=
  fun w => (A.label (A.atWord i w), (y (A.atWord i w)).1)

theorem at_base (y : A.Message) (i : Fin n) :
    G.base (A.table y i) = (A.label i, (y i).1) := by
  exact congrArg (fun j => (A.label j, (y j).1)) (A.at_centre (G.L+1) i)

theorem pass_good (y : A.Message) (i : Fin n) (h : A.Pass i) :
    G.good (A.label i) (A.table y i) := by
  refine ⟨by rw [at_base], ?_⟩
  intro t ht trigger
  obtain ⟨hne, e⟩ := h t ht trigger
  exact ⟨hne, fun u v huv => congrArg (fun j => (y j).1) (e u v huv)⟩

theorem readings (y : A.Message) (i : Fin n) (g : Fin G.d) :
    G.b (A.table y i) g = G.a (A.table y (A.π g i)) g := by
  unfold Game.a Game.b
  apply congrArg G.sigma
  refine Prod.ext rfl ?_
  funext w
  exact congrArg (fun j => (A.label j, (y j).1)) (A.at_shift i w g)

def encode₁ (x : Full G n) (i : Fin n) : G.Input₁ :=
  (x i, A.label i, fun g => (x (A.π g i)).1 g, fun g => (x (A.π g i)).2.1 g)

def encode₂ (y : A.Message) (i : Fin n) : G.Input₂ :=
  let (_, s, P, u, v) := y i
  (A.table y i, s, P, u.val, v.val)

def received (x : Full G n) (y : A.Message) (i : Fin n) : G.Output₂ :=
  G.out₂ (A.encode₁ x i) (A.encode₂ y i)

/-- The decoder reads the field coordinate at the inverse permutation. -/
def decode (z : Fin n → G.Output₂) (i : Fin n) : A.Packet i :=
  let (t, s, _, R, Rh, Rw) := z i
  let Za : G.Vec := fun g => (z ((A.π g).symm i)).2.2.1 g
  (t, s, R - Za, readFin (A.height_pos i) (Rh - 2),
    readFin (G.size_pos (A.label i)) Rw)

theorem first_verbatim (x : Full G n) :
    (fun i => G.out₁ (A.encode₁ x i)) = x := rfl

theorem field_cancel (x : Full G n) (y : A.Message) (i : Fin n) (g : Fin G.d) :
    (A.received x y ((A.π g).symm i)).2.2.1 g =
      G.mix (G.a (A.table y i)) (x i).1 (x i).2.1 g := by
  simp only [received, Game.out₂, encode₁, encode₂, Game.mix, readings,
    Equiv.apply_symm_apply]

theorem ternary (x : Full G n) (y : A.Message) (i : Fin n) :
    readFin (A.height_pos i) ((A.received x y i).2.2.2.2.1 - 2) =
      (y i).2.2.2.1 := by
  apply Fin.ext
  by_cases h : A.Pass i
  · have eq : A.height i = 3 := ite_eq_left h
    have hu := lt_of_lt_of_le (y i).2.2.2.1.isLt eq.le
    simp only [received, Game.out₂, encode₁, encode₂, A.pass_good y i h, ↓reduceIte,
      add_sub_cancel_right, readFin, ZMod.val_natCast, eq, Nat.mod_eq_of_lt hu]
  · have eq : A.height i = 1 := ite_eq_right h
    have h₁ := (readFin (A.height_pos i) ((A.received x y i).2.2.2.2.1 - 2)).isLt
    have h₂ := (y i).2.2.2.1.isLt
    omega

theorem cyclic (x : Full G n) (y : A.Message) (i : Fin n) :
    readFin (G.size_pos (A.label i)) (A.received x y i).2.2.2.2.2 =
      (y i).2.2.2.2 := by
  simp only [received, Game.out₂, encode₁, encode₂, at_base]
  exact cosets _ (G.size_dvd _) _ _

theorem zero_error (x : Full G n) (y : A.Message) :
    A.decode (A.received x y) = y := by
  funext i
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ (Prod.ext (A.ternary x y i) (A.cyclic x y i))))
  · exact congrArg Prod.snd (A.at_base y i)
  · funext g
    change ((y i).2.2.1 g + G.mix (G.a (A.table y i)) (x i).1 (x i).2.1 g) -
      (A.received x y ((A.π g).symm i)).2.2.1 g = (y i).2.2.1 g
    rw [field_cancel, add_sub_cancel_right]

end Assignment
end ZCorner
