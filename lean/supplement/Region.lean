import Corner

/-! Zero-error codes with arbitrary finite message types and both encoders
unrestricted. This definition also applies outside the specific construction. -/

namespace ZCorner
open Assignment Fintype Filter Topology

structure Channel where
  A : Type
  B : Type
  X : Type
  Y : Type
  [fa : Fintype A]
  [fb : Fintype B]
  [fx : Fintype X]
  [fy : Fintype Y]
  [dx : DecidableEq X]
  [dy : DecidableEq Y]
  f : A → X
  g : A → B → Y

attribute [instance] Channel.fa Channel.fb Channel.fx Channel.fy Channel.dx Channel.dy

namespace Channel

structure Scheme (T : Channel) (n : ℕ) where
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  ni : Nonempty I
  nj : Nonempty J
  a : I → Fin n → T.A
  b : J → Fin n → T.B
  d : (Fin n → T.X) → I
  e : (Fin n → T.Y) → J

attribute [instance] Scheme.fi Scheme.fj

structure Pair (T : Channel) (n : ℕ) extends T.Scheme n where
  first : ∀ i, d (fun t => T.f (a i t)) = i
  second : ∀ i j, e (fun t => T.g (a i t) (b j t)) = j

variable {T : Channel} {n : ℕ}

noncomputable def Pair.rate₁ (C : T.Pair n) : ℝ := bits (card C.I) / n
noncomputable def Pair.rate₂ (C : T.Pair n) : ℝ := bits (card C.J) / n

/-- All sufficiently large block lengths. Both receivers must be correct
on every pair of messages, and rates need only meet a lower bound. -/
def Achievable (T : Channel) (r s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ C : T.Pair n, r - ε < C.rate₁ ∧ s - ε < C.rate₂

theorem Pair.first_bound (C : T.Pair n) : card C.I ≤ card T.X ^ n := by
  have inv : Function.LeftInverse C.d (fun i t => T.f (C.a i t)) := C.first
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective _ inv.injective

theorem Pair.second_bound (C : T.Pair n) : card C.J ≤ card T.Y ^ n := by
  obtain ⟨i⟩ := C.ni
  have inv : Function.LeftInverse C.e (fun j t => T.g (C.a i t) (C.b j t)) := C.second i
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective _ inv.injective

noncomputable section

def copyBlocks {α β : Type} (enc : α → Fin n → β) (z : β)
    {m : ℕ} (x : Fin (m/n) → α) (t : Fin m) :=
  Sum.elim (fun p => enc (x p.2) p.1) (fun _ => z) (layout n m t)

theorem copied {α β : Type} (enc : α → Fin n → β) (z : β)
    {m : ℕ} (x : Fin (m/n) → α) (j : Fin (m/n)) (i : Fin n) :
    copyBlocks enc z x ((layout n m).symm (.inl (i,j))) = enc (x j) i := by
  simp only [copyBlocks, Equiv.apply_symm_apply, Sum.elim_inl]

def Pair.repeatAt (C : T.Pair n) (hn : 0 < n) (m : ℕ) : T.Pair m where
  I := Fin (m/n) → C.I
  J := Fin (m/n) → C.J
  ni := ⟨fun _ => Classical.choice C.ni⟩
  nj := ⟨fun _ => Classical.choice C.nj⟩
  a := copyBlocks C.a (C.a (Classical.choice C.ni) ⟨0,hn⟩)
  b := copyBlocks C.b (C.b (Classical.choice C.nj) ⟨0,hn⟩)
  d := fun z j => C.d (block z j)
  e := fun z j => C.e (block z j)
  first := by
    intro x
    funext j
    refine Eq.trans (congrArg C.d ?_) (C.first (x j))
    funext i
    simp only [block, copied]
  second := by
    intro x y
    funext j
    refine Eq.trans (congrArg C.e ?_) (C.second (x j) (y j))
    funext i
    simp only [block, copied]

theorem Pair.achievable (C : T.Pair n) (hn : 0 < n) : T.Achievable C.rate₁ C.rate₂ := by
  intro ε he
  have h₁ : Tendsto (fun m => (C.repeatAt hn m).rate₁) atTop (𝓝 C.rate₁) :=
    repeated_limit (α := C.I) hn
  have h₂ : Tendsto (fun m => (C.repeatAt hn m).rate₂) atTop (𝓝 C.rate₂) :=
    repeated_limit (α := C.J) hn
  exact ((h₁.eventually_const_lt (sub_lt_self _ he)).and
    (h₂.eventually_const_lt (sub_lt_self _ he))).mono
      (fun m h => ⟨C.repeatAt hn m, h⟩)

end
end Channel

noncomputable section
open scoped Classical

def Game.channel (G : Game) : Channel where
  A := G.Input₁
  B := G.Input₂
  X := G.Visible
  Y := G.Output₂
  f := G.out₁
  g := G.out₂

variable {G : Game} {n : ℕ}

def FullCode.pair (C : FullCode G n) : G.channel.Pair n where
  I := Full G n
  J := C.Payload
  ni := inferInstance
  nj := C.live
  a := C.enc₁
  b := C.enc₂
  d := id
  e := C.dec
  first x := funext (C.first x)
  second := C.second

theorem achievable_corner {length : ℕ → ℕ} {r : ℝ}
    (A : (j : ℕ) → Assignment G (length j)) (pos : ∀ j, 0 < length j)
    (rewards : Tendsto (fun j => (A j).rewards / (length j : ℝ)) atTop (𝓝 r))
    (failures : Tendsto (fun j => (A j).failures / (length j : ℝ)) atTop (𝓝 0)) :
    G.channel.Achievable G.C₁ (G.Q + G.bonus * r - G.C₁) := by
  intro ε he
  refine (full_corner A pos rewards failures ε he).mono ?_
  rintro m ⟨_, hm, C, hclose⟩
  refine ⟨C.pair, ?_, ?_⟩
  · exact (sub_lt_self _ he).trans_eq hm.symm
  · change G.Q + G.bonus * r - G.C₁ - ε < C.rate₂
    linarith only [(abs_lt.mp hclose).1]

end
end ZCorner
