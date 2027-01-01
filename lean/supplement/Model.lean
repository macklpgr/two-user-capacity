import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Algebra.Field.Basic

/-!
A finite memoryless Z-channel. The word ball is built inside the free
group, so distinct spellings of a reduced word have the same table entry.
-/

noncomputable section
namespace ZCorner
open scoped Classical

abbrev Letter (d : ℕ) := Fin d × Bool

def extend {d : ℕ} (p : FreeGroup (Fin d) × Letter d) : FreeGroup (Fin d) :=
  p.1 * (if p.2.2 then FreeGroup.of p.2.1 else (FreeGroup.of p.2.1)⁻¹)

def ball (d : ℕ) : ℕ → Set (FreeGroup (Fin d))
  | 0 => {1}
  | k + 1 => ball d k ∪ extend '' (ball d k ×ˢ Set.univ)

theorem ball_finite (d k : ℕ) : (ball d k).Finite := by
  induction k with
  | zero => exact Set.finite_singleton _
  | succ k ih => exact ih.union ((ih.prod Set.finite_univ).image extend)

theorem empty_mem (d k : ℕ) : 1 ∈ ball d k := by
  induction k with
  | zero => exact Set.mem_singleton _
  | succ k ih => exact Or.inl ih

abbrev Word (d k : ℕ) := ↥(ball d k)

instance (d k : ℕ) : Fintype (Word d k) := (ball_finite d k).fintype

def centre (d k : ℕ) : Word d k := ⟨1, empty_mem d k⟩

def widen {d k : ℕ} (w : Word d k) : Word d (k+1) := ⟨w.val, Or.inl w.property⟩

def shift {d k : ℕ} (w : Word d k) (g : Fin d) : Word d (k+1) :=
  ⟨w.val * FreeGroup.of g,
    Or.inr ⟨(w.val, (g, true)), ⟨w.property, Set.mem_univ _⟩, rfl⟩⟩

/-- Triggering a test either requires an equality or rejects outright.
A Boolean requirement can be encoded by triggering rejection on its negation. -/
structure Test (d k : ℕ) (Λ : Type) where
  trigger : (Word d k → Λ) → Prop
  goal : Option (Word d k × Word d k)

def Test.passes {d k : ℕ} {Λ S : Type} (t : Test d k Λ)
    (labels : Word d k → Λ) (obs : Word d k → S) : Prop :=
  t.trigger labels → t.goal ≠ none ∧ (∀ u v, t.goal = some (u,v) → obs u = obs v)

abbrev Tags (d : ℕ) := (Fin d → Fin 8) × (Fin d → Fin 8)
abbrev Entry (d : ℕ) (Λ : Type) := Λ × Tags d
abbrev Symbol (d k : ℕ) (Λ : Type) := Fin d × (Word d k → Entry d Λ)

/-- All settings are fixed before the choice of block length. -/
structure Game where
  d : ℕ
  L : ℕ
  M : ℕ
  minM : 2 ≤ M
  Λ : Type
  K : Type
  [alphabet : Fintype Λ]
  [field : Field K]
  [finiteField : Fintype K]
  rules : List (Test d L Λ)
  reward : Λ → Bool
  sigma : Symbol d L Λ → K

attribute [instance] Game.alphabet Game.field Game.finiteField

namespace Game
variable (G : Game)

abbrev modulus := G.M * (G.M + 1)
theorem m_pos : 0 < G.M := by have := G.minM; omega
instance : NeZero G.modulus := ⟨(Nat.mul_pos G.m_pos (Nat.succ_pos _)).ne'⟩

abbrev Cyclic := ZMod G.modulus
abbrev Vec := Fin G.d → G.K
abbrev Table := Word G.d (G.L+1) → Entry G.d G.Λ
abbrev Aux := Bool × (Fin 16 → G.Cyclic)
abbrev Visible := G.Vec × G.Vec × G.Aux
abbrev Input₁ := G.Visible × G.Λ × G.Vec × G.Vec
abbrev Input₂ := G.Table × Fin 16 × G.Vec × ZMod 3 × G.Cyclic
abbrev Output₂ := Tags G.d × Fin 16 × G.Vec × G.Vec × ZMod 3 × G.Cyclic

def base (τ : G.Table) : Entry G.d G.Λ := τ (centre G.d (G.L+1))

def good (l : G.Λ) (τ : G.Table) : Prop :=
  l = (G.base τ).1 ∧ ∀ t ∈ G.rules,
    t.passes (fun w => (τ (widen w)).1) (fun w => (τ (widen w)).2)

def a (τ : G.Table) (g : Fin G.d) := G.sigma (g, fun w => τ (widen w))
def b (τ : G.Table) (g : Fin G.d) := G.sigma (g, fun w => τ (shift w g))

def mix (D X V : G.Vec) : G.Vec := fun g => X g + D g * V g

def size (l : G.Λ) := if G.reward l then G.M + 1 else G.M

theorem size_pos (l : G.Λ) : 0 < G.size l := by
  unfold size
  split
  · exact Nat.succ_pos _
  · exact G.m_pos

theorem size_dvd (l : G.Λ) : G.size l ∣ G.modulus := by
  unfold size
  split
  · exact dvd_mul_left _ _
  · exact dvd_mul_right _ _

def out₁ (x : G.Input₁) : G.Visible := x.1

def out₂ (x : G.Input₁) (y : G.Input₂) : G.Output₂ :=
  let (visible, l, U, Y) := x
  let (X, V, h, w) := visible
  let (τ, s, P, Ph, Pw) := y
  let Ch : ZMod 3 := if G.good l τ then 2 else if h then 1 else 0
  let Cw : G.Cyclic := (G.size (G.base τ).1 : G.Cyclic) * w s
  ((G.base τ).2, s, G.mix (G.b τ) U Y, P + G.mix (G.a τ) X V, Ph + Ch, Pw + Cw)

end Game
end ZCorner
