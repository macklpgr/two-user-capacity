import UnmatchedRows

/-! Apply the unmatched-row bound directly to the second output. -/
noncomputable section
namespace ZCorner.Game
open FiniteLaw Fintype
open scoped Classical BigOperators

abbrev Slot (G : Game) (n : ℕ) := Fin n × Fin G.d
abbrev Catalogue (G : Game) := Symbol G.d G.L G.Λ
abbrev Rest (G : Game) := Tags G.d × Fin 16 × G.Vec × ZMod 3 × G.Cyclic

variable {G : Game} {n : ℕ} (C : G.channel.Scheme n)
def highU (i : C.I) (s : G.Slot n) := (show G.Input₁ from C.a i s.1).2.2.1 s.2
def highY (i : C.I) (s : G.Slot n) := (show G.Input₁ from C.a i s.1).2.2.2 s.2
def catalogue (j : C.J) (s : G.Slot n) : G.Catalogue :=
  (s.2,fun w => (show G.Input₂ from C.b j s.1).1 (shift w s.2))

def zb (p : C.J × C.I) (s : G.Slot n) := (received C p s.1).2.2.1 s.2
def other (p : C.J × C.I) (t : Fin n) : G.Rest :=
  let o := received C p t
  (o.1,o.2.1,o.2.2.2)

theorem zb_eq : zb C = mixture G.sigma (fun p => highU C p.2) (fun p => highY C p.2)
    (fun p => catalogue C p.1) := rfl

theorem zb_loss : card (G.Slot n) * bits (card G.K) - entropy (zb C) ≤ outputLoss C := by
  have := C.ni
  have := C.nj
  have h : Determines (pair (other C) (zb C)) (received C) := by
    intro p q he
    have ho : other C p = other C q := congrArg Prod.fst he
    have hz : zb C p = zb C q := congrArg Prod.snd he
    funext t
    have e := congrFun ho t
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg (fun o : G.Rest => o.2.1) e
    have e₃ := congrArg (fun o : G.Rest => o.2.2) e
    refine Prod.ext e₁ (Prod.ext e₂ (Prod.ext ?_ e₃))
    funext g
    exact congrFun hz (t,g)
  have hc : card (Fin n → G.Output₂) = (card G.K)^(card (G.Slot n)) * card (Fin n → G.Rest) := by
    simp only [Output₂,Rest,Slot,Vec,card_prod,card_fun,card_fin]
    rw [mul_comm n G.d, pow_mul, ← mul_pow]
    ring
  unfold outputLoss
  rw [hc,bits_mul (by positivity) (by positivity), bits_pow]
  linarith only [increment h]

theorem output_le_losses : outputLoss C ≤ losses C := by
  have := C.ni
  have := C.nj
  refine le_add_of_nonneg_right (Finset.expect_nonneg ?_)
  intro j _
  refine add_nonneg (add_nonneg (field_nonneg _ _) (shared_nonneg _ _))
    (le_trans ?_ (mask_bound (G := G) C.a (C.b j)))
  exact Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _


/-- The uncovered coordinates may depend on the auxiliary first seed.
Only its information about U and Y is charged. -/
theorem unmatched [Nonempty G.Catalogue] {X : Type} (ξ : C.I → X)
    (off : C.I → Finset (G.Slot n)) (h : Determines ξ off) :
    missing off * (bits (card G.K) - bits (card G.Catalogue)) ≤
      (card (G.Slot n) * bits (card G.K) - entropy (zb C)) + (entropy ξ - given ξ (pair (highU C) (highY C))) +
        given (restricted off (highU C) (highY C)) ξ := by
  have := C.ni
  have := C.nj
  let a := pair (highU C) (highY C)
  let w := fun p : C.J × C.I => ξ p.2
  let rows := fun p : C.J × C.I => off p.2
  let r := restricted off (highU C) (highY C)
  have hz : Determines (fun p : C.J × C.I => (p.1,a p.2)) (zb C) := by
    intro p q he
    have e₁ := congrArg Prod.fst he
    change p.1 = q.1 at e₁
    have e₂ : highU C p.2 = highU C q.2 := congrArg (fun t => t.2.1) he
    have e₃ : highY C p.2 = highY C q.2 := congrArg (fun t => t.2.2) he
    rw [zb_eq]
    funext s
    simp only [mixture,e₁,e₂,e₃]
  have m := fresh ξ a (zb C) hz
  have g := unmatched_entropy G.sigma (fun p : C.J × C.I => highU C p.2)
    (fun p => highY C p.2) (fun p => catalogue C p.1) w rows (fun p q => h p.2 q.2)
  have hm : missing rows = missing off := by
    rw [missing, Trials.pair_mean]
    exact Fintype.expect_const (ι := C.J) (missing off)
  have hr : given (fun p : C.J × C.I => r p.2) w = given r ξ := by
    unfold given
    exact congrArg₂ (fun b c : ℝ => b-c) (snd_entropy (J := C.J) (pair r ξ))
      (snd_entropy (J := C.J) ξ)
  change missing rows * (bits (card G.K) - bits (card G.Catalogue)) ≤
    card (G.Slot n) * bits (card G.K) - given (zb C) w + given (fun p => r p.2) w at g
  rw [hm,hr] at g
  refine g.trans (add_le_add ?_ le_rfl)
  change entropy (zb C) - given (zb C) w ≤ entropy ξ - given ξ a at m
  change _ ≤ (card (G.Slot n) * bits (card G.K) - entropy (zb C)) + (entropy ξ - given ξ a)
  linarith only [m]

end ZCorner.Game
#print axioms ZCorner.Game.unmatched
