import Cut

/-!
Error criteria for deterministic encoders and decoders. The average is
over the product of the uniform message laws. The maximal criterion
tests the error indicator at each pair of messages.
-/

noncomputable section
namespace ZCorner.Channel
open Filter Topology Fintype
open scoped Classical

variable {T : Channel} {n : ℕ} {r s : ℝ}

namespace Scheme
variable (C : T.Scheme n)

def rate₁ := bits (card C.I) / n
def rate₂ := bits (card C.J) / n

def ok (p : C.I × C.J) : Prop :=
  C.d (fun t => T.f (C.a p.1 t)) = p.1 ∧
  C.e (fun t => T.g (C.a p.1 t) (C.b p.2 t)) = p.2

def success := Finset.univ.filter C.ok
def error := 1 - (C.success.card : ℝ) / ((card C.I : ℝ) * card C.J)
def pointError (p : C.I × C.J) : ℝ := if C.ok p then 0 else 1

/-- Inject a successful pair into its first output word and second message. -/
theorem success_bound : C.success.card ≤ (card T.X ^ n) * card C.J := by
  let encode : C.I × C.J → (Fin n → T.X) × C.J :=
    fun p => (fun t => T.f (C.a p.1 t), p.2)
  have hi : Set.InjOn encode ↑C.success := by
    intro p hp q hq he
    have ep := (Finset.mem_filter.mp hp).2.1
    have eq := (Finset.mem_filter.mp hq).2.1
    exact Prod.ext (ep.symm.trans ((congrArg C.d (congrArg Prod.fst he)).trans eq))
      (congrArg (@Prod.snd (Fin n → T.X) C.J) he)
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    Finset.card_le_card_of_injOn (t := Finset.univ) encode (fun _ _ => Finset.mem_univ _) hi

theorem first_estimate (hn : 0 < n) (he : C.error < 1 / 2) :
    C.rate₁ ≤ bits (card T.X) + 1 / n := by
  have hi := Fintype.card_pos_iff.mpr C.ni
  have hj := Fintype.card_pos_iff.mpr C.nj
  have hdiv : 1/2 < (C.success.card : ℝ) / ((card C.I : ℝ) * card C.J) := by
    unfold error at he
    linarith
  have lower := (lt_div_iff₀ (by positivity : 0 < (card C.I : ℝ) * card C.J)).mp hdiv
  have upper : (C.success.card : ℝ) ≤ ((card T.X : ℝ) ^ n) * card C.J := by
    exact_mod_cast C.success_bound
  have size : card C.I < 2 * card T.X ^ n := by
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    apply (mul_lt_mul_iff_left₀ (by positivity : 0 < (card C.J : ℝ))).mp
    linarith
  have hx : 0 < card T.X ^ n := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, mul_zero] at size
    exact Nat.not_lt_zero _ size)
  have log := bits_mono hi size.le
  rw [bits_mul (by decide) hx, bits_two, bits_pow] at log
  refine (div_le_div_of_nonneg_right log (Nat.cast_nonneg n)).trans ?_
  rw [add_div, mul_div_cancel_left₀ _ (by positivity), add_comm]

end Scheme

theorem Pair.perfect (C : T.Pair n) : ∀ p, C.toScheme.ok p :=
  fun _ => ⟨C.first _, C.second _ _⟩

theorem Pair.no_error (C : T.Pair n) : C.toScheme.error = 0 := by
  have hi := Fintype.card_pos_iff.mpr C.ni
  have hj := Fintype.card_pos_iff.mpr C.nj
  unfold Scheme.error Scheme.success
  rw [Finset.filter_true_of_mem (fun p _ => C.perfect p), Finset.card_univ,
    Fintype.card_prod, Nat.cast_mul, div_self (by positivity), sub_self]

def Average (T : Channel) (r s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ C : T.Scheme n, C.error < ε ∧ r-ε < C.rate₁ ∧ s-ε < C.rate₂

def Maximal (T : Channel) (r s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ C : T.Scheme n, (∀ p, C.pointError p < ε) ∧ r-ε < C.rate₁ ∧ s-ε < C.rate₂

theorem Achievable.average (h : T.Achievable r s) : T.Average r s := by
  intro ε he
  refine (h ε he).mono ?_
  rintro m ⟨C,h₁,h₂⟩
  exact ⟨C.toScheme, C.no_error.trans_lt he, h₁, h₂⟩

theorem maximal_iff : T.Maximal r s ↔ T.Achievable r s := by
  constructor
  · intro h ε he
    refine (h (min ε 1) (lt_min he zero_lt_one)).mono ?_
    rintro m ⟨C,hgood,h₁,h₂⟩
    have ok : ∀ p, C.ok p := by
      intro p
      by_contra hp
      have hh := (hgood p).trans_le (min_le_right _ _)
      simp [Scheme.pointError, hp] at hh
    obtain ⟨j⟩ := C.nj
    let D : T.Pair m := {
      toScheme := C
      first := fun i => (ok (i,j)).1
      second := fun x y => (ok (x,y)).2 }
    exact ⟨D,(sub_le_sub_left (min_le_left ε 1) r).trans_lt h₁,
      (sub_le_sub_left (min_le_left ε 1) s).trans_lt h₂⟩
  · intro h ε he
    refine (h ε he).mono ?_
    rintro m ⟨C,h₁,h₂⟩
    exact ⟨C.toScheme, fun p => by simp [Scheme.pointError, C.perfect p, he], h₁,h₂⟩

end ZCorner.Channel
