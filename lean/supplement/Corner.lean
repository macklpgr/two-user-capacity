import Blocks
import Mathlib.Tactic.FieldSimp

/-! The full-rate zero-error corner in closure, before any converse. -/

noncomputable section
namespace ZCorner
open Assignment Fintype Filter Topology
open scoped Classical

variable {G : Game} {n : ℕ}

def FullCode.rate₂ (C : FullCode G n) : ℝ := bits (card C.Payload) / n

theorem verbatim_rate (G : Game) (hn : 0 < n) :
    bits (card (Full G n)) / n = G.C₁ := by
  rw [full_bits, mul_div_cancel_left₀ _ (by positivity)]

theorem assignment_rate (A : Assignment G n) (hn : 0 < n) :
    A.code.rate₂ = G.Q - G.C₁ + G.bonus * (A.rewards / (n:ℝ)) -
      bits 3 * (A.failures / (n:ℝ)) := by
  change bits (card A.Message) / n = _
  rw [A.message_bits, sub_div, add_div, mul_div_cancel_left₀ _ (by positivity)]
  ring

theorem repeated_rate {α : Type} [Fintype α] (hn : 0 < n) {m : ℕ} (hm : 0 < m) :
    bits (card (Fin (m/n) → α)) / (m:ℝ) = (1 - (m % n : ℕ) / (m:ℝ)) * (bits (card α) / n) := by
  have eq : (n : ℝ) * (m / n : ℕ) + (m % n : ℕ) = m := by
    exact_mod_cast Nat.div_add_mod m n
  rw [Fintype.card_fun, Fintype.card_fin, bits_pow]
  field_simp
  nlinarith only [congrArg (fun t => t * bits (card α)) eq]

theorem repeated_limit {α : Type} [Fintype α] (hn : 0 < n) :
    Tendsto (fun m => bits (card (Fin (m/n) → α)) / (m:ℝ)) atTop (𝓝 (bits (card α) / n)) := by
  have rem : Tendsto (fun m : ℕ => (m%n : ℕ) / (m:ℝ)) atTop (𝓝 0) := by
    have top : Tendsto (fun m : ℕ => (n:ℝ) / m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.squeeze top (fun _ => by dsimp; positivity)
      (fun m => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mod_lt m hn).le) (Nat.cast_nonneg _))
  have lim := ((tendsto_const_nhds (x := (1:ℝ))).sub rem).mul_const (bits (card α) / n)
  rw [sub_zero, one_mul] at lim
  exact lim.congr' ((eventually_gt_atTop 0).mono fun _ hm => (repeated_rate (α := α) hn hm).symm)

theorem padding_limit (C : FullCode G n) (hn : 0 < n) :
    Tendsto (fun m => (C.pad hn m).rate₂) atTop (𝓝 C.rate₂) :=
  repeated_limit (α := C.Payload) hn

variable {length : ℕ → ℕ} {r : ℝ}

theorem assignment_limit (A : (j : ℕ) → Assignment G (length j)) (pos : ∀ j, 0 < length j)
    (rewards : Tendsto (fun j => (A j).rewards / (length j : ℝ)) atTop (𝓝 r))
    (failures : Tendsto (fun j => (A j).failures / (length j : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => (A j).code.rate₂) atTop (𝓝 (G.Q + G.bonus * r - G.C₁)) := by
  have lim := ((tendsto_const_nhds (x := G.Q - G.C₁)).add
    (rewards.const_mul G.bonus)).sub (failures.const_mul (bits 3))
  rw [mul_zero, sub_zero, sub_add_eq_add_sub] at lim
  exact lim.congr' (Eventually.of_forall fun j => (assignment_rate (A j) (pos j)).symm)

/-- Approximation by finite assignments implies zero-error achievability
for every sufficiently large length, with the first output used verbatim. -/
theorem full_corner (A : (j : ℕ) → Assignment G (length j)) (pos : ∀ j, 0 < length j)
    (rewards : Tendsto (fun j => (A j).rewards / (length j : ℝ)) atTop (𝓝 r))
    (failures : Tendsto (fun j => (A j).failures / (length j : ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      0 < m ∧ bits (card (Full G m)) / m = G.C₁ ∧
      ∃ C : FullCode G m, |C.rate₂ - (G.Q + G.bonus * r - G.C₁)| < ε := by
  intro ε he
  have hh := half_pos he
  obtain ⟨j,hj⟩ :=
    (Metric.tendsto_nhds.mp (assignment_limit A pos rewards failures) (ε/2) hh).exists
  have cl := Metric.tendsto_nhds.mp (padding_limit (A j).code (pos j)) (ε/2) hh
  refine ((eventually_gt_atTop (0:ℕ)).and cl).mono ?_
  rintro m ⟨hm,hclose⟩
  refine ⟨hm, verbatim_rate G hm, (A j).code.pad (pos j) m, ?_⟩
  rw [← Real.dist_eq]
  exact lt_of_le_of_lt (dist_triangle _ (A j).code.rate₂ _)
    ((add_lt_add hclose hj).trans_eq (add_halves ε))

end ZCorner
