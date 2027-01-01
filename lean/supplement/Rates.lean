import Code
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact message counts and real bit rates. -/

noncomputable section
namespace ZCorner
open scoped Classical
open Fintype

def bits (k : ℕ) : ℝ := Real.log (k : ℝ) / Real.log 2

theorem bits_mul {j k : ℕ} (hj : 0 < j) (hk : 0 < k) :
    bits (j*k) = bits j + bits k := by
  unfold bits
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]

theorem bits_pow (j k : ℕ) : bits (j^k) = k * bits j := by
  unfold bits
  rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]

theorem bits_prod {n : ℕ} (f : Fin n → ℕ) (h : ∀ i, 0 < f i) :
    bits (∏ i, f i) = ∑ i, bits (f i) := by
  unfold bits
  rw [Nat.cast_prod, Real.log_prod (fun i _ => by have := h i; positivity)]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem bits_one : bits 1 = 0 := by simp [bits]
theorem bits_two : bits 2 = 1 := by
  have hp := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  simpa only [bits, Nat.cast_ofNat] using div_self hp.ne'

namespace Game
variable (G : Game)

def C₁ := 2 * G.d * bits (card G.K) + 1 + 16 * bits G.modulus

def Q := G.C₁ + G.d * bits (card G.K) + 2 * G.d * bits 8 + bits 16 + bits 3 + bits G.M

def bonus := bits (G.M+1) - bits G.M

theorem bonus_ratio : G.bonus = Real.log (((G.M : ℝ)+1) / G.M) / Real.log 2 := by
  have := G.m_pos
  unfold bonus bits
  rw [Nat.cast_add, Nat.cast_one, ← sub_div, Real.log_div (by positivity) (by positivity)]

theorem visible_count :
    card G.Visible = (card G.K)^G.d * ((card G.K)^G.d * (2 * G.modulus^16)) := by
  simp only [Visible, Vec, Aux, Cyclic, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, ZMod.card, Fintype.card_fin]

theorem visible_bits : bits (card G.Visible) = G.C₁ := by
  have hp : 0 < card G.K := Fintype.card_pos
  have hm : 0 < G.modulus := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [visible_count, bits_mul (by positivity) (by positivity),
    bits_mul (by positivity) (by positivity), bits_mul (by positivity) (by positivity),
    bits_pow, bits_pow, bits_two]
  unfold C₁
  push_cast
  ring

end Game

namespace Assignment
variable {G : Game} {n : ℕ} (A : Assignment G n)

def failures := (Finset.univ.filter fun i => ¬ A.Pass i).card
def rewards := (Finset.univ.filter fun i => G.reward (A.label i) = true).card

theorem full_bits (G : Game) (n : ℕ) : bits (card (Full G n)) = n * G.C₁ := by
  unfold Full
  rw [Fintype.card_fun, Fintype.card_fin, bits_pow, G.visible_bits]

theorem packet_count (i : Fin n) : card (A.Packet i) =
    (8^G.d * 8^G.d) * (16 * ((card G.K)^G.d * (A.height i * G.size (A.label i)))) := by
  simp only [Packet, Tags, Game.Vec, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

theorem packet_pos (i : Fin n) : 0 < card (A.Packet i) := by
  have hp : 0 < card G.K := Fintype.card_pos
  have hh := A.height_pos i
  have hs := G.size_pos (A.label i)
  rw [packet_count]
  positivity

theorem message_pos : 0 < card A.Message := by
  unfold Message
  rw [Fintype.card_pi]
  exact Finset.prod_pos fun i _ => A.packet_pos i

theorem packet_bits (i : Fin n) : bits (card (A.Packet i)) =
    G.Q - G.C₁ + (if G.reward (A.label i) then (1:ℝ) else 0) * G.bonus -
    (if ¬ A.Pass i then (1:ℝ) else 0) * bits 3 := by
  have hp : 0 < card G.K := Fintype.card_pos
  have hh := A.height_pos i
  have hs := G.size_pos (A.label i)
  rw [packet_count, bits_mul (by positivity) (by positivity),
    bits_mul (by positivity) (by positivity), bits_mul (by positivity) (by positivity),
    bits_mul (by positivity) (by positivity), bits_mul hh hs, bits_pow, bits_pow]
  unfold Game.Q Game.bonus height Game.size
  cases h : G.reward (A.label i) <;> by_cases he : A.Pass i <;>
    simp [he, bits_one] <;> ring

theorem message_bits : bits (card A.Message) =
    n * (G.Q - G.C₁) + A.rewards * G.bonus - A.failures * bits 3 := by
  unfold Message
  rw [Fintype.card_pi, bits_prod _ (fun i => A.packet_pos i)]
  simp only [packet_bits, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    ← Finset.sum_mul, Finset.sum_boole, rewards, failures, mul_sub]

theorem product_bits : bits (card (Full G n) * card A.Message) =
    n * G.Q + G.bonus * A.rewards - A.failures * bits 3 := by
  rw [bits_mul Fintype.card_pos A.message_pos, full_bits, A.message_bits]
  ring

end Assignment
end ZCorner
