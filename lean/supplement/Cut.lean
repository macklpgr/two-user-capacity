import Search

/-!
The strict lower cut of the ordinary zero-error sum capacity over all
codes. The channel need not be the channel constructed from tests.
-/
noncomputable section
namespace ZCorner
open Fintype Filter Topology

theorem bits_mono {i j : ℕ} (hi : 0 < i) (h : i ≤ j) : bits i ≤ bits j := by
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (Nat.cast_le.mpr h))
    (Real.log_nonneg (by norm_num))

theorem rate_bound {i k n : ℕ} (hn : 0 < n) (hi : 0 < i) (h : i ≤ k^n) :
    bits i / n ≤ bits k := by
  refine (div_le_div_of_nonneg_right (bits_mono hi h) (Nat.cast_nonneg n)).trans ?_
  rw [bits_pow, mul_div_cancel_left₀ _ (by positivity)]

theorem rate_test {i j n p q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hi : 0 < i) (hj : 0 < j) :
    (p:ℝ) / q < bits i / n + bits j / n ↔ 2^(p*n) < (i*j)^q := by
  have log2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rw [← add_div, ← bits_mul hi hj]
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  rw [← Real.log_lt_log_iff (x := (2:ℝ)^(p*n)) (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Nat.cast_mul]
  unfold bits
  rw [Nat.cast_mul]
  field_simp

namespace Channel
variable {T : Channel} {n : ℕ}

def sums (T : Channel) : Set ℝ := {z | ∃ r s, T.Achievable r s ∧ r+s = z}

def capacity₀ (T : Channel) := sSup T.sums

/-- A strict threshold below an achievable sum is exceeded at finite length. -/
theorem finite_witness {r s z : ℝ} (h : T.Achievable r s) (hz : z < r+s) :
    ∃ n : ℕ, 0 < n ∧ ∃ C : T.Pair n, z < C.rate₁ + C.rate₂ := by
  have hε : 0 < (r+s-z)/3 := by linarith
  obtain ⟨m,hm,C,h₁,h₂⟩ := ((eventually_gt_atTop 0).and (h _ hε)).exists
  exact ⟨m,hm,C,by linarith⟩

theorem sums_bounded (T : Channel) : BddAbove T.sums := by
  refine ⟨bits (card T.X) + bits (card T.Y), ?_⟩
  rintro _ ⟨r,s,h,rfl⟩
  by_contra! hlt
  obtain ⟨m,hm,C,hC⟩ := finite_witness h hlt
  have h₁ := rate_bound hm (Fintype.card_pos_iff.mpr C.ni) C.first_bound
  have h₂ := rate_bound hm (Fintype.card_pos_iff.mpr C.nj) C.second_bound
  exact hC.not_ge (add_le_add h₁ h₂)

theorem sums_nonempty (ha : Nonempty T.A) (hb : Nonempty T.B) : T.sums.Nonempty := by
  obtain ⟨a⟩ := ha
  obtain ⟨b⟩ := hb
  let C : T.Pair 1 := {
    I := Unit
    J := Unit
    ni := inferInstance
    nj := inferInstance
    a := fun _ _ => a
    b := fun _ _ => b
    d := fun _ => ()
    e := fun _ => ()
    first := fun _ => rfl
    second := fun _ _ => rfl }
  exact ⟨_, _, _, C.achievable (by decide), rfl⟩

theorem strict_lower_cut (ha : Nonempty T.A) (hb : Nonempty T.B)
    (p q : ℕ) (hq : 0 < q) :
    (p:ℝ) / q < T.capacity₀ ↔ ∃ n : ℕ, 0 < n ∧ T.search n p q = true := by
  unfold capacity₀
  rw [lt_csSup_iff T.sums_bounded (sums_nonempty ha hb)]
  constructor
  · rintro ⟨_,⟨r,s,h,rfl⟩,hlt⟩
    obtain ⟨m,hm,C,hC⟩ := finite_witness h hlt
    exact ⟨m,hm,(T.search_spec m p q).mpr
      ⟨C,(rate_test hm hq (Fintype.card_pos_iff.mpr C.ni)
        (Fintype.card_pos_iff.mpr C.nj)).mp hC⟩⟩
  · rintro ⟨m,hm,hsearch⟩
    obtain ⟨C,hC⟩ := (T.search_spec m p q).mp hsearch
    exact ⟨_,⟨_,_,C.achievable hm,rfl⟩,
      (rate_test hm hq (Fintype.card_pos_iff.mpr C.ni)
        (Fintype.card_pos_iff.mpr C.nj)).mpr hC⟩

end Channel

theorem capacity_lower_bound {G : Game} {length : ℕ → ℕ} {r : ℝ}
    (A : (j : ℕ) → Assignment G (length j)) (pos : ∀ j, 0 < length j)
    (rewards : Tendsto (fun j => (A j).rewards / (length j : ℝ)) atTop (𝓝 r))
    (failures : Tendsto (fun j => (A j).failures / (length j : ℝ)) atTop (𝓝 0)) :
    G.Q + G.bonus * r ≤ G.channel.capacity₀ := by
  exact le_csSup G.channel.sums_bounded
    ⟨_,_,achievable_corner A pos rewards failures, by ring⟩

end ZCorner
