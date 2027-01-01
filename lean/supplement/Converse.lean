import Errors

/-!
Limit steps and supporting functionals. `BlockBound` is a hypothesis.
Its information-theoretic proof in the paper is outside this supplement.
The first-output bound is proved here without that hypothesis.
-/
noncomputable section
namespace ZCorner.Channel
open Filter Topology Fintype
variable {T : Channel} {r s B : ℝ}

def BlockBound (T : Channel) (B : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ C : T.Scheme n,
    (1 - C.error) * bits (card C.I * card C.J) ≤ n * B + 2

theorem overhead (x k : ℝ) :
    Tendsto (fun n : ℕ => x + k / n) atTop (𝓝 x) := by
  have lim : Tendsto (fun n : ℕ => k / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [add_zero] using lim.const_add x

theorem small : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 / 2 := by
  have lo : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hi : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1/2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  exact lo.and hi

theorem Average.first (h : T.Average r s) : r ≤ bits (card T.X) := by
  have idlim : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have lim := (tendsto_const_nhds (x := r)).sub idlim
  rw [sub_zero] at lim
  refine le_of_tendsto lim (small.mono ?_)
  rintro ε ⟨he,hhalf⟩
  refine ge_of_tendsto (overhead (bits (card T.X)) 1)
    (((eventually_gt_atTop 0).and (h ε he)).mono ?_)
  rintro n ⟨hn,C,herr,h₁,_⟩
  exact h₁.le.trans (C.first_estimate hn (herr.trans hhalf))

theorem BlockBound.normalized (bound : T.BlockBound B) {n : ℕ} (hn : 0 < n)
    (C : T.Scheme n) :
    (1 - C.error) * (C.rate₁ + C.rate₂) ≤ B + 2 / n := by
  have est := bound n hn C
  rw [bits_mul (Fintype.card_pos_iff.mpr C.ni) (Fintype.card_pos_iff.mpr C.nj)] at est
  have scaled := div_le_div_of_nonneg_right est (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [add_div ((n:ℝ)*B) 2, mul_div_cancel_left₀ _ (by positivity), mul_div_assoc, add_div] at scaled
  exact scaled

theorem bits_nonneg {i : ℕ} (hi : 0 < i) : 0 ≤ bits i := by
  rw [← bits_one]
  exact bits_mono (by decide) hi

theorem Average.sum_bound (h : T.Average r s) (bound : T.BlockBound B) :
    r + s ≤ B := by
  have idlim : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have lim := ((tendsto_const_nhds (x := (1:ℝ))).sub idlim).mul
    (((tendsto_const_nhds (x := r)).sub idlim).add ((tendsto_const_nhds (x := s)).sub idlim))
  rw [sub_zero, sub_zero, sub_zero, one_mul] at lim
  refine le_of_tendsto lim (small.mono ?_)
  rintro ε ⟨he,hhalf⟩
  refine ge_of_tendsto (overhead B 2) (((eventually_gt_atTop 0).and (h ε he)).mono ?_)
  rintro n ⟨hn,C,herr,h₁,h₂⟩
  have nonneg : 0 ≤ C.rate₁ + C.rate₂ :=
    add_nonneg
      (div_nonneg (bits_nonneg (Fintype.card_pos_iff.mpr C.ni)) (Nat.cast_nonneg n))
      (div_nonneg (bits_nonneg (Fintype.card_pos_iff.mpr C.nj)) (Nat.cast_nonneg n))
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁.le h₂.le)
    (by linarith : 0 ≤ 1 - ε)).trans
      ((mul_le_mul_of_nonneg_right (sub_le_sub_left herr.le 1) nonneg).trans
        (bound.normalized hn C))

def capacityAvg (T : Channel) :=
  sSup {z | ∃ r s, T.Average r s ∧ r+s = z}

def capacityMax (T : Channel) :=
  sSup {z | ∃ r s, T.Maximal r s ∧ r+s = z}

theorem maximal_eq (T : Channel) : T.capacityMax = T.capacity₀ := by
  simp only [capacityMax, capacity₀, sums, maximal_iff]

theorem exact_sums (hit : T.Achievable r (B-r)) (bound : T.BlockBound B) :
    T.capacity₀ = B ∧ T.capacityMax = B ∧ T.capacityAvg = B := by
  have bz : B ∈ T.sums := ⟨_,_,hit,by ring⟩
  have z : T.capacity₀ = B := by
    refine le_antisymm (csSup_le ⟨B,bz⟩ ?_) (le_csSup T.sums_bounded bz)
    rintro _ ⟨x,y,h,rfl⟩
    exact h.average.sum_bound bound
  refine ⟨z,T.maximal_eq.trans z,?_⟩
  let S := {v | ∃ x y, T.Average x y ∧ x+y = v}
  have ba : B ∈ S := ⟨_,_,hit.average,by ring⟩
  have up : ∀ v ∈ S, v ≤ B := by
    rintro _ ⟨x,y,h,rfl⟩
    exact h.sum_bound bound
  exact le_antisymm (csSup_le ⟨B,ba⟩ up) (le_csSup ⟨B,up⟩ ba)

theorem Average.support {a b : ℝ} (h : T.Average r s) (bound : T.BlockBound B)
    (hab : b ≤ a) (hb : 0 < b) :
    a*r + b*s ≤ (a-b) * bits (card T.X) + b*B := by
  have first := mul_le_mul_of_nonneg_left h.first (sub_nonneg.mpr hab)
  have both := mul_le_mul_of_nonneg_left (h.sum_bound bound) hb.le
  linarith

theorem Average.unique {a b : ℝ} (h : T.Average r s) (bound : T.BlockBound B)
    (hab : b < a) (hb : 0 < b) (tight : a*r + b*s = (a-b) * bits (card T.X) + b*B) :
    r = bits (card T.X) ∧ s = B - bits (card T.X) := by
  have fr : r = bits (card T.X) := by
    refine h.first.eq_or_lt.resolve_right ?_
    intro loose
    have := mul_lt_mul_of_pos_left loose (sub_pos.mpr hab)
    have := mul_le_mul_of_nonneg_left (h.sum_bound bound) hb.le
    linarith
  refine ⟨fr,(mul_left_cancel₀ hb.ne' ?_)⟩
  rw [fr] at tight
  linarith

end ZCorner.Channel
