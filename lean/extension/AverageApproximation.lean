import AverageSearch
import Approximation
import Mathlib.Data.Nat.Pairing

/-! A dovetailed rational approximation. Each stage checks one choice of
length, message counts and rational threshold. -/
namespace ZCorner.Channel
open Filter Topology

def trial (T : Channel) (n i j p q : ℕ) : ℚ :=
  if 0 < q ∧ T.avgSearch n i j p q = true then (p : ℚ) / q else 0

def stage (T : Channel) (k : ℕ) : ℚ :=
  let (n,w) := k.unpair
  let (i,x) := w.unpair
  let (j,y) := x.unpair
  let (p,q) := y.unpair
  T.trial n i j p q

def avgLower (T : Channel) (k : ℕ) :=
  ((Finset.range (k+1)).image T.stage).max'
    ⟨_,Finset.mem_image_of_mem T.stage (Finset.mem_range.mpr (Nat.zero_lt_succ k))⟩

theorem stage_le (T : Channel) {l k : ℕ} (h : l ≤ k) : T.stage l ≤ T.avgLower k :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h)))

theorem avgLower_spec (T : Channel) (k : ℕ) : ∃ l ≤ k, T.stage l = T.avgLower k := by
  obtain ⟨l,hl,e⟩ := Finset.mem_image.mp (Finset.max'_mem
    ((Finset.range (k+1)).image T.stage)
    ⟨_,Finset.mem_image_of_mem T.stage (Finset.mem_range.mpr (Nat.zero_lt_succ k))⟩)
  exact ⟨l,Nat.lt_succ_iff.mp (Finset.mem_range.mp hl),e⟩

theorem avgLower_monotone (T : Channel) : Monotone T.avgLower := by
  intro i j h
  obtain ⟨l,hl,e⟩ := T.avgLower_spec i
  exact e.symm.trans_le (T.stage_le (hl.trans h))

theorem avgLower_nonneg (T : Channel) (k : ℕ) : 0 ≤ T.avgLower k := by
  refine le_trans ?_ (T.stage_le (Nat.zero_le k))
  simp only [stage,trial]
  split <;> positivity

variable {T : Channel} (ha : Nonempty T.A) (hb : Nonempty T.B)
include ha hb

theorem zero_le_average : T.capacity₀ ≤ T.capacityAvg := by
  refine csSup_le (sums_nonempty ha hb) ?_
  rintro _ ⟨x,y,h,rfl⟩
  exact h.average.sum_bound T.block_at_capacity

theorem avgLower_le (k : ℕ) : (T.avgLower k : ℝ) ≤ T.capacityAvg := by
  obtain ⟨l,_,e⟩ := T.avgLower_spec k
  rw [← e]
  have h (n i j p q : ℕ) : (T.trial n i j p q : ℝ) ≤ T.capacityAvg := by
    unfold trial
    split
    next ht =>
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      exact ((avg_strict_lower_cut ha hb p q ht.1).mpr ⟨n,i,j,ht.2⟩).le
    next =>
      rw [Rat.cast_zero]
      exact (capacity_nonneg ha hb).trans (zero_le_average ha hb)
  exact h _ _ _ _ _

theorem avgLower_limit : Tendsto (fun k => (T.avgLower k : ℝ)) atTop (𝓝 T.capacityAvg) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases h : x < 0
    · exact Eventually.of_forall fun k => h.trans_le (Rat.cast_nonneg.mpr (T.avgLower_nonneg k))
    obtain ⟨v,hv,hlt⟩ := exists_rat_btwn hx
    have nonneg : 0 ≤ v := Rat.cast_nonneg.mp ((not_lt.mp h).trans hv.le)
    let p := v.num.toNat
    have ev : (p : ℚ) / v.den = v := by
      have ep : (p : ℤ) = v.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr nonneg)
      have hvd := Rat.num_div_den v
      rw [← ep] at hvd
      simpa only [Int.cast_natCast] using hvd
    have htest : (p:ℝ) / v.den < T.capacityAvg := by
      simpa only [Rat.cast_div, Rat.cast_natCast] using
        ((congrArg (fun t : ℚ => (t : ℝ)) ev).trans_lt hlt)
    obtain ⟨n,i,j,hs⟩ := (avg_strict_lower_cut ha hb p v.den v.den_pos).mp htest
    let l := Nat.pair n (Nat.pair i (Nat.pair j (Nat.pair p v.den)))
    have el : T.stage l = v := by
      simp only [stage,l,Nat.unpair_pair,trial,ite_eq_left (And.intro v.den_pos hs),ev]
    refine (eventually_ge_atTop l).mono fun k hk =>
      hv.trans_le (Rat.cast_le.mpr (el.symm.trans_le (T.stage_le hk)))
  · intro x hx
    exact Eventually.of_forall fun k => (avgLower_le ha hb k).trans_lt hx

end ZCorner.Channel
#print axioms ZCorner.Channel.avgLower_monotone
#print axioms ZCorner.Channel.avgLower_le
#print axioms ZCorner.Channel.avgLower_limit
