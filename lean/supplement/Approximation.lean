import Converse

/-!
An executable monotone sequence of rational lower bounds. The index k
limits the block length, numerator and denominator simultaneously.
No logarithm is evaluated by the algorithm.
-/
namespace ZCorner.Channel
open Filter Topology Fintype

def candidates (T : Channel) (k : ℕ) : Finset ℚ :=
  let R := Finset.range (k+1)
  let triples := (R ×ˢ (R ×ˢ R)).filter fun t =>
    0 < t.1 ∧ 0 < t.2.2 ∧ T.search t.1 t.2.1 t.2.2 = true
  insert 0 (triples.image fun t => (t.2.1 : ℚ) / t.2.2)

theorem candidate_zero (T : Channel) (k : ℕ) : 0 ∈ T.candidates k := Finset.mem_insert_self _ _

def lower (T : Channel) (k : ℕ) : ℚ :=
  (T.candidates k).max' ⟨0,T.candidate_zero k⟩

theorem lower_mem (T : Channel) (k : ℕ) : T.lower k ∈ T.candidates k :=
  Finset.max'_mem _ _

theorem candidate_iff (T : Channel) (k : ℕ) (v : ℚ) :
    v ∈ T.candidates k ↔ v = 0 ∨ ∃ n p q : ℕ, n ≤ k ∧ p ≤ k ∧ q ≤ k ∧
      0 < n ∧ 0 < q ∧ T.search n p q = true ∧ (p : ℚ) / q = v := by
  simp only [candidates, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro (hz | ⟨⟨n,p,q⟩,⟨⟨hn,hp,hq⟩,hn',hq',hs⟩,e⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨n,p,q,hn,hp,hq,hn',hq',hs,e⟩
  · rintro (hz | ⟨n,p,q,hn,hp,hq,hn',hq',hs,e⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨⟨n,p,q⟩,⟨⟨hn,hp,hq⟩,hn',hq',hs⟩,e⟩

theorem lower_monotone (T : Channel) : Monotone T.lower := by
  intro i j hij
  apply Finset.le_max'
  rw [candidate_iff]
  rcases (T.candidate_iff i _).mp (T.lower_mem i) with h | ⟨n,p,q,hn,hp,hq,rest⟩
  · exact Or.inl h
  · exact Or.inr ⟨n,p,q,hn.trans hij,hp.trans hij,hq.trans hij,rest⟩

variable {T : Channel} (ha : Nonempty T.A) (hb : Nonempty T.B)
include ha hb

theorem capacity_nonneg : 0 ≤ T.capacity₀ := by
  obtain ⟨_,_,_,hr,_⟩ := sums_nonempty ha hb
  obtain ⟨n,hn,C,_⟩ := ((eventually_gt_atTop 0).and (hr 1 zero_lt_one)).exists
  have hc : C.rate₁ + C.rate₂ ∈ T.sums := ⟨_,_,C.achievable hn,rfl⟩
  refine le_trans ?_ (le_csSup T.sums_bounded hc)
  exact add_nonneg
    (div_nonneg (bits_nonneg (Fintype.card_pos_iff.mpr C.ni)) (Nat.cast_nonneg n))
    (div_nonneg (bits_nonneg (Fintype.card_pos_iff.mpr C.nj)) (Nat.cast_nonneg n))

theorem lower_le (k : ℕ) : (T.lower k : ℝ) ≤ T.capacity₀ := by
  rcases (T.candidate_iff k _).mp (T.lower_mem k) with h | ⟨n,p,q,_,_,_,hn,hq,hs,e⟩
  · rw [h,Rat.cast_zero]
    exact capacity_nonneg ha hb
  · rw [← e, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    exact ((strict_lower_cut ha hb p q hq).mpr ⟨n,hn,hs⟩).le

theorem lower_limit : Tendsto (fun k => (T.lower k : ℝ)) atTop (𝓝 T.capacity₀) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases h : x < 0
    · exact Eventually.of_forall fun k =>
        h.trans_le (Rat.cast_nonneg.mpr (Finset.le_max' _ _ (T.candidate_zero k)))
    obtain ⟨v,hv,hlt⟩ := exists_rat_btwn hx
    have nonneg : 0 ≤ v := Rat.cast_nonneg.mp ((not_lt.mp h).trans hv.le)
    let p := v.num.toNat
    have ev : (p : ℚ) / v.den = v := by
      have ep : (p : ℤ) = v.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr nonneg)
      have hvd := Rat.num_div_den v
      rw [← ep] at hvd
      simpa only [Int.cast_natCast] using hvd
    have htest : (p:ℝ) / v.den < T.capacity₀ := by
      simpa only [Rat.cast_div, Rat.cast_natCast] using
        ((congrArg (fun t : ℚ => (t : ℝ)) ev).trans_lt hlt)
    obtain ⟨n,hn,hs⟩ := (strict_lower_cut ha hb p v.den v.den_pos).mp htest
    refine (eventually_ge_atTop (n + p + v.den)).mono ?_
    intro k hk
    have hmem : v ∈ T.candidates k := (T.candidate_iff k v).mpr
      (Or.inr ⟨n,p,v.den,by omega,by omega,by omega,hn,v.den_pos,hs,ev⟩)
    exact hv.trans_le (Rat.cast_le.mpr (Finset.le_max' _ _ hmem))
  · intro x hx
    exact Eventually.of_forall fun k => (lower_le ha hb k).trans_lt hx

end ZCorner.Channel
