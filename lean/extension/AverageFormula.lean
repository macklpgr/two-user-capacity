import EmpiricalInformation

/-! A multi-letter characterization and the finite converse for every channel. -/
noncomputable section
namespace ZCorner.Channel
open Filter Topology Fintype
open scoped Classical BigOperators
variable {T : Channel} {n : ℕ}

namespace Scheme
variable (C : T.Scheme n)

def readX (i : C.I) (_ : C.J) := fun k => T.f (C.a i k)
def readY (j : C.J) (i : C.I) := fun k => T.g (C.a i k) (C.b j k)
def totalInfo := Link.information C.readX + Link.information C.readY

def experiment : T.Design n C.I C.J where
  a := C.a
  b := C.b
  left := Link.likelihood C.readX
  right := Link.likelihood C.readY
  first _ _ := rfl
  second _ _ := rfl

theorem information_rates (hn : 0 < n) :
    T.Average (Link.information C.readX / n) (Link.information C.readY / n) := by
  have := C.ni
  have := C.nj
  exact C.experiment.achievable hn

theorem fano_sum :
    (1 - C.error) * bits (card C.I * card C.J) ≤ C.totalInfo + 2 := by
  have := C.ni
  have := C.nj
  let g := fun p => if C.ok p then (1:ℝ) else 0
  have he : (𝔼 p, g p) = 1 - C.error := by
    simp only [g, Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_prod,
      Nat.cast_mul, error, success, sub_sub_cancel]
  have h₁ := Link.fano C.readX C.d C.ok (fun _ h => h.1)
  have h₂ := Link.fano C.readY C.e (fun p => C.ok p.swap) (fun _ h => h.2)
  have swap : (𝔼 p : C.J × C.I, g p.swap) = 1 - C.error :=
    (Fintype.expect_equiv (Equiv.prodComm C.J C.I) _ g (fun _ => rfl)).trans he
  change (𝔼 p, g p) * _ - 1 ≤ _ at h₁
  change (𝔼 p : C.J × C.I, g p.swap) * _ - 1 ≤ _ at h₂
  rw [he] at h₁
  rw [swap] at h₂
  rw [bits_mul Fintype.card_pos Fintype.card_pos, totalInfo]
  linarith

end Scheme

def avgSums (T : Channel) : Set ℝ := {z | ∃ r s, T.Average r s ∧ r+s = z}

theorem Scheme.joint_bound (C : T.Scheme n) :
    C.success.card ≤ (card T.X * card T.Y)^n := by
  let encode : C.I × C.J → (Fin n → T.X) × (Fin n → T.Y) :=
    fun p => (C.readX p.1 p.2, C.readY p.2 p.1)
  have hi : Set.InjOn encode ↑C.success := by
    intro p hp q hq he
    have ep := (Finset.mem_filter.mp hp).2
    have eq := (Finset.mem_filter.mp hq).2
    exact Prod.ext (ep.1.symm.trans ((congrArg C.d (congrArg Prod.fst he)).trans eq.1))
      (ep.2.symm.trans ((congrArg C.e (congrArg Prod.snd he)).trans eq.2))
  simpa only [Finset.card_univ, card_prod, card_fun, card_fin, mul_pow] using
    Finset.card_le_card_of_injOn (t := Finset.univ) encode (fun _ _ => Finset.mem_univ _) hi

theorem avg_bounded (T : Channel) : BddAbove T.avgSums := by
  refine ⟨bits (2*(card T.X * card T.Y)) + 1, ?_⟩
  rintro _ ⟨x,y,h,rfl⟩
  obtain ⟨m,hm,C,he,hx,hy⟩ :=
    ((eventually_gt_atTop 0).and (h (1/2) (by norm_num))).exists
  have hi := Fintype.card_pos_iff.mpr C.ni
  have hj := Fintype.card_pos_iff.mpr C.nj
  have hdiv : 1/2 < (C.success.card : ℝ) / ((card C.I : ℝ) * card C.J) := by
    unfold Scheme.error at he
    linarith
  have lo := (lt_div_iff₀ (by positivity : 0 < (card C.I : ℝ) * card C.J)).mp hdiv
  have size : card C.I * card C.J ≤ 2 * C.success.card := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    linarith
  have ht := size.trans (Nat.mul_le_mul (show 2 ≤ 2^m from
    (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) hm)) C.joint_bound)
  rw [← mul_pow] at ht
  have hr := rate_bound hm (Nat.mul_pos hi hj) ht
  rw [bits_mul hi hj, add_div] at hr
  unfold Scheme.rate₁ at hx
  unfold Scheme.rate₂ at hy
  linarith

theorem Scheme.information_le (C : T.Scheme n) (hn : 0 < n) :
    C.totalInfo / n ≤ T.capacityAvg := by
  rw [totalInfo, add_div]
  exact le_csSup T.avg_bounded ⟨_,_,C.information_rates hn,rfl⟩

/-- An unconditional finite inequality, with the operational average-error
sum capacity on the right. -/
theorem block_at_capacity (T : Channel) : T.BlockBound T.capacityAvg := by
  intro n hn C
  have h := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp (C.information_le hn)
  rw [mul_comm] at h
  exact C.fano_sum.trans (add_le_add_left h 2)

theorem block_iff (ha : Nonempty T.A) (hb : Nonempty T.B) (z : ℝ) :
    T.BlockBound z ↔ T.capacityAvg ≤ z := by
  constructor
  · intro h
    obtain ⟨_,x,y,hit,rfl⟩ := sums_nonempty ha hb
    refine csSup_le ⟨x+y,x,y,hit.average,rfl⟩ ?_
    rintro _ ⟨a,b,hab,rfl⟩
    exact hab.sum_bound h
  · intro h n hn C
    exact (T.block_at_capacity n hn C).trans (by gcongr)

def infoSums (T : Channel) : Set ℝ :=
  {z | ∃ n : ℕ, 0 < n ∧ ∃ C : T.Scheme n, C.totalInfo / n = z}

theorem average_formula (ha : Nonempty T.A) (hb : Nonempty T.B) :
    T.capacityAvg = sSup T.infoSums := by
  have up : ∀ x ∈ T.infoSums, x ≤ T.capacityAvg := by
    rintro _ ⟨n,hn,C,rfl⟩
    exact C.information_le hn
  obtain ⟨_,_,_,h,_⟩ := sums_nonempty ha hb
  obtain ⟨n,hn,C,_⟩ := ((eventually_gt_atTop 0).and (h 1 one_pos)).exists
  refine le_antisymm ((block_iff ha hb _).mp ?_)
    (csSup_le ⟨_,n,hn,C.toScheme,rfl⟩ up)
  intro m hm D
  have le : D.totalInfo / m ≤ sSup T.infoSums :=
    le_csSup ⟨_,up⟩ ⟨m,hm,D,rfl⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hm), mul_comm] at le
  exact D.fano_sum.trans (add_le_add_left le 2)

end ZCorner.Channel
#print axioms ZCorner.Channel.block_at_capacity
#print axioms ZCorner.Channel.average_formula
