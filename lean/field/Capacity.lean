import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The field and the five observations

Mack Grenfell, 31 December 2026.
Developed and written with OpenAI Codex under Mack Grenfell's direction.
No human mathematical review or peer review.
-/

noncomputable section
namespace Capacity

abbrev Slot := Fin 5

variable {α : Type*} {R : Type*} [CommRing R]

def top (z : Slot → R) (j : Slot) : R :=
  (z 2 - z 1) * (z j - z 0)

def bottom (z : Slot → R) (j : Slot) : R :=
  (z 2 - z 0) * (z j - z 1)

def cross (z w : Slot → R) (j : Slot) : R :=
  top z j * bottom w j - top w j * bottom z j

/- The tests include both the trivial and the nontrivial polynomials.
Only the latter have to stay nonzero. -/
private abbrev Test (α : Type*) :=
  α ⊕ (α × α) ⊕ ((Slot → α) × (Slot → α) × Slot)

private def test (x : α → R) : Test α → R
  | .inl a => x a
  | .inr (.inl (a,b)) => x a - x b
  | .inr (.inr (f,g,j)) => cross (x ∘ f) (x ∘ g) j

private theorem test_map {S : Type*} [CommRing S] (φ : R →+* S)
    (x : α → R) (i : Test α) : φ (test x i) = test (φ ∘ x) i := by
  rcases i with a | ⟨a,b⟩ | ⟨f,g,j⟩ <;> simp [test, cross, top, bottom, Function.comp_def]

/-- A finite list of individually avoidable zero sets can be avoided simultaneously.
On a line joining two assignments it suffices to avoid finitely many univariate roots. -/
private theorem avoid (s : Finset (Test α))
    (hs : ∀ i ∈ s, ∃ x : α → ℤ, test x i ≠ 0) :
    ∃ x : α → ℤ, ∀ i ∈ s, test x i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x,hx⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    obtain ⟨y,hy⟩ := hs a (Finset.mem_insert_self ..)
    let line (b : α) := Polynomial.C (x b) + Polynomial.X * Polynomial.C (y b - x b)
    have left : Polynomial.evalRingHom 0 ∘ line = x := by
      funext b
      simp [line]
    have right : Polynomial.evalRingHom 1 ∘ line = y := by
      funext b
      simp [line]
    have good : ∏ i ∈ insert a s, test line i ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi he
      rcases Finset.mem_insert.mp hi with rfl | h
      · apply hy
        simpa only [test_map, right, map_zero] using congrArg (Polynomial.evalRingHom 1) he
      · apply hx i h
        simpa only [test_map, left, map_zero] using congrArg (Polynomial.evalRingHom 0) he
    by_contra nope
    apply good
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero]
    change Polynomial.evalRingHom t _ = 0
    rw [map_prod]
    by_contra hn
    apply nope
    refine ⟨Polynomial.evalRingHom t ∘ line, fun i hi => ?_⟩
    rw [← test_map]
    exact Finset.prod_ne_zero_iff.mp hn i hi

/-- Pick an arbitrarily large prime preserving every nontrivial test. -/
private theorem specialize [Fintype α] (bound : ℕ) :
    ∃ p : ℕ, bound < p ∧ p.Prime ∧ ∃ σ : α → ZMod p,
      ∀ i : Test α, test σ i = 0 → ∀ x : α → ℤ, test x i = 0 := by
  classical
  let s := Finset.univ.filter fun i : Test α => ∃ x : α → ℤ, test x i ≠ 0
  obtain ⟨x,hx⟩ := avoid s (fun _ h => (Finset.mem_filter.mp h).2)
  let d := ∏ i ∈ s, test x i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr hx
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (bound + d.natAbs + 1)
  let _ : Fact p.Prime := ⟨prime⟩
  let φ := Int.castRingHom (ZMod p)
  have keep : φ d ≠ 0 := by
    intro h
    have div := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)
    rw [Int.natAbs_natCast] at div
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) div
    omega
  unfold d at keep
  rw [map_prod] at keep
  refine ⟨p, by omega, prime, φ ∘ x, ?_⟩
  intro i hi y
  by_contra hy
  have mem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, y, hy⟩
  exact Finset.prod_ne_zero_iff.mp keep i mem ((test_map φ x i).trans hi)

/- Identify just two letters over the integers. The two numerator edges share
one edge across j = 3,4. The same holds for the two denominator edges. -/
private def edge (u v a b : α) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

private theorem collapse [Fintype α] (a b : α) :
    ∃ x : α → ℤ, ∀ u v, x u = x v ↔ u = v ∨ edge u v a b := by
  classical
  let e := Fintype.equivFin α
  let c := fun u => if u = a then b else u
  refine ⟨fun u => (e (c u)).val, ?_⟩
  intro u v
  simp only [Int.natCast_inj, Fin.val_inj, e.injective.eq_iff, c, edge]
  split_ifs <;> grind

private theorem numerator [Fintype α] {f g : Slot → α}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (j : Slot) (hj : j = 3 ∨ j = 4)
    (h : ∀ x : α → ℤ, cross (x ∘ f) (x ∘ g) j = 0)
    (a b : α) (hab : (a = f 2 ∧ b = f 1) ∨ (a = f j ∧ b = f 0)) :
    edge (g 2) (g 1) a b ∨ edge (g j) (g 0) a b := by
  obtain ⟨x,hx⟩ := collapse a b
  have ht : top (x ∘ f) j = 0 := by
    simp only [top, Function.comp_apply, mul_eq_zero, sub_eq_zero, hx, edge]
    grind
  have hb : bottom (x ∘ f) j ≠ 0 := by
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hj with rfl | rfl <;>
      simp [bottom, sub_eq_zero, hx, edge, hf.eq_iff]
  have he := sub_eq_zero.mp (h x)
  rw [ht, zero_mul] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_right hb
  simpa [top, sub_eq_zero, hx, hg.eq_iff, show j ≠ 0 by rcases hj with rfl | rfl <;> decide] using hz

private theorem denominator [Fintype α] {f g : Slot → α}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (j : Slot) (hj : j = 3 ∨ j = 4)
    (h : ∀ x : α → ℤ, cross (x ∘ f) (x ∘ g) j = 0) :
    edge (g 2) (g 0) (f 2) (f 0) ∨ edge (g j) (g 1) (f 2) (f 0) := by
  obtain ⟨x,hx⟩ := collapse (f 2) (f 0)
  have ht : top (x ∘ f) j ≠ 0 := by
    rcases hj with rfl | rfl <;> simp [top, sub_eq_zero, hx, edge, hf.eq_iff]
  have hb : bottom (x ∘ f) j = 0 := by simp [bottom, sub_eq_zero, hx, edge]
  have he := sub_eq_zero.mp (h x)
  rw [hb, mul_zero] at he
  have hz := (mul_eq_zero.mp he).resolve_left ht
  simpa [bottom, sub_eq_zero, hx, hg.eq_iff, show j ≠ 1 by rcases hj with rfl | rfl <;> decide] using hz

private theorem recover [Fintype α] {f g : Slot → α}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ j : Slot, j = 3 ∨ j = 4 → ∀ x : α → ℤ, cross (x ∘ f) (x ∘ g) j = 0) :
    f = g := by
  have diff := hg.ne (show (3 : Slot) ≠ 4 by decide)
  have n : edge (g 2) (g 1) (f 2) (f 1) := by
    have u := numerator hf hg 3 (.inl rfl) (h 3 (.inl rfl)) _ _ (.inl ⟨rfl,rfl⟩)
    have v := numerator hf hg 4 (.inr rfl) (h 4 (.inr rfl)) _ _ (.inl ⟨rfl,rfl⟩)
    unfold edge at *
    grind
  have d : edge (g 2) (g 0) (f 2) (f 0) := by
    have u := denominator hf hg 3 (.inl rfl) (h 3 (.inl rfl))
    have v := denominator hf hg 4 (.inr rfl) (h 4 (.inr rfl))
    unfold edge at *
    grind
  have h10 := hf.ne (show (1 : Slot) ≠ 0 by decide)
  have h20 := hf.ne (show (2 : Slot) ≠ 0 by decide)
  have h21 := hf.ne (show (2 : Slot) ≠ 1 by decide)
  unfold edge at n d
  have first : f 2 = g 2 ∧ f 1 = g 1 ∧ f 0 = g 0 := by grind
  have last (j : Slot) (hj : j = 3 ∨ j = 4) : f j = g j := by
    have u := numerator hf hg j hj (h j hj) _ _ (.inr ⟨rfl,rfl⟩)
    unfold edge at u
    grind
  funext j
  fin_cases j
  · exact first.2.2
  · exact first.2.1
  · exact first.1
  · exact last 3 (.inl rfl)
  · exact last 4 (.inr rfl)

variable {K : Type*} [Field K]

def ratio (z : Slot → K) (j : Slot) : K := top z j / bottom z j

def signature (z : Slot → K) : K × K := (ratio z 3, ratio z 4)

/-- The two ratios distinguish all ordered injections of five positions into the alphabet. -/
def Separates (σ : α → K) : Prop :=
  ∀ f g : Slot → α, Function.Injective f → Function.Injective g →
    signature (σ ∘ f) = signature (σ ∘ g) → f = g

theorem bottom_ne {z : Slot → K} (hz : Function.Injective z)
    {j : Slot} (hj : j = 3 ∨ j = 4) : bottom z j ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (hz.ne (by decide))) (sub_ne_zero.mpr (hz.ne (by rcases hj with rfl | rfl <;> decide)))

/-- The field lemma, with an optional extra lower bound for the prime. -/
theorem field_lemma (α : Type*) [Fintype α] (bound : ℕ) :
    ∃ p : ℕ, max (Fintype.card α) bound < p ∧ ∃ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      ∃ σ : α → ZMod p, Function.Injective σ ∧ (∀ a, σ a ≠ 0) ∧ Separates σ := by
  classical
  obtain ⟨p,hp,prime,σ,h⟩ := specialize (α := α) (max (Fintype.card α) bound)
  let _ : Fact p.Prime := ⟨prime⟩
  have inj : Function.Injective σ := by
    intro a b e
    by_contra hn
    have he := h (.inr (.inl (a,b))) (sub_eq_zero.mpr e) (fun u => if u = a then 1 else 0)
    simp [test, Ne.symm hn] at he
  refine ⟨p, hp, prime, σ, inj, ?_, ?_⟩
  · intro a ha
    have he := h (.inl a) ha (fun _ => 1)
    exact one_ne_zero (α := ℤ) he
  intro f g hf hg eq
  apply recover hf hg
  intro j hj
  have e : ratio (σ ∘ f) j = ratio (σ ∘ g) j := by
    rcases hj with rfl | rfl
    · exact congrArg Prod.fst eq
    · exact congrArg Prod.snd eq
  apply h (.inr (.inr (f,g,j)))
  exact sub_eq_zero.mpr ((div_eq_div_iff (bottom_ne (inj.comp hf) hj)
    (bottom_ne (inj.comp hg) hj)).mp e)

#print axioms field_lemma

/-! ## The change of variables at one coordinate -/

def mix (z : Slot → K) (a b : K) (j : Slot) : K := a + z j * b

def S (z : Slot → K) (a b : K) : K :=
  (z 2 - z 1) / (z 0 - z 1) * mix z a b 0

def R₁ (z : Slot → K) (a b : K) : K :=
  (z 2 - z 0) / (z 1 - z 0) * mix z a b 1

def leftCoeff (z : Slot → K) (j : Slot) : K := (z j - z 1) / (z 2 - z 1)
def rightCoeff (z : Slot → K) (j : Slot) : K := (z j - z 0) / (z 2 - z 0)

/-- Both inverse formulas, valid without any condition on a or b. -/
theorem inverse_mixtures {z : Slot → K} (hz : Function.Injective z) (a b : K) :
    S z a b / (z 2 - z 1) + R₁ z a b / (z 2 - z 0) = b ∧
    -z 1 * (S z a b / (z 2 - z 1)) - z 0 * (R₁ z a b / (z 2 - z 0)) = a := by
  have h01 : z 0 - z 1 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h20 : z 2 - z 0 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h21 : z 2 - z 1 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  unfold S R₁ mix
  rw [show z 1 - z 0 = -(z 0 - z 1) from (neg_sub ..).symm]
  constructor <;> field_simp <;> ring

theorem decompose {z : Slot → K} (hz : Function.Injective z) (a b : K) (j : Slot) :
    mix z a b j = leftCoeff z j * S z a b + rightCoeff z j * R₁ z a b := by
  obtain ⟨hb,ha⟩ := inverse_mixtures hz a b
  unfold mix leftCoeff rightCoeff
  calc
    _ = (-z 1 * (S z a b / (z 2 - z 1)) - z 0 * (R₁ z a b / (z 2 - z 0))) +
        z j * (S z a b / (z 2 - z 1) + R₁ z a b / (z 2 - z 0)) := by rw [ha,hb]
    _ = _ := by ring

theorem sum_mixtures {z : Slot → K} (hz : Function.Injective z) (a b : K) :
    S z a b + R₁ z a b = mix z a b 2 := by
  have h20 : z 2 - z 0 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h21 : z 2 - z 1 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  rw [decompose hz a b 2]
  simp [leftCoeff, rightCoeff, div_self h20, div_self h21]

/-- Normalizing observations 3 and 4 gives exactly the ratios in the field lemma. -/
theorem normalized {z : Slot → K} (hz : Function.Injective z) (a b : K)
    {j : Slot} (hj : j = 3 ∨ j = 4) :
    leftCoeff z j ≠ 0 ∧ rightCoeff z j ≠ 0 ∧
    (leftCoeff z j)⁻¹ * rightCoeff z j = ratio z j ∧
    (leftCoeff z j)⁻¹ * mix z a b j = S z a b + ratio z j * R₁ z a b := by
  have hj0 : z j - z 0 ≠ 0 := sub_ne_zero.mpr (hz.ne (by rcases hj with rfl | rfl <;> decide))
  have hj1 : z j - z 1 ≠ 0 := sub_ne_zero.mpr (hz.ne (by rcases hj with rfl | rfl <;> decide))
  have h20 : z 2 - z 0 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have h21 : z 2 - z 1 ≠ 0 := sub_ne_zero.mpr (hz.ne (by decide))
  have hl : leftCoeff z j ≠ 0 := div_ne_zero hj1 h21
  have e : (leftCoeff z j)⁻¹ * rightCoeff z j = ratio z j := by
    unfold leftCoeff rightCoeff ratio top bottom
    rw [inv_div, div_mul_div_comm, mul_comm (z j - z 1)]
  refine ⟨hl, div_ne_zero hj0 h20, e, ?_⟩
  rw [decompose hz, mul_add, inv_mul_cancel_left₀ hl, ← mul_assoc, e]

/-- Any two of S, R and S + R determine the inputs. -/
theorem two_of_three {z : Slot → K} (hz : Function.Injective z) {a b a' b' : K}
    (h : (S z a b = S z a' b' ∧ R₁ z a b = R₁ z a' b') ∨
         (S z a b = S z a' b' ∧ mix z a b 2 = mix z a' b' 2) ∨
         (R₁ z a b = R₁ z a' b' ∧ mix z a b 2 = mix z a' b' 2)) :
    a = a' ∧ b = b' := by
  rw [← sum_mixtures hz, ← sum_mixtures hz] at h
  have e : S z a b = S z a' b' ∧ R₁ z a b = R₁ z a' b' := by
    rcases h with h | ⟨u,v⟩ | ⟨u,v⟩
    · exact h
    · rw [u] at v
      exact ⟨u, add_left_cancel v⟩
    · rw [u] at v
      exact ⟨add_right_cancel v, u⟩
  have ha := inverse_mixtures hz a b
  rw [e.1, e.2] at ha
  have hb := inverse_mixtures hz a' b'
  exact ⟨ha.2.symm.trans hb.2, ha.1.symm.trans hb.1⟩

#print axioms inverse_mixtures
#print axioms decompose
#print axioms sum_mixtures
#print axioms normalized
#print axioms two_of_three

/-! ## Ranks of the maps used to compare graphs -/

open Matrix Module

variable {ι κ : Type*} [Fintype ι]

/-- The two output blocks are v + A w and B v + C w. -/
def block (A : Matrix ι ι K) (B C : Matrix κ ι K) :
    ((ι → K) × (ι → K)) →ₗ[K] ((ι → K) × (κ → K)) :=
  let fst := LinearMap.fst K (ι → K) (ι → K)
  let snd := LinearMap.snd K (ι → K) (ι → K)
  (fst + A.mulVecLin.comp snd).prod (B.mulVecLin.comp fst + C.mulVecLin.comp snd)

theorem block_apply (A : Matrix ι ι K) (B C : Matrix κ ι K) (v w : ι → K) :
    block A B C (v,w) = (v + A *ᵥ w, B *ᵥ v + C *ᵥ w) := rfl

private theorem block_kernel (A : Matrix ι ι K) (B C : Matrix κ ι K) (v w : ι → K) :
    (v,w) ∈ (block A B C).ker ↔ v = -(A *ᵥ w) ∧ w ∈ (B * A - C).mulVecLin.ker := by
  simp only [LinearMap.mem_ker, block_apply, Prod.mk_eq_zero, mulVecLin_apply,
    sub_mulVec, sub_eq_zero, ← mulVec_mulVec]
  rw [add_eq_zero_iff_eq_neg]
  refine and_congr_right fun hv => ?_
  rw [hv, mulVec_neg, neg_add_eq_zero]


/-- Eliminate the first input. The kernel projects isomorphically onto
the kernel of B A - C, including when B is singular or rectangular. -/
theorem block_rank (A : Matrix ι ι K) (B C : Matrix κ ι K) :
    finrank K (block A B C).range = Fintype.card ι + (B * A - C).rank := by
  let e : (block A B C).ker ≃ₗ[K] (B * A - C).mulVecLin.ker :=
    { toFun := fun x => ⟨x.1.2, ((block_kernel A B C _ _).mp x.2).2⟩
      invFun := fun w => ⟨(-(A *ᵥ w.1), w.1), (block_kernel A B C _ _).mpr ⟨rfl, w.2⟩⟩
      left_inv := fun x => Subtype.ext (Prod.ext ((block_kernel A B C _ _).mp x.2).1.symm rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := (block A B C).finrank_range_add_finrank_ker
  have t := (B * A - C).mulVecLin.finrank_range_add_finrank_ker
  rw [e.finrank_eq, finrank_prod, finrank_pi] at h
  rw [finrank_range_mulVecLin, finrank_pi] at t
  omega

variable [DecidableEq ι]

theorem compare_graphs (B C : Matrix κ ι K) :
    finrank K (block 1 B C).range = Fintype.card ι + (B - C).rank := by
  rw [block_rank, Matrix.mul_one]

variable [Fintype κ] [DecidableEq κ]

def defect (N : Matrix κ ι K) (x : ι → K) (y : κ → K) : Matrix κ ι K :=
  N * diagonal x - diagonal y * N

theorem graph_rank (N : Matrix κ ι K) (x : ι → K) (y : κ → K) :
    finrank K (block (diagonal x) N (diagonal y * N)).range =
      Fintype.card ι + (defect N x y).rank := block_rank ..

#print axioms block_rank
#print axioms compare_graphs
#print axioms graph_rank

/-! ## Transferring the rank bounds through a decoder -/

section Rank

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem rank_sum_two (A B : Matrix κ ι K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
    mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem rank_sum_bound {β : Type*} (s : Finset β) (A : β → Matrix κ ι K) (r : ℕ)
    (h : ∀ b, (A b).rank ≤ r) : (∑ b ∈ s, A b).rank ≤ s.card * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.card_insert_of_notMem hb, Nat.succ_mul, Nat.add_comm]
    exact (rank_sum_two ..).trans (Nat.add_le_add (h b) ih)

theorem defect_apply (N : Matrix κ ι K) (x : ι → K) (y : κ → K) (i : κ) (j : ι) :
    defect N x y i j = N i j * (x j - y i) := by
  rw [defect, Matrix.sub_apply, mul_diagonal, diagonal_mul, mul_sub, mul_comm (y i)]

/-- Two readings u and v suffice to control the rank for every function F of
the symbol. More generally it suffices for F to be constant on joint fibres. -/
theorem decode_rank {β : Type*} [Fintype β] (N : Matrix κ ι K)
    (x : ι → β) (y : κ → β) (u v F : β → K)
    (h : ∀ a b, u a = u b → v a = v b → F a = F b) :
    (defect N (F ∘ x) (F ∘ y)).rank ≤ Fintype.card β *
      ((defect N (u ∘ x) (u ∘ y)).rank + (defect N (v ∘ x) (v ∘ y)).rank) := by
  classical
  let U := defect N (u ∘ x) (u ∘ y)
  let V := defect N (v ∘ x) (v ∘ y)
  let c (b a : β) := (F a - F b) / (u a - u b)
  let d (b a : β) := if u a = u b then (F a - F b) / (v a - v b) else 0
  have splitDiff (b a : β) : (u a - u b) * c b a + (v a - v b) * d b a = F a - F b := by
    unfold c d
    by_cases hu : u a = u b
    · rw [ite_eq_left hu, hu, sub_self, zero_mul, zero_add]
      by_cases hv : v a = v b
      · rw [h a b hu hv, sub_self, zero_div, mul_zero]
      · exact mul_div_cancel₀ _ (sub_ne_zero.mpr hv)
    · rw [ite_eq_right hu, mul_zero, add_zero, mul_div_cancel₀ _ (sub_ne_zero.mpr hu)]
  let mask (b : β) := diagonal (fun i : κ => if y i = b then (1 : K) else 0)
  let part (b : β) := mask b * (U * diagonal (c b ∘ x) + V * diagonal (d b ∘ x))
  have parts : defect N (F ∘ x) (F ∘ y) = ∑ b, part b := by
    ext i j
    rw [Matrix.sum_apply, Fintype.sum_eq_single (y i)]
    · simp only [part, mask, diagonal_mul, ite_true, one_mul, Matrix.add_apply,
        mul_diagonal, U, V, defect_apply, Function.comp_apply, mul_assoc, ← mul_add, splitDiff]
    · intro b hb
      simp only [part, mask, diagonal_mul, ite_eq_right (Ne.symm hb), zero_mul]
  rw [parts]
  apply rank_sum_bound Finset.univ part
  intro b
  exact (rank_mul_le_right ..).trans ((rank_sum_two ..).trans
    (Nat.add_le_add (rank_mul_le_left ..) (rank_mul_le_left ..)))

/-- In particular an injective scalar reading suffices on its own. -/
theorem relabel_rank [Fintype α] (N : Matrix κ ι K)
    (x : ι → α) (y : κ → α) (σ F : α → K) (hσ : Function.Injective σ) :
    (defect N (F ∘ x) (F ∘ y)).rank ≤
      Fintype.card α * (defect N (σ ∘ x) (σ ∘ y)).rank := by
  have h := decode_rank N x y σ (fun _ => 0) F (fun _ _ e _ => congrArg F (hσ e))
  have z : defect N (fun _ => 0) (fun _ => 0) = 0 := by ext; simp [defect_apply]
  simpa only [Function.comp_def, z, rank_zero, add_zero] using h

/-- The space of ordered five-tuples of distinct letters. -/
abbrev Five (α : Type*) := {f : Slot → α // Function.Injective f}

def reading (σ : α → K) (j : Slot) (f : Five α) : K := ratio (σ ∘ f.val) j

/-- This applies to each original diagonal as well as all inverse coefficients.
The constant is independent of both dimensions and of the matrix. -/
theorem five_rank [Fintype α] (N : Matrix κ ι K)
    (x : ι → Five α) (y : κ → Five α) {σ : α → K} (hs : Separates σ) (F : Five α → K) :
    (defect N (F ∘ x) (F ∘ y)).rank ≤ Nat.card (Five α) *
      ((defect N (reading σ 3 ∘ x) (reading σ 3 ∘ y)).rank +
       (defect N (reading σ 4 ∘ x) (reading σ 4 ∘ y)).rank) := by
  classical
  rw [Nat.card_eq_fintype_card]
  apply decode_rank
  intro a b h₃ h₄
  exact congrArg F (Subtype.ext (hs a.val b.val a.property b.property (Prod.ext h₃ h₄)))

end Rank

#print axioms decode_rank
#print axioms relabel_rank
#print axioms five_rank

/-! ## The passage from a monomial approximation to a matching -/

def monomial (π : κ ≃ ι) (w : κ → K) : Matrix κ ι K :=
  Matrix.of fun i j => if π i = j then w i else 0

theorem monomial_rank (π : κ ≃ ι) (w : κ → K) (hw : ∀ i, w i ≠ 0)
    (a : ι → α) (b : κ → α) {σ : α → K} (hσ : Function.Injective σ) :
    (defect (monomial π w) (σ ∘ a) (σ ∘ b)).rank =
      Nat.card {i // b i ≠ a (π i)} := by
  classical
  let d (i : κ) := w i * (σ (a (π i)) - σ (b i))
  have e : (defect (monomial π w) (σ ∘ a) (σ ∘ b)).submatrix (Equiv.refl κ) π =
      diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [defect_apply, monomial, d]
    · simp [defect_apply, monomial, hij]
  rw [← rank_submatrix _ (Equiv.refl κ) π, e, rank_diagonal, Nat.card_eq_fintype_card]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro i
  simp [d, hw, sub_eq_zero, hσ.eq_iff, ne_comm]

theorem change_matrix (P M : Matrix κ ι K) (x : ι → K) (y : κ → K) :
    (defect M x y).rank ≤ (defect P x y).rank + 2 * (P - M).rank := by
  have e : defect M x y = defect P x y +
      (diagonal y * (P - M) + (P - M) * diagonal (-x)) := by
    ext i j
    simp only [defect_apply, Matrix.add_apply, diagonal_mul, mul_diagonal,
      Matrix.sub_apply, Pi.neg_apply]
    ring
  rw [e, two_mul]
  exact (rank_sum_two ..).trans (Nat.add_le_add_left
    ((rank_sum_two ..).trans (Nat.add_le_add (rank_mul_le_right ..) (rank_mul_le_left ..))) _)

/-- Pointwise matching bound on a chosen minor. Neither the minor nor the row weights
need to be chosen using the particular lists of symbols. -/
theorem matching_bound {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (N : Matrix κ ι K) (r : I → κ) (c : J → ι) (π : I ≃ J)
    (w : I → K) (hw : ∀ i, w i ≠ 0) (a : ι → α) (b : κ → α)
    {σ : α → K} (hσ : Function.Injective σ) :
    Nat.card {i // b (r i) ≠ a (c (π i))} ≤
      (defect N (σ ∘ a) (σ ∘ b)).rank + 2 * (N.submatrix r c - monomial π w).rank := by
  have minor : defect (N.submatrix r c) (σ ∘ (a ∘ c)) (σ ∘ (b ∘ r)) =
      (defect N (σ ∘ a) (σ ∘ b)).submatrix r c := by
    ext i j
    simp only [Matrix.submatrix_apply, defect_apply, Function.comp_apply]
  have t := change_matrix (N.submatrix r c) (monomial π w) (σ ∘ (a ∘ c)) (σ ∘ (b ∘ r))
  rw [monomial_rank π w hw _ _ hσ, minor] at t
  exact t.trans (Nat.add_le_add_right (rank_submatrix_le ..) _)

#print axioms monomial_rank
#print axioms change_matrix
#print axioms matching_bound

end Capacity
