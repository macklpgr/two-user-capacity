import RandomBooks
import Converse

/-! Achievability at the mean log weight. The two books are chosen
simultaneously and work at every sufficiently large padded length. -/
noncomputable section
namespace ZCorner
open Finset Fintype Filter Topology Trials
open scoped Classical BigOperators

def countWords (r : ℝ) (k : ℕ) := ⌈Real.exp (k*r)⌉₊
theorem words_pos (r : ℝ) (k : ℕ) : 0 < countWords r k := Nat.ceil_pos.mpr (Real.exp_pos _)

namespace Link
variable {A B O : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (L : Link A B O)

set_option maxHeartbeats 800000 in
theorem small_miss {r t ε : ℝ} (hr : r < t) (ht : t < L.mean) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (I : Type) [Fintype I] [Nonempty I],
      Fintype.card I = countWords r k → ∀ i : I,
      (𝔼 book : I → Fin k → A,
        𝔼 b : Fin k → B, L.miss t book i b) ≤ ε := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (r-t)).le
    (Real.exp_lt_one_iff.mpr (sub_neg.mpr hr))
  refine ((weak_law L.score ht (half_pos he)).and
    (lim.eventually_lt_const (half_pos he))).mono ?_
  rintro k ⟨hl,hu⟩ I finI liveI hlw i
  refine (L.packing t i).trans ?_
  conv_rhs => rw [← add_halves ε]
  refine add_le_add hl.le (le_trans ?_ hu.le)
  rw [hlw, ← Real.exp_natCast_mul, mul_sub, Real.exp_sub]
  apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
  unfold countWords
  linarith only [Nat.ceil_lt_add_one (Real.exp_pos ((k : ℝ)*r)).le]

end Link

variable {A B X Y I J : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem two_books (L : Link A B X) (R : Link B A Y) {k : ℕ} {t u ε : ℝ}
    (ha : ∀ i : I, (𝔼 a : I → Fin k → A, 𝔼 b, L.miss t a i b) ≤ ε)
    (hb : ∀ j : J, (𝔼 b : J → Fin k → B, 𝔼 a, R.miss u b j a) ≤ ε) :
    ∃ (a : I → Fin k → A) (b : J → Fin k → B),
      (𝔼 p : I × J, (L.miss t a p.1 (b p.2) + R.miss u b p.2 (a p.1))) ≤ ε + ε := by
  let risk := fun (a : I → Fin k → A) (b : J → Fin k → B) (p : I × J) =>
    L.miss t a p.1 (b p.2) + R.miss u b p.2 (a p.1)
  have h : (𝔼 a, 𝔼 b, 𝔼 p, risk a b p) ≤ ε + ε := by
    simp_rw [expect_comm univ univ (fun b p => risk _ b p)]
    rw [expect_comm]
    apply expect_le univ_nonempty
    rintro ⟨i,j⟩ _
    simp only [risk, expect_add_distrib]
    apply add_le_add
    · simp_rw [entry j (L.miss t _ i)]
      exact ha i
    · rw [expect_comm]
      simp_rw [entry i (R.miss u _ j)]
      exact hb j
  obtain ⟨a,_,h'⟩ := exists_le_of_expect_le univ_nonempty h
  obtain ⟨b,_,h''⟩ := exists_le_of_expect_le univ_nonempty h'
  exact ⟨a,b,h''⟩

namespace Channel
variable {T : Channel} {n m : ℕ}

theorem Scheme.error_mean (C : T.Scheme n) :
    C.error = 𝔼 p, C.pointError p := by
  have := C.ni
  have := C.nj
  have h (p : C.I × C.J) : C.pointError p = 1 - if C.ok p then (1:ℝ) else 0 := by
    unfold Scheme.pointError
    split <;> norm_num
  simp only [h, expect_sub_distrib, Fintype.expect_const]
  simp only [Fintype.expect_eq_sum_div_card,
    sum_boole, Fintype.card_prod, Nat.cast_mul, Scheme.error, Scheme.success]

/-- Each letter of the enlarged channel is a whole input block. -/
structure Design (T : Channel) (n : ℕ) (A B : Type) [Fintype A] [Fintype B] where
  a : A → Fin n → T.A
  b : B → Fin n → T.B
  left : Link A B (Fin n → T.X)
  right : Link B A (Fin n → T.Y)
  first : ∀ x y, left.out x y = fun i => T.f (a x i)
  second : ∀ y x, right.out y x = fun i => T.g (a x i) (b y i)

namespace Design
variable (D : T.Design n A B)

def outer (hn : 0 < n) (t u : ℝ) (a : I → Fin (m/n) → A)
    (b : J → Fin (m/n) → B) : T.Scheme m where
  I := I
  J := J
  ni := inferInstance
  nj := inferInstance
  a := fun i => copyBlocks D.a (D.a Classical.ofNonempty ⟨0,hn⟩) (a i)
  b := fun j => copyBlocks D.b (D.b Classical.ofNonempty ⟨0,hn⟩) (b j)
  d := fun z => D.left.read t a (block z)
  e := fun z => D.right.read u b (block z)

theorem outer_error (hn : 0 < n) (t u : ℝ) (a : I → Fin (m/n) → A)
    (b : J → Fin (m/n) → B) :
    (D.outer hn t u a b).error ≤
      𝔼 p : I × J, (D.left.miss t a p.1 (b p.2) + D.right.miss u b p.2 (a p.1)) := by
  rw [Scheme.error_mean]
  let C := D.outer hn t u a b
  apply expect_le_expect
  rintro ⟨i,j⟩ _
  have h₁ : block (n := n) (fun z => T.f (C.a i z)) = D.left.output (a i) (b j) := by
    funext l q
    simp only [C, outer, block, copied, Link.output, D.first]
  have h₂ : block (n := n) (fun z => T.g (C.a i z) (C.b j z)) =
      D.right.output (b j) (a i) := by
    funext l q
    simp only [C, outer, block, copied, Link.output, D.second]
  have ok : C.ok (i,j) ↔ D.left.read t a (D.left.output (a i) (b j)) = i ∧
      D.right.read u b (D.right.output (b j) (a i)) = j := by
    rw [← h₁, ← h₂]
    rfl
  change C.pointError (i,j) ≤ D.left.miss t a i (b j) + D.right.miss u b j (a i)
  simp only [Scheme.pointError, ok, Link.miss]
  have union (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] :
      (if P ∧ Q then (0:ℝ) else 1) ≤ (if P then 0 else 1) + if Q then 0 else 1 := by
    by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]
  exact union _ _

theorem length_grows (hn : 0 < n) : Tendsto (fun m : ℕ => m/n) atTop atTop := by
  refine tendsto_atTop.2 fun k => (eventually_ge_atTop (k*n)).mono ?_
  exact fun _ hm => (Nat.le_div_iff_mul_le hn).mpr hm

theorem rate_room (hn : 0 < n) {μ ε : ℝ} (he : 0 < ε) :
    ∃ r t : ℝ, r < t ∧ t < μ ∧ ∀ᶠ m : ℕ in atTop,
       μ / Real.log 2 / n - ε < bits (countWords r (m/n)) / m := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let r := μ - ε/2 * n * Real.log 2
  have h : r < μ := sub_lt_self _ (by positivity)
  obtain ⟨t,ht,hu⟩ := exists_between h
  refine ⟨r,t,ht,hu,?_⟩
  have rem : Tendsto (fun m : ℕ => (m%n : ℕ) / (m:ℝ)) atTop (𝓝 0) :=
    tendsto_mod_div_atTop_nhds_zero_nat hn
  have lim := ((tendsto_const_nhds (x := (1:ℝ))).sub rem).mul_const (r / Real.log 2 / n)
  rw [sub_zero,one_mul] at lim
  have gap : μ / Real.log 2 / n - ε < r / Real.log 2 / n := by
    unfold r
    rw [sub_div, sub_div, mul_div_cancel_right₀ _ hl.ne',
      mul_div_cancel_right₀ _ (by positivity)]
    linarith
  refine ((eventually_gt_atTop 0).and (lim.eventually_const_lt gap)).mono ?_
  rintro m ⟨hm,hclose⟩
  have eq : (n : ℝ) * (m / n : ℕ) + (m % n : ℕ) = m := by
    exact_mod_cast Nat.div_add_mod m n
  have el : (m/n : ℕ) * r ≤ Real.log (countWords r (m/n)) :=
    (Real.exp_le_exp.mp (by
      rw [Real.exp_log (Nat.cast_pos.mpr (words_pos r (m/n)))]
      exact Nat.le_ceil _))
  refine hclose.trans_le ?_
  calc
    _ = (m/n : ℕ) * r / Real.log 2 / m := by
      field_simp
      nlinarith only [congrArg (fun x => x*r) eq]
    _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right el hl.le) (Nat.cast_nonneg _)

set_option maxHeartbeats 800000 in
theorem achievable (hn : 0 < n) :
    T.Average (D.left.mean / Real.log 2 / n) (D.right.mean / Real.log 2 / n) := by
  intro ε he
  obtain ⟨r,t,hr,ht,h₁⟩ := rate_room hn (μ := D.left.mean) he
  obtain ⟨s,u,hs,hu,h₂⟩ := rate_room hn (μ := D.right.mean) he
  have hp : 0 < ε/3 := by positivity
  have ha := (length_grows hn).eventually (D.left.small_miss hr ht hp)
  have hb := (length_grows hn).eventually (D.right.small_miss hs hu hp)
  refine (h₁.and (h₂.and (ha.and hb))).mono ?_
  rintro m ⟨h₁',h₂',ha',hb'⟩
  obtain ⟨l,el⟩ : ∃ l, l = countWords r (m/n) := ⟨_,rfl⟩
  obtain ⟨v,ev⟩ : ∃ v, v = countWords s (m/n) := ⟨_,rfl⟩
  have : NeZero l := ⟨(el.trans_gt (words_pos _ _)).ne'⟩
  have : NeZero v := ⟨(ev.trans_gt (words_pos _ _)).ne'⟩
  obtain ⟨a,b,h⟩ := two_books D.left D.right
    (ha' (Fin l) ((Fintype.card_fin l).trans el)) (hb' (Fin v) ((Fintype.card_fin v).trans ev))
  refine ⟨D.outer hn t u a b, ((D.outer_error hn t u a b).trans h).trans_lt (by linarith only [he]),
    ?_,?_⟩
  · rw [← el, ← Fintype.card_fin l] at h₁'
    exact h₁'
  · rw [← ev, ← Fintype.card_fin v] at h₂'
    exact h₂'

end Design
end Channel
end ZCorner
#print axioms ZCorner.Channel.Design.achievable
