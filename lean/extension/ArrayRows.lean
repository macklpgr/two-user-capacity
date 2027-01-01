import FromArrays

/-! The unmatched-coordinate charge in the loss of Proposition 5. -/
noncomputable section
namespace ZCorner.Game
open FiniteLaw Fintype
open scoped Classical BigOperators
variable {G : Game} {n : ℕ} (C : G.channel.Scheme n)

theorem j_nonneg : 0 ≤ jLoss C := by
  have := C.ni
  have := C.nj
  have h (j : C.J) : entropy (xv C) ≤ entropy (z C j) + G.ell n := by
    let v := vWord (G := G) C.a
    have hd : Determines (pair v (z C j)) (xv C) := by
      intro i l e
      have hv : v i = v l := congrArg Prod.fst e
      have hz : z C j i = z C j l := congrArg Prod.snd e
      have hr := (paired C j i l).mp hz
      funext t
      refine Prod.ext (funext fun g => ?_) (congrFun hv t)
      have he := congrFun hr (true,t,g)
      change (xv C i t).1 g + diag C j (true,t,g) * v i t g =
        (xv C l t).1 g + diag C j (true,t,g) * v l t g at he
      rw [hv] at he
      exact add_right_cancel he
    have he : bits (card (Fin n → G.Vec)) = G.ell n := by
      simp only [Vec,card_fun,card_fin,bits_pow,ell]
    rw [← he]
    exact increment hd
  have hu := Finset.le_expect Finset.univ_nonempty (fun j _ => h j)
  rw [Finset.expect_add_distrib,Fintype.expect_const] at hu
  unfold jLoss
  linarith

theorem zb_delta : card (G.Slot n) * bits (card G.K) - entropy (zb C) ≤ delta C := by
  have := C.ni
  have := C.nj
  let t := fun p k => (received C p k).1
  have hd : Determines (pair t (zb C)) (exposed C) := by
    intro p q he
    have ht : t p = t q := congrArg Prod.fst he
    have hz : zb C p = zb C q := congrArg Prod.snd he
    funext k
    exact Prod.ext (congrFun ht k) (funext fun g => congrFun hz (k,g))
  have hc : card (Fin n → Tags G.d × G.Vec) =
      card (Fin n → Tags G.d) * card G.K ^ card (G.Slot n) := by
    simp only [Vec,Slot,card_fun,card_prod,card_fin]
    rw [mul_pow, ← pow_mul, mul_comm G.d n]
  have hb : 0 ≤ badTimes C :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _
  unfold delta frontLoss
  rw [hc,bits_mul (by positivity) (by positivity),bits_pow]
  linarith only [increment hd,j_nonneg C,hb]

/-- The uncovered coordinates may depend on the auxiliary first seed.
Only its information about U and Y is charged. -/
theorem unmatched_delta [Nonempty G.Catalogue] {X : Type} (ξ : C.I → X)
    (off : C.I → Finset (G.Slot n)) (h : Determines ξ off) :
    missing off * (bits (card G.K) - bits (card G.Catalogue)) ≤
      delta C + (entropy ξ - given ξ (pair (highU C) (highY C))) +
        given (restricted off (highU C) (highY C)) ξ := by
  exact (unmatched C ξ off h).trans (add_le_add (add_le_add (zb_delta C) le_rfl) le_rfl)

end ZCorner.Game
#print axioms ZCorner.Game.unmatched_delta
