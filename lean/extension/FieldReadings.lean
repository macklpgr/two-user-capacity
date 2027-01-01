import TwoReadings

noncomputable section
namespace ZCorner.Game
open FiniteLaw Fintype
open scoped Classical BigOperators

variable {G : Game} {n : ℕ} (C : G.channel.Scheme n)
abbrev Index (G : Game) (n : ℕ) := Bool × Fin n × Fin G.d

def tab (j : C.J) (t : Fin n) := (show G.Input₂ from C.b j t).1
def tags (j : C.J) (s : G.Index n) :=
  let r := (G.base (tab C j s.2.1)).2
  if s.1 then r.1 s.2.2 else r.2 s.2.2
def diag (j : C.J) (s : G.Index n) :=
  if s.1 then G.a (tab C j s.2.1) s.2.2 else G.b (tab C j s.2.1) s.2.2

def raw (i : C.I) (s : G.Index n) : G.K × G.K :=
  let a := (show G.Input₁ from C.a i s.2.1)
  if s.1 then (a.1.1 s.2.2,a.1.2.1 s.2.2) else (a.2.2.1 s.2.2,a.2.2.2 s.2.2)
def reading (j : C.J) (i : C.I) (s : G.Index n) :=
  (raw C i s).1 + diag C j s * (raw C i s).2

theorem tag_read (hL : 0 < G.L) (hs : Function.Injective G.sigma)
    (j l : C.J) (s : G.Index n) (h : diag C j s = diag C l s) :
    tags C j s = tags C l s := by
  rcases s with ⟨b,t,g⟩
  cases b
  · change G.b (tab C j t) g = G.b (tab C l t) g at h
    have hh := congrArg Prod.snd (hs h)
    obtain ⟨k,hk⟩ : ∃ k, G.L = k+1 := ⟨G.L-1,by omega⟩
    have mem : (FreeGroup.of g)⁻¹ ∈ ball G.d G.L := by
      rw [hk]
      exact Or.inr ⟨(1,(g,false)),⟨empty_mem _ _,Set.mem_univ _⟩,by simp [extend]⟩
    let u : Word G.d G.L := ⟨_,mem⟩
    have e : shift u g = centre G.d (G.L+1) := Subtype.ext (inv_mul_cancel _)
    have ht : tab C j t (shift u g) = tab C l t (shift u g) := congrFun hh u
    rw [e] at ht
    exact congrArg (fun a => a.2.2 g) ht
  · change G.a (tab C j t) g = G.a (tab C l t) g at h
    have hh := congrArg Prod.snd (hs h)
    have ht := congrFun hh (centre G.d G.L)
    exact congrArg (fun a => a.2.1 g) ht

theorem paired (j : C.J) (i l : C.I) :
    z C j i = z C j l ↔ reading C j i = reading C j l := by
  let p := fun t => (show G.Input₂ from C.b j t).2.2.1
  have e (a : C.I) (t : Fin n) :
      z C j a t = ((fun g => reading C j a (false,t,g)),
        p t + fun g => reading C j a (true,t,g)) := rfl
  constructor
  · intro h
    funext s
    rcases s with ⟨b,t,g⟩
    have hh := congrFun h t
    rw [e,e,Prod.mk.injEq] at hh
    cases b
    · exact congrFun hh.1 g
    · exact congrFun (add_left_cancel hh.2) g
  · intro h
    funext t
    rw [e,e,h]

theorem raw_z (j : C.J) : Determines (raw C) (z C j) := by
  intro i l h
  apply (paired C j i l).mpr
  unfold reading
  rw [h]

theorem solve_pair {K : Type} [Field K] {a b : K} (h : a ≠ b) (x y : K × K)
    (h₁ : x.1 + a*x.2 = y.1 + a*y.2) (h₂ : x.1 + b*x.2 = y.1 + b*y.2) : x = y := by
  have e : (a-b)*(x.2-y.2) = 0 := by
    calc
      _ = (x.1+a*x.2 - (y.1+a*y.2)) - (x.1+b*x.2 - (y.1+b*y.2)) := by ring
      _ = 0 := by rw [h₁,h₂]; ring
  have h' := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr h))
  rw [h'] at h₁
  exact Prod.ext (add_right_cancel h₁) h'

theorem two_fields (hL : 0 < G.L) (hs : Function.Injective G.sigma) :
    entropy (raw C) ≤ 2 * (𝔼 j, entropy (z C j)) +
      4 * bits (card G.K) * (card (G.Index n) * bits 8 - entropy (tags C)) := by
  have := C.ni
  have := C.nj
  have he (j) : entropy (z C j) = entropy (reading C j) := entropy_eq (paired C j)
  simp only [he]
  apply two_readings
  · intro j s i l e
    exact congrArg (fun p : G.K × G.K => p.1 + diag C j s * p.2) e
  · intro s j l h i q e
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    exact solve_pair (fun eq => h (tag_read C hL hs j l s eq)) _ _ h₁ h₂

theorem tag_loss : card (G.Index n) * bits 8 - entropy (tags C) ≤ outputLoss C := by
  have := C.ni
  have := C.nj
  let r := fun p t => (received C p t).2
  have h : Determines (pair r (fun p : C.J × C.I => tags C p.1)) (received C) := by
    intro p q he
    have hr : r p = r q := congrArg Prod.fst he
    have ht : tags C p.1 = tags C q.1 := congrArg Prod.snd he
    funext t
    exact Prod.ext (Prod.ext (funext fun g => congrFun ht (true,t,g))
      (funext fun g => congrFun ht (false,t,g))) (congrFun hr t)
  have hi := increment h
  rw [fst_entropy] at hi
  have hc : card (Fin n → G.Output₂) = 8^(card (G.Index n)) *
      card (Fin n → Fin 16 × G.Vec × G.Vec × ZMod 3 × G.Cyclic) := by
    simp only [Output₂,Index,Tags,card_fun,card_prod,card_fin,card_bool]
    rw [mul_pow,← pow_add,← pow_mul]
    ring_nf
  unfold outputLoss
  rw [hc,bits_mul (by positivity) (by positivity),bits_pow]
  linarith only [hi]
end ZCorner.Game
