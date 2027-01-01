import Cyclic

/-! A bound on the number of W words compatible with an observation.
The hidden first label need not be fixed, even within one fibre. -/

noncomputable section
namespace ZCorner.Game
open Fintype
open scoped Classical
variable (G : Game)

def interferes (x : G.Input₁) (y : G.Input₂) : ZMod 3 × G.Cyclic :=
  ((if G.good x.2.1 y.1 then 2 else if x.1.2.2.1 then 1 else 0),
    (G.size (G.base y.1).1 : G.Cyclic) * x.1.2.2.2 y.2.1)

/-- The last two coordinates really give this observation once payloads
are subtracted at fixed second input. -/
theorem subtract (x : G.Input₁) (y : G.Input₂) :
    (G.out₂ x y).2.2.2.2 - y.2.2.2 = G.interferes x y := by
  apply Prod.ext
  · exact add_sub_cancel_left _ _
  · exact add_sub_cancel_left _ _

theorem bad_iff (x : G.Input₁) (y : G.Input₂) :
    (G.interferes x y).1 ≠ 2 ↔ ¬G.good x.2.1 y.1 := by
  unfold interferes
  by_cases h : G.good x.2.1 y.1
  · simp [h]
  · cases e : x.1.2.2.1 <;> simp [h] <;> decide

def width (h : ZMod 3) : ℕ := if h = 2 then 2 else 1

def packBit (h : ZMod 3) (b : Bool) : Fin (width h) :=
  ⟨if h = 2 ∧ b then 1 else 0, by
    unfold width
    split <;> split <;> simp_all⟩

theorem recover_bit (x z : G.Input₁) (y : G.Input₂) (h : ZMod 3)
    (hx : (G.interferes x y).1 = h) (hz : (G.interferes z y).1 = h)
    (eq : packBit h x.1.2.2.1 = packBit h z.1.2.2.1) :
    x.1.2.2.1 = z.1.2.2.1 := by
  by_cases hh : h = 2
  · have := congrArg Fin.val eq
    cases ex : x.1.2.2.1 <;> cases ez : z.1.2.2.1 <;>
      simp [packBit, hh, ex, ez] at *
  · have bx := (G.bad_iff x y).mp (hx ▸ hh)
    have bz := (G.bad_iff z y).mp (hz ▸ hh)
    have he := hx.trans hz.symm
    cases ex : x.1.2.2.1 <;> cases ez : z.1.2.2.1 <;>
      simp [interferes, bx, bz, ex, ez] at he ⊢

abbrev Record (y : G.Input₂) (h : ZMod 3) :=
  Fin (width h) × (Fin 15 → G.Cyclic) × Fin (G.size (G.base y.1).1)

def pack (y : G.Input₂) (h : ZMod 3) (w : G.Aux) : G.Record y h :=
  (packBit h w.1, fun j => w.2 (y.2.1.succAbove j),
    (G.splitSymbol (G.base y.1).1 (w.2 y.2.1)).2)

theorem recover (y : G.Input₂) (c : ZMod 3 × G.Cyclic) (x z : G.Input₁)
    (hx : G.interferes x y = c) (hz : G.interferes z y = c)
    (eq : G.pack y c.1 x.1.2.2 = G.pack y c.1 z.1.2.2) : x.1.2.2 = z.1.2.2 := by
  have eb := congrArg Prod.fst eq
  have ew := congrArg Prod.snd eq
  refine Prod.ext (G.recover_bit x z y c.1 (congrArg Prod.fst hx)
    (congrArg Prod.fst hz) eb) ?_
  funext j
  by_cases hj : j = y.2.1
  · subst j
    apply (G.splitSymbol (G.base y.1).1).injective
    have eqw := congrArg Prod.snd ew
    refine Prod.ext ?_ eqw
    apply (G.same_interference _ _ _).mp
    exact congrArg Prod.snd (hx.trans hz.symm)
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hj
    exact congrFun (congrArg Prod.fst ew) i

variable {n : ℕ}

def compatible (y : Fin n → G.Input₂) (c : Fin n → ZMod 3 × G.Cyclic)
    (W : Fin n → G.Aux) : Prop :=
  ∀ i, ∃ x : G.Input₁, x.1.2.2 = W i ∧ G.interferes x (y i) = c i

theorem compatible_count (y : Fin n → G.Input₂) (c : Fin n → ZMod 3 × G.Cyclic)
    (S : Finset (Fin n → G.Aux)) (hs : ∀ W ∈ S, G.compatible y c W) :
    S.card ≤ ∏ i, card (G.Record (y i) (c i).1) := by
  let f : (Fin n → G.Aux) → ((i : Fin n) → G.Record (y i) (c i).1) :=
    fun W i => G.pack (y i) (c i).1 (W i)
  have hi : Set.InjOn f ↑S := by
    intro W hw V hv h
    funext i
    obtain ⟨x,hx,cx⟩ := hs W hw i
    obtain ⟨z,hz,cz⟩ := hs V hv i
    rw [← hx, ← hz]
    apply G.recover (y i) (c i) x z cx cz
    rw [hx,hz]
    exact congrFun h i
  simpa only [Finset.card_univ, Fintype.card_pi] using
    Finset.card_le_card_of_injOn (t := Finset.univ) f (fun _ _ => Finset.mem_univ _) hi

theorem record_count (y : G.Input₂) (h : ZMod 3) : card (G.Record y h) =
    width h * (G.modulus^15 * G.size (G.base y.1).1) := by
  simp only [Record, Cyclic, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

theorem record_pos (y : G.Input₂) (h : ZMod 3) : 0 < card (G.Record y h) := by
  rw [record_count]
  have hw : 0 < width h := by unfold width; split <;> decide
  have hm : 0 < G.modulus := Nat.pos_of_ne_zero (NeZero.ne _)
  have := G.size_pos (G.base y.1).1
  positivity

theorem record_bits (y : G.Input₂) (h : ZMod 3) : bits (card (G.Record y h)) =
    (1 + 16 * bits G.modulus) - bits (G.M+1) +
    G.bonus * (if G.reward (G.base y.1).1 then (1:ℝ) else 0) -
    (if h ≠ 2 then (1:ℝ) else 0) := by
  have hw : 0 < width h := by unfold width; split <;> decide
  have hm : 0 < G.modulus := Nat.pos_of_ne_zero (NeZero.ne _)
  have hs := G.size_pos (G.base y.1).1
  rw [record_count, bits_mul hw (by positivity), bits_mul (by positivity) hs, bits_pow]
  unfold modulus size bonus width
  rw [bits_mul G.m_pos (Nat.succ_pos _)]
  cases hr : G.reward (G.base y.1).1 <;> by_cases he : h = 2 <;>
    simp [he, bits_one, bits_two] <;> ring

/-- At fixed second input and observation, the log support of W loses a
bit at every bad time. No independence of the labels and W is required. -/
theorem fibre_bits (y : Fin n → G.Input₂) (c : Fin n → ZMod 3 × G.Cyclic)
    (S : Finset (Fin n → G.Aux)) (hne : S.Nonempty)
    (hs : ∀ W ∈ S, G.compatible y c W) :
    bits S.card ≤ n * (1 + 16 * bits G.modulus) -
      (n * bits (G.M+1) - G.bonus *
        (Finset.univ.filter fun i => G.reward (G.base (y i).1).1 = true).card) -
      (Finset.univ.filter fun i => (c i).1 ≠ 2).card := by
  refine (bits_mono (Finset.card_pos.mpr hne) (G.compatible_count y c S hs)).trans ?_
  rw [bits_prod _ (fun i => G.record_pos _ _)]
  simp only [G.record_bits, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum, Finset.sum_boole]
  exact le_of_eq (by ring)

end ZCorner.Game
