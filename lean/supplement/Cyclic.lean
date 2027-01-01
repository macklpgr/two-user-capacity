import Cut

/-! Exact cyclic fibres for the selector in Section 5. -/

noncomputable section
namespace ZCorner.Game
open Fintype
variable (G : Game)

def rest (l : G.Λ) := if G.reward l then G.M else G.M + 1

theorem rest_pos (l : G.Λ) : 0 < G.rest l := by
  unfold rest
  split
  · exact G.m_pos
  · exact Nat.succ_pos _

theorem factor (l : G.Λ) : G.size l * G.rest l = G.modulus := by
  unfold size rest modulus
  split
  · exact Nat.mul_comm _ _
  · rfl

/-- Remainder and quotient in the radix equal to the interference image size. -/
def splitSymbol (l : G.Λ) : G.Cyclic ≃ Fin (G.rest l) × Fin (G.size l) where
  toFun x := (⟨x.val % G.rest l, Nat.mod_lt _ (G.rest_pos l)⟩,
    ⟨x.val / G.rest l, (Nat.div_lt_iff_lt_mul (G.rest_pos l)).mpr
      (by rw [G.factor]; exact x.val_lt)⟩)
  invFun p := ((p.1.val + G.rest l * p.2.val : ℕ) : G.Cyclic)
  left_inv x := by simp only [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv := by
    rintro ⟨a,b⟩
    have ha := a.isLt
    have hb := b.isLt
    have bound : a.val + G.rest l * b.val < G.modulus := by
      rw [← G.factor l, Nat.mul_comm (G.size l)]
      have aux := Nat.mul_le_mul_left (G.rest l) hb
      rw [Nat.mul_succ] at aux
      omega
    apply Prod.ext <;> apply Fin.ext <;>
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt bound, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (G.rest_pos l),
        Nat.div_eq_of_lt ha, zero_add]

theorem same_interference (l : G.Λ) (x y : G.Cyclic) :
    (G.size l : G.Cyclic) * x = (G.size l : G.Cyclic) * y ↔
      (G.splitSymbol l x).1 = (G.splitSymbol l y).1 := by
  have eq : ((G.size l : G.Cyclic) * x = (G.size l : G.Cyclic) * y) ↔
      G.size l * x.val ≡ G.size l * y.val [MOD G.modulus] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [eq]
  constructor
  · intro hm
    apply Fin.ext
    apply Nat.ModEq.mul_left_cancel' (G.size_pos l).ne'
    rw [G.factor]
    exact hm
  · intro hs
    have m : x.val ≡ y.val [MOD G.rest l] := congrArg Fin.val hs
    simpa only [G.factor] using m.mul_left' (G.size l)

def cyclicFibre (l : G.Λ) (z : G.Cyclic) :
    {x : G.Cyclic // (G.size l : G.Cyclic)*x = (G.size l : G.Cyclic)*z} ≃ Fin (G.size l) where
  toFun x := (G.splitSymbol l x.val).2
  invFun v := ⟨(G.splitSymbol l).symm ((G.splitSymbol l z).1,v), by
    rw [G.same_interference, Equiv.apply_symm_apply]⟩
  left_inv x := by
    apply Subtype.ext
    apply (G.splitSymbol l).injective
    simp only [Equiv.apply_symm_apply]
    exact Prod.ext ((G.same_interference l x.val z).mp x.property).symm rfl
  right_inv v := by simp only [Equiv.apply_symm_apply]

theorem cyclic_count (l : G.Λ) (z : G.Cyclic) :
    card {x : G.Cyclic // (G.size l : G.Cyclic)*x = (G.size l : G.Cyclic)*z} = G.size l := by
  rw [Fintype.card_congr (G.cyclicFibre l z), Fintype.card_fin]

end ZCorner.Game
