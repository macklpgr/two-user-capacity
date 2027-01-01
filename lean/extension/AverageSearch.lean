import AverageFormula

/-! A finite integer certificate for the strict lower cut. No bound on
the size of a possibly erroneous code is needed. -/
namespace ZCorner.Channel
open Fintype

def hits (T : Channel) {n i j : ℕ} (a : Fin i → Fin n → T.A) (b : Fin j → Fin n → T.B)
    (d : (Fin n → T.X) → Fin i) (e : (Fin n → T.Y) → Fin j) : ℕ :=
  (Finset.univ.filter fun p : Fin i × Fin j =>
    d (fun t => T.f (a p.1 t)) = p.1 ∧ e (fun t => T.g (a p.1 t) (b p.2 t)) = p.2).card

abbrev AvgTables (T : Channel) (n i j p q : ℕ) : Prop :=
  ∃ (a : Fin i → Fin n → T.A) (b : Fin j → Fin n → T.B)
    (d : (Fin n → T.X) → Fin i) (e : (Fin n → T.Y) → Fin j),
    2^((p*n + 2*q)*(i*j)) < (i*j)^(q*T.hits a b d e)

instance (T : Channel) (n i j p q : ℕ) : Decidable (T.AvgTables n i j p q) := by
  unfold AvgTables
  infer_instance

def avgSearch (T : Channel) (n i j p q : ℕ) : Bool :=
  decide (0 < n ∧ 0 < i ∧ 0 < j ∧ T.AvgTables n i j p q)

variable {T : Channel} {n i j p q : ℕ}

theorem Scheme.reindex_hits (C : T.Scheme n) :
    ∃ (a : Fin (card C.I) → Fin n → T.A) (b : Fin (card C.J) → Fin n → T.B)
      (d : (Fin n → T.X) → Fin (card C.I)) (e : (Fin n → T.Y) → Fin (card C.J)),
      T.hits a b d e = C.success.card := by
  let u := Fintype.equivFin C.I
  let v := Fintype.equivFin C.J
  refine ⟨C.a ∘ u.symm, C.b ∘ v.symm, u ∘ C.d, v ∘ C.e, ?_⟩
  symm
  apply Finset.card_equiv (u.prodCongr v)
  rintro ⟨x,y⟩
  simp [Scheme.success, Scheme.ok, Equiv.prodCongr_apply]

theorem Scheme.threshold (C : T.Scheme n) (p : ℕ) (hq : 0 < q) :
    n * ((p:ℝ) / q) + 2 < (1-C.error) * bits (card C.I * card C.J) ↔
      2^((p*n + 2*q)*(card C.I * card C.J)) <
        (card C.I * card C.J)^(q*C.success.card) := by
  have hi := card_pos_iff.mpr C.ni
  have hj := card_pos_iff.mpr C.nj
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  conv_rhs => rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [Scheme.error, sub_sub_cancel]
  unfold bits
  push_cast
  field_simp

theorem avgSearch_spec (T : Channel) (hq : 0 < q) :
    T.avgSearch n i j p q = true ↔ 0 < n ∧ ∃ C : T.Scheme n,
      card C.I = i ∧ card C.J = j ∧
      n * ((p:ℝ) / q) + 2 < (1-C.error) * bits (card C.I * card C.J) := by
  rw [avgSearch, decide_eq_true_eq]
  constructor
  · rintro ⟨hn,hi,hj,a,b,d,e,h⟩
    let C : T.Scheme n := {
      I := Fin i
      J := Fin j
      ni := ⟨⟨0,hi⟩⟩
      nj := ⟨⟨0,hj⟩⟩
      a := a
      b := b
      d := d
      e := e }
    refine ⟨hn,C,card_fin i,card_fin j,(C.threshold p hq).mpr ?_⟩
    have hh : C.success.card = T.hits a b d e := by
      unfold Scheme.success hits
      congr 1
      ext z
      simp only [Finset.mem_filter, Scheme.ok, C]
    rw [hh]
    simpa only [C, card_fin] using h
  · rintro ⟨hn,C,rfl,rfl,h⟩
    obtain ⟨a,b,d,e,hh⟩ := C.reindex_hits
    refine ⟨hn,card_pos_iff.mpr C.ni,card_pos_iff.mpr C.nj,a,b,d,e,?_⟩
    rw [hh]
    exact (C.threshold p hq).mp h

theorem avg_strict_lower_cut (ha : Nonempty T.A) (hb : Nonempty T.B)
    (p q : ℕ) (hq : 0 < q) :
    (p:ℝ) / q < T.capacityAvg ↔ ∃ n i j, T.avgSearch n i j p q = true := by
  rw [← not_le, ← block_iff ha hb]
  constructor
  · intro h
    unfold BlockBound at h
    push Not at h
    obtain ⟨n,hn,C,h⟩ := h
    exact ⟨n,_,_,(T.avgSearch_spec hq).mpr ⟨hn,C,rfl,rfl,h⟩⟩
  · rintro ⟨n,i,j,hs⟩ h
    obtain ⟨hn,C,_,_,hc⟩ := (T.avgSearch_spec hq).mp hs
    exact hc.not_ge (h n hn C)
end ZCorner.Channel
#print axioms ZCorner.Channel.avg_strict_lower_cut
