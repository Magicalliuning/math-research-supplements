import RealRows

/-!
# Galois field separation by rational traces

The two levels of the row, and the fact that it has mean zero, recover
the embedded real part even for fields without real embeddings.
-/

noncomputable section
open scoped Classical NumberField
open NumberField NumberField.Units
open RegulatorRelations RegulatorRelations.Permutations

namespace GaloisRegulators
variable (L K J : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
  [NumberField K] [Normal ℚ K] [NumberField J] [Normal ℚ J]
  (e : Contains L K) (d : Contains L J)

def weights (e : Contains L K) (g : L ≃ₐ[ℚ] L) : ℚ :=
  traceQ L K e (promote L g)

omit [NumberField L] [IsGalois ℚ L] in
theorem weights_one : weights L K e 1 = rank K :=
  trace_of_fixes L K e _ (fun _ _ => rfl)

omit [Normal ℚ K] in
theorem weights_sum : ∑ g, weights L K e g = 0 := by
  have hm := character_mean L K e
  have hm' : ∑ g, Permutations.character L K e (cc L * g) =
      (Fintype.card (L ≃ₐ[ℚ] L) : ℚ) :=
    (Equiv.sum_comp (Equiv.mulLeft (cc L)) (Permutations.character L K e)).trans hm
  have hf (g : L ≃ₐ[ℚ] L) : weights L K e g =
      (Permutations.character L K e g + Permutations.character L K e (cc L * g)) / 2 - 1 := by
    rw [weights, trace_count, ← promote_cc]
    rfl
  simp_rw [hf]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, hm, hm']
  simp

omit [NumberField L] [IsGalois ℚ L] in
theorem weights_iff (g : L ≃ₐ[ℚ] L) :
    weights L K e g = if g ∈ ((maximalRealPart K).comap L.val).fixingSubgroup
      then (rank K : ℚ) else -1 := by
  have hf : fixesReal L K (promote L g) ↔
      g ∈ ((maximalRealPart K).comap L.val).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x hx => Subtype.ext (h x hx), fun h x hx => congrArg Subtype.val (h x hx)⟩
  rw [weights, trace_formula, hf]

theorem weights_eq_of_real_eq (he : maximalRealPart K = maximalRealPart J) :
    weights L K e = weights L J d := by
  have hm (g : L ≃ₐ[ℚ] L) :
      ((rank J : ℚ) + 1) * (weights L K e g + 1) =
      ((rank K : ℚ) + 1) * (weights L J d g + 1) := by
    rw [weights_iff, weights_iff, he]
    split <;> ring
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (L ≃ₐ[ℚ] L)) = Finset.univ)
    (fun g _ => hm g)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, weights_sum, zero_add,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  have hr := mul_right_cancel₀ (show (Fintype.card (L ≃ₐ[ℚ] L) : ℚ) ≠ 0 by positivity) hs
  funext g
  rw [weights_iff, weights_iff, he, add_right_cancel hr]

theorem real_eq_of_weights_eq (he : weights L K e = weights L J d) :
    maximalRealPart K = maximalRealPart J := by
  have hg : ((maximalRealPart K).comap L.val).fixingSubgroup =
      ((maximalRealPart J).comap L.val).fixingSubgroup := by
    ext g
    have h := congrFun he g
    rw [weights_iff, weights_iff] at h
    have hK : (0 : ℚ) ≤ rank K := by positivity
    have hJ : (0 : ℚ) ≤ rank J := by positivity
    split_ifs at h <;> first | tauto | linarith
  have hc := congrArg IntermediateField.fixedField hg
  simp only [IsGalois.fixedField_fixingSubgroup] at hc
  ext x
  constructor
  · intro hx
    let y : L := ⟨x, e K.val.toRingHom ⟨x,hx.1⟩⟩
    have hy : y ∈ (maximalRealPart K).comap L.val := hx
    rw [hc] at hy
    exact hy
  · intro hx
    let y : L := ⟨x, d J.val.toRingHom ⟨x,hx.1⟩⟩
    have hy : y ∈ (maximalRealPart J).comap L.val := hx
    rw [← hc] at hy
    exact hy

theorem weights_zero_iff : weights L K e = 0 ↔ rank K = 0 := by
  constructor
  · intro h
    have hh := weights_one L K e
    rw [h, Pi.zero_apply] at hh
    exact_mod_cast hh.symm
  intro h
  have hn (g : L ≃ₐ[ℚ] L) : weights L K e g ≤ 0 := by
    rw [weights_iff, h]
    split <;> norm_num
  funext g
  by_contra hg
  have hlt : weights L K e g < 0 := lt_of_le_of_ne (hn g) hg
  have hs := Finset.sum_lt_sum (s := Finset.univ) (fun x _ => hn x)
    ⟨g, Finset.mem_univ _, hlt⟩
  simp [weights_sum] at hs

theorem two_weights (hK : 0 < rank K) (hJ : 0 < rank J)
    (hne : maximalRealPart K ≠ maximalRealPart J) {s t : ℚ}
    (h : ∀ g, s * weights L K e g + t * weights L J d g = 0) :
    s = 0 ∧ t = 0 := by
  have hp : 0 < weights L K e 1 := by rw [weights_one]; exact_mod_cast hK
  have hq : 0 < weights L J d 1 := by rw [weights_one]; exact_mod_cast hJ
  have hmin (E : IntermediateField ℚ ℂ) [NumberField E] [Normal ℚ E]
      (c : Contains L E) (hr : 0 < rank E) : ∃ g, weights L E c g = -1 := by
    by_contra! hn
    have ha (g) : weights L E c g = (rank E : ℚ) := by
      specialize hn g
      rw [weights_iff] at hn ⊢
      split_ifs at hn ⊢
      · rfl
      · exact (hn rfl).elim
    have hh := weights_sum L E c
    simp_rw [ha] at hh
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
    exact (show (Fintype.card (L ≃ₐ[ℚ] L) : ℚ) * (rank E : ℚ) ≠ 0 by positivity) hh
  exact rigidity _ _ 1 hp hq
    (fun g => by rw [weights_iff]; split <;> linarith [Nat.cast_nonneg (α := ℚ) (rank K)])
    (fun g => by rw [weights_iff]; split <;> linarith [Nat.cast_nonneg (α := ℚ) (rank J)])
    (hmin K e hK) (hmin J d hJ) (fun h' => hne (real_eq_of_weights_eq L K J e d h')) h

end GaloisRegulators
