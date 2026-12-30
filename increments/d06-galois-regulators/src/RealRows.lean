import Defs
import Fields
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# The two values of the regulator trace for a normal field

Apply the fixed-count criterion of Willy Nilsson's regulator-relations-lean.
The real part here belongs to the *given* embedding, as in Iizuka–Konomi.
-/

noncomputable section
open scoped Classical NumberField
open NumberField NumberField.InfinitePlace NumberField.Units
open RegulatorRelations RegulatorRelations.Permutations

namespace GaloisRegulators

variable (L K : IntermediateField ℚ ℂ) [NumberField K] [Normal ℚ K]

omit [NumberField K] in
theorem range_embedding (φ : K →+* ℂ) : Set.range φ = (K : Set ℂ) := by
  exact congrArg (fun E : IntermediateField ℚ ℂ => (E : Set ℂ))
    (AlgHom.fieldRange_of_normal φ.toRatAlgHom)

omit [NumberField K] in
theorem contains_of_le (h : K ≤ L) : Contains L K := by
  intro φ x
  apply h
  change φ x ∈ (K : Set ℂ)
  rw [← range_embedding K φ]
  exact ⟨x,rfl⟩

def fixesReal (σ : L →+* ℂ) : Prop :=
  ∀ x : L, (x : ℂ) ∈ maximalRealPart K → σ x = (x : ℂ)

variable (e : Contains L K) (σ : L →+* ℂ)

omit [NumberField K] in
/-- Fixing the embedded real part preserves all absolute values. -/
theorem pull_of_fixes (hs : fixesReal L K σ) (φ : K →+* ℂ) :
    pullPlace L K e σ φ = InfinitePlace.mk φ := by
  apply InfinitePlace.ext
  intro x
  let z := into L K e φ x
  let w := into L K e (bar K φ) x
  have hz : (z : ℂ) ∈ K := by
    change φ x ∈ (K : Set ℂ)
    rw [← range_embedding K φ]
    exact ⟨x,rfl⟩
  have hw : (w : ℂ) ∈ K := by
    change bar K φ x ∈ (K : Set ℂ)
    rw [← range_embedding K (bar K φ)]
    exact ⟨x,rfl⟩
  have he : (w : ℂ) = star (z : ℂ) := rfl
  have ha := hs (z+w) (show ((z+w : L) : ℂ) ∈ maximalRealPart K from
    ⟨K.add_mem hz hw, by
      change ((z : ℂ) + (w : ℂ)).im = 0
      rw [he, RCLike.star_def]
      simp⟩)
  have hb := hs (z*w) (show ((z*w : L) : ℂ) ∈ maximalRealPart K from
    ⟨K.mul_mem hz hw, by
      change ((z : ℂ) * (w : ℂ)).im = 0
      rw [he, RCLike.star_def]
      simp [Complex.mul_im]
      ring⟩)
  rw [map_add] at ha
  rw [map_mul] at hb
  change σ z + σ w = (z : ℂ) + (w : ℂ) at ha
  change σ z * σ w = (z : ℂ) * (w : ℂ) at hb
  have hroot : (σ z - (z : ℂ)) * (σ z - (w : ℂ)) = 0 := by
    linear_combination σ z * ha - hb
  change ‖σ z‖ = ‖(z : ℂ)‖
  rcases mul_eq_zero.mp hroot with h | h
  · rw [sub_eq_zero.mp h]
  · rw [sub_eq_zero.mp h, he, norm_star]

theorem no_fixed_embedding (hs : ¬ fixesReal L K σ) :
    fixedCount L K e σ = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro φ hφ
  have he := (Finset.mem_filter.mp hφ).2
  apply hs
  intro x hx
  obtain ⟨y,hy⟩ := (show (x : ℂ) ∈ Set.range φ by
    rw [range_embedding K φ]
    exact hx.1)
  have hz : into L K e φ y = x := Subtype.ext hy
  exact (congrArg σ hz.symm).trans ((DFunLike.congr_fun he y).trans hy)

theorem trace_of_fixes (hs : fixesReal L K σ) :
    traceQ L K e σ = rank K := by
  have hc : Fintype.card (Place K) = rank K := by
    rw [Fintype.card_congr (equivFinRank K).symm, Fintype.card_fin]
  have hf (w : Place K) : pullPlace L K e σ w.val.embedding = w.val :=
    (pull_of_fixes L K e σ hs _).trans w.val.mk_embedding
  have hb (w : Place K) : pullPlace L K e σ (bar K w.val.embedding) = w.val :=
    (pull_of_fixes L K e σ hs _).trans ((mk_conjugate_eq _).trans w.val.mk_embedding)
  unfold traceQ
  simp only [hf, hb]
  rw [← hc, show (Fintype.card (Place K) : ℚ) = ∑ _w : Place K, (1 : ℚ) by simp]
  apply Finset.sum_congr rfl
  intro w _
  simp [rationalRaw, w.property]

/-- All rows take their maximum at the identity and have the same off-subgroup value. -/
theorem trace_formula :
    traceQ L K e σ = if fixesReal L K σ then (rank K : ℚ) else -1 := by
  split
  · exact trace_of_fixes L K e σ ‹_›
  rename_i hs
  have hb : ¬ fixesReal L K (bar L σ) := by
    intro h
    apply hs
    intro x hx
    have a : star (σ x) = (x : ℂ) := h x hx
    have b : star (x : ℂ) = (x : ℂ) := by
      rw [RCLike.star_def, Complex.conj_eq_iff_im]
      exact hx.2
    exact star_injective (a.trans b.symm)
  rw [trace_count, no_fixed_embedding L K e σ hs, no_fixed_embedding L K e _ hb]
  norm_num

end GaloisRegulators
