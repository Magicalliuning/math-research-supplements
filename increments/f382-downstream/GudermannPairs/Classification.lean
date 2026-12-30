module

public import GudermannPairs.Rank

/-! Wei and Wei, arXiv:2612.03572v1, Proposition 6.17 and Theorem 6.18.
Each row below records all three truth values, so the alternatives are disjoint. -/

@[expose] public noncomputable section
namespace GudermannPairs

open IntermediateField F382.Hilbert7
open scoped Real

abbrev piField : IntermediateField ℚ ℂ := adjoin ℚ {(π : ℂ)}

theorem y_over_pi (hS : SchanuelBound) {x y : ℝ}
    (h : IsGudermannPair x y) (hx : IsAlgebraic ℚ x) :
    Transcendental piField (y : ℂ) := by
  intro hy
  let v : Fin 2 → ℂ := ![(π : ℂ), Complex.exp (y : ℂ)]
  let E := adjoin ℚ (Set.range v)
  have hm : ∀ i, v i ∈ E := fun i => subset_adjoin ℚ _ ⟨i, rfl⟩
  have hle : piField ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro a (rfl : a = (π : ℂ))
    exact hm 0
  letI : Algebra piField E := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower piField E ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hlo := gudermann_rank hS h hx E (hm 0) (hy.tower_top E) (hm 1)
  have hhi : Algebra.trdeg ℚ E ≤ 2 := by
    refine (trdeg_intermediateField_adjoin_le_mk _).trans ?_
    simpa using (Cardinal.mk_range_le (f := v))
  have := hlo.trans hhi
  norm_num at this

theorem scaled_over_pi_iff (r : ℕ) (y : ℝ) :
    IsAlgebraic piField (scaledMoment r y : ℂ) ↔ IsAlgebraic piField (y : ℂ) := by
  let K := algebraicClosure piField ℂ
  have hp : (π : ℂ) ∈ piField := subset_adjoin ℚ _ rfl
  have hpK : (π : ℂ) ∈ K := mem_algebraicClosure_iff.mpr (alg_mem hp)
  have ht : (2 : ℂ) ∈ K := by simp
  have hc : (((π / 2) ^ (2 * r) : ℝ) : ℂ) ∈ K := by
    push_cast; exact pow_mem (div_mem hpK ht) _
  have hn : (((π / 2) ^ (2 * r) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← mem_algebraicClosure_iff, ← mem_algebraicClosure_iff, scaledMoment,
    Complex.ofReal_mul, Complex.ofReal_neg]
  constructor
  · intro ha
    simpa only [mul_div_cancel_right₀ _ hn, neg_neg] using neg_mem (div_mem ha hc)
  · exact fun ha => mul_mem (neg_mem ha) hc

theorem x_trans_of_scaled_alg (hS : SchanuelBound) {x y : ℝ}
    (h : IsGudermannPair x y) {r : ℕ} (hz : IsAlgebraic piField (scaledMoment r y : ℂ)) :
    Transcendental ℚ x :=
  fun hx => y_over_pi hS h hx ((scaled_over_pi_iff r y).mp hz)

theorem not_both_algebraic (hS : SchanuelBound) {x y : ℝ}
    (h : IsGudermannPair x y) (hx : IsAlgebraic ℚ x) : Transcendental ℚ y :=
  fun hy => y_over_pi hS h hx ((hy.algHom realEmbedding).tower_top piField)

theorem scaled_trans_of_y_alg (hS : SchanuelBound) {r : ℕ} (hr : 0 < r)
    {y : ℝ} (hy : 0 < y) (ha : IsAlgebraic ℚ y) :
    Transcendental ℚ (scaledMoment r y) := by
  intro hz
  let K := algebraicClosure ℚ ℝ
  have hyK : y ∈ K := mem_algebraicClosure_iff.mpr ha
  have hzK : -y * (π / 2) ^ (2 * r) ∈ K := mem_algebraicClosure_iff.mpr hz
  have hpK : (π / 2) ^ (2 * r) ∈ K := by
    simpa only [mul_div_cancel_left₀ _ (neg_ne_zero.mpr hy.ne')] using div_mem hzK (neg_mem hyK)
  have hp : IsAlgebraic ℚ (π / 2) :=
    IsAlgebraic.of_pow (by omega : 0 < 2 * r) (mem_algebraicClosure_iff.mp hpK)
  apply pi_trans hS
  have ht : IsAlgebraic ℚ (2 : ℝ) := by simpa using (isAlgebraic_ratCast ℚ (2 : ℚ) (A := ℝ))
  simpa using hp.mul ht

/-- Cases 4, 6, 7 and 8 respectively in the order x, y, z_r. -/
theorem classification (hS : SchanuelBound) {r : ℕ} (hr : 0 < r) {x y : ℝ}
    (h : IsGudermannPair x y) :
    (IsAlgebraic ℚ x ∧ Transcendental ℚ y ∧ Transcendental ℚ (scaledMoment r y)) ∨
    (Transcendental ℚ x ∧ IsAlgebraic ℚ y ∧ Transcendental ℚ (scaledMoment r y)) ∨
    (Transcendental ℚ x ∧ Transcendental ℚ y ∧ IsAlgebraic ℚ (scaledMoment r y)) ∨
    (Transcendental ℚ x ∧ Transcendental ℚ y ∧ Transcendental ℚ (scaledMoment r y)) := by
  by_cases hx : IsAlgebraic ℚ x
  · exact .inl ⟨hx, not_both_algebraic hS h hx, fun hz =>
      x_trans_of_scaled_alg hS h (r := r) ((hz.algHom realEmbedding).tower_top piField) hx⟩
  right
  by_cases hy : IsAlgebraic ℚ y
  · exact .inl ⟨hx, hy, scaled_trans_of_y_alg hS hr h.1 hy⟩
  right
  by_cases hz : IsAlgebraic ℚ (scaledMoment r y)
  · exact .inl ⟨hx,hy,hz⟩
  · exact .inr ⟨hx,hy,hz⟩

/-- A mean-value identity is enough for this implication. -/
theorem mean_point (hS : SchanuelBound) {x y C : ℝ} (h : IsGudermannPair x y)
    {r : ℕ} (hid : C = -y * (Real.pi / 2) ^ (2 * r)) (hC : IsAlgebraic ℚ C) :
    Transcendental ℚ x := by
  rw [hid] at hC
  exact x_trans_of_scaled_alg hS h (r := r) ((hC.algHom realEmbedding).tower_top piField)

#print axioms independent_pi_y_exp
#print axioms not_both_algebraic
#print axioms x_trans_of_scaled_alg
#print axioms classification
#print axioms mean_point
end GudermannPairs
