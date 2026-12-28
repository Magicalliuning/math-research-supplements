import Mathlib

namespace YangMillsTwoBodyDensity
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section

/-- Dimensionless two-body phase space at timelike invariant mass M,
in terms of the two (nonnegative) masses, including the null shell. -/
def thresholdFactor (M a b : ℝ) :=
  if a+b<M then Real.sqrt ((1-((a+b)/M)^2)*(1-((a-b)/M)^2)) else 0

theorem factor_pos {M a b : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < thresholdFactor M a b ↔ a+b<M := by
  unfold thresholdFactor
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _
      apply Real.sqrt_pos.mpr
      apply mul_pos <;> apply sub_pos.mpr
      · have lo : 0 ≤ (a+b)/M := div_nonneg (add_nonneg ha hb) hM.le
        have hi : (a+b)/M < 1 := (div_lt_one hM).mpr h
        nlinarith only [mul_pos (sub_pos.mpr hi) (show 0<1+(a+b)/M by linarith)]
      · have lo : -1 < (a-b)/M := (lt_div_iff₀ hM).mpr (by linarith)
        have hi : (a-b)/M < 1 := (div_lt_one hM).mpr (by linarith)
        nlinarith only [mul_pos (sub_pos.mpr hi) (show 0<1+(a-b)/M by linarith)]
  · simp [h]

theorem factor_bounds (M : ℝ) (a b : ℝ≥0) (hM : 0 < M) :
    0 ≤ thresholdFactor M a b ∧ thresholdFactor M a b ≤ 1 := by
  unfold thresholdFactor
  split_ifs with h
  · refine ⟨Real.sqrt_nonneg _,?_⟩
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num,?_⟩
    have sum : 0 ≤ 1-(((a:ℝ)+b)/M)^2 := by
      have pos := div_nonneg (add_nonneg a.coe_nonneg b.coe_nonneg) hM.le
      have hi := (div_lt_one hM).mpr h
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi.le) (show 0 ≤ 1+((a:ℝ)+b)/M by linarith)]
    have h1 := mul_le_mul_of_nonneg_left (show 1-(((a:ℝ)-b)/M)^2 ≤ 1 by linarith [sq_nonneg (((a:ℝ)-b)/M)]) sum
    nlinarith only [h1,sq_nonneg (((a:ℝ)+b)/M)]
  · norm_num

/-- A sub-volume pair reading in a hard timelike ball is enough: the
continuous density at its centre is zero exactly when no single mass
below M/2 has weight, independently of atoms at the threshold. -/
theorem density_zero_iff (ξ : Measure ℝ≥0) [IsFiniteMeasure ξ] {M : ℝ} (hM : 0 < M) :
    (∫ z : ℝ≥0 × ℝ≥0, thresholdFactor M z.1 z.2 ∂ξ.prod ξ)=0 ↔
      ξ {a | (a:ℝ)<M/2}=0 := by
  let f : ℝ≥0 × ℝ≥0 → ℝ := fun z => thresholdFactor M z.1 z.2
  let A : Set ℝ≥0 := {a | (a:ℝ)<M/2}
  let S : Set (ℝ≥0 × ℝ≥0) := {z | (z.1:ℝ)+z.2<M}
  have hm : Measurable f := by
    unfold f thresholdFactor
    apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) <;> fun_prop
  have hi : Integrable f (ξ.prod ξ) := Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (factor_bounds M z.1 z.2 hM).1]
    exact (factor_bounds M z.1 z.2 hM).2)
  have nn : 0 ≤ᵐ[ξ.prod ξ] f := ae_of_all _ fun z => (factor_bounds M z.1 z.2 hM).1
  have measEq : ((∫ z, f z ∂ξ.prod ξ)=0) ↔ ξ.prod ξ S=0 := by
    rw [integral_eq_zero_iff_of_nonneg_ae nn hi]
    change (∀ᵐ z ∂ξ.prod ξ, f z=0) ↔ _
    rw [ae_iff]
    have eq : {z | ¬ f z = 0} = S := by
      ext z
      change thresholdFactor M z.1 z.2 ≠ 0 ↔ (z.1:ℝ)+z.2<M
      exact ( (lt_iff_le_and_ne.trans (by simp [(factor_bounds M z.1 z.2 hM).1,ne_comm])) : (0 < thresholdFactor M z.1 z.2) ↔ thresholdFactor M z.1 z.2 ≠ 0).symm.trans (factor_pos hM z.1.coe_nonneg z.2.coe_nonneg)
    rw [eq]
  change ((∫ z, f z ∂ξ.prod ξ)=0) ↔ ξ A=0
  rw [measEq]
  constructor
  · intro zero
    have sub : A ×ˢ A ⊆ S := by
      rintro ⟨a,b⟩ ⟨ha,hb⟩
      change (a:ℝ)+b < M; change (a:ℝ)<M/2 at ha; change (b:ℝ)<M/2 at hb; linarith
    have h := measure_mono_null sub zero
    rw [Measure.prod_prod] at h
    exact (mul_eq_zero.mp h).elim id id
  · intro zero
    have sub : S ⊆ (A ×ˢ univ) ∪ (univ ×ˢ A) := by
      rintro ⟨a,b⟩ h
      change (a:ℝ)+b<M at h
      by_cases ha : (a:ℝ)<M/2
      · exact Or.inl ⟨ha,mem_univ _⟩
      · exact Or.inr ⟨mem_univ _,show (b:ℝ)<M/2 by linarith⟩
    apply measure_mono_null sub
    apply measure_union_null <;> rw [Measure.prod_prod,zero] <;> simp

end
end YangMillsTwoBodyDensity
