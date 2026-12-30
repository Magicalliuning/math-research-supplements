import AreaChart

/-! A real two by two determinant and the harmonic shear theorem. Each
individual chart uses the identical variable of integration. -/
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal ComplexConjugate
open OMA.S_finance_convex_body_complete_mixability
namespace AreaChart

def mult (a : ℂ) : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.id ℝ ℂ

@[simp] lemma mult_apply (a z : ℂ) : mult a z = a * z := rfl

def diff (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  mult a + Complex.conjCLE.toContinuousLinearMap.comp (mult b)

@[simp] lemma diff_apply (a b z : ℂ) : diff a b z = a * z + conj (b * z) := rfl

theorem diff_det (a b : ℂ) :
    (diff a b).det = Complex.normSq a - Complex.normSq b := by
  change LinearMap.det (diff a b).toLinearMap = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.normSq_apply]
  ring

def shear (a b : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := a * z + conj (b * f z)

lemma shear_measurable (a b : ℂ) {f : ℂ → ℂ} (hf : Measurable f) :
    Measurable (shear a b f) := by
  unfold shear
  exact (measurable_const.mul measurable_id).add
    (Complex.continuous_conj.measurable.comp (measurable_const.mul hf))

theorem shear_deriv {f : ℂ → ℂ} {z w : ℂ} (hf : HasDerivAt f w z) (a b : ℂ) :
    HasFDerivAt (shear a b f) (diff a (b*w)) z := by
  have hw : HasFDerivAt (fun t => b * f t) (mult (b*w)) z := by
    have hh := ((hf.const_mul b).hasFDerivAt.restrictScalars ℝ)
    convert hh using 1
    ext t
    simp [mul_comm]
  exact (mult a).hasFDerivAt.add
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hw)

theorem shear_sum {n : ℕ} (a b : Fin n → ℂ) (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (f : ℂ → ℂ) (z : ℂ) : ∑ i, shear (a i) (b i) f z = 0 := by
  unfold shear
  rw [sum_add_distrib, ← map_sum, ← sum_mul, ← sum_mul, ha,hb]
  simp

theorem shear_mix {n : ℕ} (hn : 0 < n) (e : Coordinates)
    {K D : Set ℂ} (hK : IsConvexBody (e '' K)) (hD : MeasurableSet D)
    {f : ℂ → ℂ} (hf : Measurable f) (g : ℂ → ℂ) (hg : ∀ z ∈ D, HasDerivAt f (g z) z)
    (a b : Fin n → ℂ) (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (ha' : ∀ i, Complex.normSq (a i) = 1) (hb' : ∀ i, Complex.normSq (b i) = 1)
    (hi : ∀ i, InjOn (shear (a i) (b i) f) D)
    (himg : ∀ i, shear (a i) (b i) f '' D = K) :
    CompletelyMixable n (uniformOn (e '' K)) := by
  let J := fun z => ENNReal.ofReal |1 - Complex.normSq (g z)|
  apply common hn e hK (fun i => shear (a i) (b i) f)
    (fun i => shear_measurable _ _ hf) (shear_sum a b ha hb f) (density D J)
  intro i
  rw [← himg i]
  apply change_chart hD (shear_measurable _ _ hf) (hi i)
    (fun z => diff (a i) (b i * g z)) (fun z hz => shear_deriv (hg z hz) _ _)
  intro z _
  simp only [J,diff_det,map_mul,ha',hb',one_mul]

#print axioms diff_det
#print axioms shear_deriv
#print axioms shear_mix
end AreaChart
