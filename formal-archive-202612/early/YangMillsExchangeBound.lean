import YangMillsGibbs

namespace YangMillsPlaquette
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica MeasureTheory Set Filter
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

theorem exchange_cont (m : Mask l) : Continuous (exchange (g := g) m) := by
  unfold exchange
  apply Continuous.prodMk <;> apply continuous_pi <;> intro e <;> unfold pick <;>
    split <;> first | exact (continuous_apply e).comp continuous_fst | exact (continuous_apply e).comp continuous_snd

theorem bias_cont (β : ℝ) (m : Mask l) : Continuous (bias (g := g) β m) := by
  have ht : Continuous (total (g := g) (l := l)) :=
    (energy_cont.comp continuous_fst).add (energy_cont.comp continuous_snd)
  have hr : Continuous (fun P : Pair g l => Real.exp (-β*defect m P)) :=
    Real.continuous_exp.comp (continuous_const.mul ((ht.comp (exchange_cont m)).sub ht))
  exact (continuous_const.sub hr).div (continuous_const.add hr) (fun P => by
    exact ne_of_gt (add_pos zero_lt_one (Real.exp_pos _)))

private theorem int_bound {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {F : X → ℝ} (hc : Continuous F) {c : ℝ}
    (hb : ∀ x, |F x| ≤ c) : Integrable F μ :=
  (integrable_const c).mono' hc.aestronglyMeasurable (Eventually.of_forall hb)

/-- A bounded test distinguishing the two orientations of a swap controls its mean deficit. -/
theorem exchange_bound (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β) (m : Mask l)
    (r : Pair g l → ℝ) (hc : Continuous r) (hr : ∀ P, 0 ≤ r P ∧ r P ≤ 1) :
    (∫ P, 1-bias β m P ∂law₂ C l β) ≤
      2 * ((1 - ∫ P, r P ∂law₂ C l β) + ∫ P, r (exchange m P) ∂law₂ C l β) := by
  let μ := law₂ C l β
  let : IsProbabilityMeasure (wilsonLaw g l β C.haar) := law_probability C hβ
  let b := bias (g := g) β m
  let s := r ∘ exchange m
  let H (P : Pair g l) := r P-s P
  have hsc : Continuous s := hc.comp (exchange_cont m)
  have hhc : Continuous H := hc.sub hsc
  have hb (P) := (abs_lt.mp (abs_bias_lt_one (g := g) β m P))
  have hH (P) : |H P| ≤ 1 := abs_le.mpr (by
    have u := hr P
    have v := hr (exchange m P)
    change -1 ≤ r P-r (exchange m P) ∧ r P-r (exchange m P) ≤ 1
    constructor <;> linarith)
  have ir : Integrable r μ := int_bound hc (fun P => by simpa only [abs_of_nonneg (hr P).1] using (hr P).2)
  have is_ : Integrable s μ := int_bound hsc (fun P => by
    simpa only [s, Function.comp_apply, abs_of_nonneg (hr _).1] using (hr (exchange m P)).2)
  have ih : Integrable H μ := int_bound hhc hH
  have ib : Integrable b μ := int_bound (bias_cont β m) (fun P => (abs_bias_lt_one β m P).le)
  have ihb : Integrable (fun P => H P*b P) μ := int_bound (hhc.mul (bias_cont β m)) (fun P => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_bias_lt_one β m P).le).trans (hH P))
  have he := insert_bias C hβ m (fun P => (H P : ℂ)) ih.ofReal (fun P => by
    simp [H, s, exchange_twice])
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_inj] at he
  have ie : Integrable (fun P => 1-b P) μ := (integrable_const 1).sub ib
  have ia : Integrable (fun P => (1-r P)+s P) μ := ((integrable_const 1).sub ir).add is_
  have iz : Integrable (fun P => H P-H P*b P) μ := ih.sub ihb
  have hp (P : Pair g l) : 1-b P ≤ 2*((1-r P)+s P)+(H P-H P*b P) := by
    have h1 : 0 ≤ 1-H P := sub_nonneg.mpr (le_of_abs_le (hH P))
    have h2 : 0 ≤ 1+b P := by have h := (hb P).1; dsimp [b]; linarith
    have hh := mul_nonneg h1 h2
    dsimp only [H] at hh ⊢
    linarith only [show 0 ≤ (1-(r P-s P))*(1+b P) from hh, 
      show (1-(r P-s P))*(1+b P) = 2*((1-r P)+s P)+(r P-s P-(r P-s P)*b P)-(1-b P) by ring]
  have hi := integral_mono ie ((ia.const_mul 2).add iz) hp
  change (∫ P, 1-b P ∂μ) ≤ ∫ P, 2*((1-r P)+s P)+(H P-H P*b P) ∂μ at hi
  have ieq : (∫ P, H P ∂μ) = ∫ P, H P*b P ∂μ := he
  have ia' : Integrable (fun P => 1-r P) μ := (integrable_const 1).sub ir
  rw [integral_add (ia.const_mul 2) iz, integral_const_mul, integral_sub ih ihb, ieq, sub_self, add_zero,
    integral_add ia' is_, integral_sub (integrable_const 1) ir] at hi
  simp only [integral_const, probReal_univ, one_smul] at hi
  exact hi

/-- The errors for several masks add without an independence assumption. -/
theorem factors_deficit (β : ℝ) (ms : List (Mask l)) (P : Pair g l) :
    ‖1-factors β ms P‖ ≤ (ms.map fun m => 1-bias β m P).sum := by
  induction ms with
  | nil => simp [factors]
  | cons m ms ih =>
    let z : ℂ := bias β m P
    have hz : ‖z‖ ≤ 1 := by simpa [z] using (abs_bias_lt_one β m P).le
    have hle := (le_abs_self (bias β m P)).trans (abs_bias_lt_one β m P).le
    have hd : ‖1-z‖ = 1-bias β m P := by
      change ‖(1:ℂ)-(bias β m P:ℂ)‖ = _
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]
    change ‖1-z*factors β ms P‖ ≤ (1-bias β m P)+_
    rw [show 1-z*factors β ms P = (1-z)+z*(1-factors β ms P) by ring]
    exact (norm_add_le ..).trans (add_le_add (le_of_eq hd) (by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans ih))

end
end YangMillsPlaquette
