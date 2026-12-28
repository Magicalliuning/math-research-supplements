import YangMillsCycleGeometry
import YangMillsWilsonConditional

namespace YangMillsCycle
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette YangMillsCut YangMillsResponse YangMillsLeafActivity
open YangMillsWilsonConditional YangMillsLinkDensity MeasureTheory Filter Set
open scoped Topology Pointwise
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

private def plaquetteCost (A : Fin 4 → g.image) := penalty (A 0 * (A 1 * ((A 2)⁻¹ * (A 3)⁻¹)))
private def boundary (p : Face l) : Fin 4 → Edge l :=
  ![(p.1,p.2.val.1),(p.1+Pi.single p.2.val.1 1,p.2.val.2),
    (p.1+Pi.single p.2.val.2 1,p.2.val.1),(p.1,p.2.val.2)]

/-- Uniform over volume, background, distinguished link, and multiplicities of
that link in one plaquette, including a one-site torus. -/
theorem short_action (g : GaugeGroup) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : Set g.image, IsOpen W ∧ 1 ∈ W ∧ ∀ x ∈ W, ∀ (l : ℕ+) (U : Configuration g l)
      (e : Edge l) (h : g.image), |actionOnLink U e (h*x) - actionOnLink U e h| ≤ δ := by
  let : CompactSpace g.image := compact_image g
  have cp : Continuous (plaquetteCost (g := g)) := penalty_cont.comp ((continuous_apply _).mul
    ((continuous_apply _).mul ((continuous_apply _).inv.mul (continuous_apply _).inv)))
  let changed (b : Fin 4 → Bool) (P : (Fin 4 → g.image) × g.image) (i : Fin 4) :=
    if b i then P.1 i * P.2 else P.1 i
  let O (b : Fin 4 → Bool) := {P : (Fin 4 → g.image) × g.image |
    |plaquetteCost (changed b P)-plaquetteCost P.1| < δ/6}
  have ho (b) : IsOpen (O b) := by
    have hc : Continuous (changed b) := by
      apply continuous_pi
      intro i
      cases h : b i <;> simp [changed,h] <;> fun_prop
    exact isOpen_lt ((cp.comp hc).sub (cp.comp continuous_fst)).abs continuous_const
  have inc : (univ : Set (Fin 4 → g.image)) ×ˢ ({1}:Set g.image) ⊆ ⋂ b, O b := by
    rintro ⟨A,u⟩ hu
    obtain rfl : u = 1 := hu.2
    apply mem_iInter.mpr
    intro b
    have he : changed b (A,1) = A := funext fun i => by simp [changed]
    change |plaquetteCost (changed b (A,1))-plaquetteCost A| < δ/6
    rw [he,sub_self,abs_zero]
    positivity
  obtain ⟨S,W,_,wo,hS,hW,hcover⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (isOpen_iInter_of_finite ho) inc
  refine ⟨W,wo,hW (mem_singleton 1),?_⟩
  intro x hx l U e h
  let B := Function.update U e (h*x)
  let A := Function.update U e h
  have face (p : Face l) : |cost B p-cost A p| ≤ δ/6 := by
    let slots : Fin 4 → g.image := fun i => A (boundary p i)
    let b (i : Fin 4) := decide (boundary p i=e)
    have hc := mem_iInter.mp (hcover (show (slots,x) ∈ S ×ˢ W from ⟨hS (mem_univ _),hx⟩)) b
    change |plaquetteCost (changed b (slots,x))-plaquetteCost slots| < δ/6 at hc
    have he : changed b (slots,x) = fun i => B (boundary p i) := by
      funext i
      by_cases hq : boundary p i=e
      · simp [changed,b,slots,A,B,hq]
      · simp [changed,b,slots,A,B,hq]
    rw [he] at hc
    exact hc.le
  change |wilsonEnergy B - wilsonEnergy A| ≤ δ
  rw [action_diff B A e (fun j hj => by simp [B,A,Function.update_of_ne hj])]
  calc
    _ ≤ ∑ p ∈ neighborhood e, |cost B p - cost A p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ neighborhood e, δ/6 := Finset.sum_le_sum fun p _ => face p
    _ ≤ δ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      have hh : ((neighborhood e).card:ℝ) ≤ 6 := by exact_mod_cast neighborhood_card_le e
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) hδ.le]

def conditional (C : WilsonFamily g) (U : Configuration g l) (e : Edge l) (β : ℝ) :=
  density C.haar (logWeight U e β)

theorem conditional_law (C : WilsonFamily g) (U : Configuration g l) (e : Edge l) (β : ℝ) :
    linkLaw C.haar U e β = C.haar.withDensity (fun z => ENNReal.ofReal (conditional C U e β z)) := rfl

theorem conditional_cont (C : WilsonFamily g) (U : Configuration g l) (e : Edge l) (β : ℝ) :
    Continuous (conditional C U e β) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_actionOnLink U e))).div_const _

private theorem norm_pos (C : WilsonFamily g) (U : Configuration g l) (e : Edge l) (β : ℝ) :
    0 < ∫ z, Real.exp (logWeight U e β z) ∂C.haar := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  exact integral_exp_pos (compact_int C.haar (Real.continuous_exp.comp (continuous_const.mul (continuous_actionOnLink U e))))

theorem conditional_pos (C : WilsonFamily g) (U : Configuration g l) (e : Edge l) (β : ℝ) (z : g.image) :
    0 < conditional C U e β z := div_pos (Real.exp_pos _) (norm_pos C U e β)

theorem conditional_one (C : WilsonFamily g) (U : Configuration g l) (e : Edge l) (β : ℝ) :
    (∫ z, conditional C U e β z ∂C.haar) = 1 := by
  unfold conditional density
  rw [integral_div,div_self (norm_pos C U e β).ne']

theorem uniform_density_ratio (g : GaugeGroup) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : Set g.image, IsOpen W ∧ 1 ∈ W ∧ ∀ (C : WilsonFamily g) (l : ℕ+) (U : Configuration g l)
      (e : Edge l) (β : ℝ), 0 ≤ β → ∀ x ∈ W, ∀ h,
      Real.exp (-β*δ)*conditional C U e β h ≤ conditional C U e β (h*x) := by
  obtain ⟨W,wo,w1,hw⟩ := short_action g hδ
  refine ⟨W,wo,w1,?_⟩
  intro C l U e β hb x hx h
  unfold conditional density
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_pos C U e β).le
  rw [← Real.exp_add,Real.exp_le_exp]
  have ha := (abs_le.mp (hw x hx l U e h)).2
  unfold logWeight
  nlinarith [mul_nonneg hb (sub_nonneg.mpr ha)]

end
end YangMillsCycle
