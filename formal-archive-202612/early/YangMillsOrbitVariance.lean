import YangMillsLinkAffinity
import YangMillsCycleTransport

namespace YangMillsOrbitVariance
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsPlaquette YangMillsWilsonLink YangMillsLinkDensity YangMillsCycle
open YangMillsResponse YangMillsCut YangMillsWilsonConditional YangMillsLinkAffinity
open MeasureTheory
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

private theorem young_pair {p q k d x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hk : 0 ≤ k) (hd : d ≤ x+y) :
    4*k*Real.sqrt (p*q)*d ≤ 4*(p*x^2+q*y^2)+k^2*(p+q) := by
  rw [Real.sqrt_mul hp]
  have bound := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*k*(Real.sqrt p*Real.sqrt q) by positivity)
  have one := sq_nonneg (2*Real.sqrt p*x-k*Real.sqrt q)
  have two := sq_nonneg (2*Real.sqrt q*y-k*Real.sqrt p)
  calc
    _ ≤ 4*k*(Real.sqrt p*Real.sqrt q)*(x+y) := bound
    _ ≤ _ := by
      nlinarith only [one,two,show (Real.sqrt p)^2=p from Real.sq_sqrt hp,
        show (Real.sqrt q)^2=q from Real.sq_sqrt hq,
        show (Real.sqrt p)^2*x^2=p*x^2 by rw [Real.sq_sqrt hp],
        show (Real.sqrt q)^2*y^2=q*y^2 by rw [Real.sq_sqrt hq],
        show k^2*(Real.sqrt p)^2=k^2*p by rw [Real.sq_sqrt hp],
        show k^2*(Real.sqrt q)^2=k^2*q by rw [Real.sq_sqrt hq]]

private theorem right_integral (C : WilsonFamily g) (b : g.image → ℝ) (hb : Continuous b)
    (z : g.image) : (∫ u, b (u*z) ∂C.haar) = ∫ u, b u ∂C.haar := by
  let : C.haar.IsMulRightInvariant := right_invariant C
  have hm := measurePreserving_mul_right C.haar z
  conv_rhs => rw [← hm.map_eq,integral_map hm.measurable.aemeasurable hb.aestronglyMeasurable]

theorem spread_from_affinity {K : Type*} [PseudoMetricSpace K] (C : WilsonFamily g)
    (p : g.image → ℝ) (cp : Continuous p) (np : ∀ u, 0 ≤ p u)
    (ip : (∫ u, p u ∂C.haar)=1) (f : g.image → K) (cf : Continuous f)
    (iso : ∀ u z, dist (f (u*z)) (f u) = dist (f z) (f 1))
    (y : K) (h : g.image) {a : ℝ} (ha : 0 ≤ a)
    (aff : a ≤ ∫ u, Real.sqrt (p (u*h)*p (u*h⁻¹)) ∂C.haar) :
    (a*dist (f (h*h)) (f 1))^2 ≤ 4*spread C p f y := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  let d := dist (f (h*h)) (f 1)
  let k := a*d
  let b := fun u => p u * dist (f u) y ^ 2
  let s := fun u => Real.sqrt (p (u*h)*p (u*h⁻¹))
  have cd : 0 ≤ d := dist_nonneg
  have nk : 0 ≤ k := mul_nonneg ha cd
  have cb : Continuous b := cp.mul ((cf.dist continuous_const).pow 2)
  have cs : Continuous s := Real.continuous_sqrt.comp ((cp.comp (continuous_mul_const h)).mul
    (cp.comp (continuous_mul_const h⁻¹)))
  have i (z : g.image) : Integrable (fun u => b (u*z)) C.haar := compact_int C.haar (cb.comp (continuous_mul_const z))
  have j (z : g.image) : Integrable (fun u => p (u*z)) C.haar := compact_int C.haar (cp.comp (continuous_mul_const z))
  have localBound (u : g.image) : (4*k*s u)*d ≤
      4*(b (u*h)+b (u*h⁻¹))+k^2*(p (u*h)+p (u*h⁻¹)) := by
    apply young_pair (np _) (np _) nk
    have e := iso (u*h⁻¹) (h*h)
    rw [show u*h⁻¹*(h*h)=u*h by group] at e
    change dist (f (h*h)) (f 1) ≤ _
    rw [← e, dist_comm (f (u*h⁻¹)) y]
    exact dist_triangle (f (u*h)) y (f (u*h⁻¹))
  have ib : Integrable (fun u => 4*(b (u*h)+b (u*h⁻¹))) C.haar := ((i h).add (i h⁻¹)).const_mul _
  have ipair : Integrable (fun u => k^2*(p (u*h)+p (u*h⁻¹))) C.haar := ((j h).add (j h⁻¹)).const_mul _
  have hi := integral_mono (((compact_int C.haar cs).const_mul (4*k)).mul_const d)
    ((((i h).add (i h⁻¹)).const_mul 4).add (((j h).add (j h⁻¹)).const_mul (k^2))) localBound
  change (∫ u, (4*k*s u)*d ∂C.haar) ≤ ∫ u, 4*(b (u*h)+b (u*h⁻¹))+k^2*(p (u*h)+p (u*h⁻¹)) ∂C.haar at hi
  rw [integral_mul_const,integral_const_mul,integral_add ib ipair,integral_const_mul,integral_const_mul,
    integral_add (i h) (i h⁻¹),integral_add (j h) (j h⁻¹),right_integral C b cb h,
    right_integral C b cb h⁻¹,right_integral C p cp h,right_integral C p cp h⁻¹,ip] at hi
  have lo := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aff
    (show 0 ≤ 4*k by positivity)) cd
  change 4*k*a*d ≤ 4*k*(∫ u, s u ∂C.haar)*d at lo
  have bound := lo.trans hi
  change (a*d)^2 ≤ 4*(∫ u, b u ∂C.haar)
  dsimp only [k] at bound
  linarith

theorem wilson_orbit {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (hl : 1 < l.val) (C : WilsonFamily g) (U : Configuration g l) (e : Edge l)
    {β : ℝ} (hb : 0 ≤ β) (f : g.image → K) (cf : Continuous f) (hf : ∀ u, ‖f u‖=1)
    (iso : ∀ u z, dist (f (u*z)) (f u) = dist (f z) (f 1)) (h : g.image) :
    (Real.exp (-6*β*penalty h)*dist (f (h*h)) (f 1))^2 ≤
      4*(1-‖barycenter C (conditional C U e β) f‖^2) := by
  let p := conditional C U e β
  have c := conditional_cont C U e β
  have one := conditional_one C U e β
  have a := spread_from_affinity C p c (fun u => (conditional_pos C U e β u).le)
    one f cf iso (barycenter C p f) h (Real.exp_pos _).le (integrated_affinity hl C U e hb h)
  rwa [spread_center C p c one f cf hf] at a
end
end YangMillsOrbitVariance
