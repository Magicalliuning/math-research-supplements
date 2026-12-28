import YangMillsSlabScore
import YangMillsSlabGaugeKernel

namespace YangMillsPeriodicForce
open Finset MeasureTheory
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer
noncomputable section

/-- A conjugation-invariant real pairing of the spatial plaquette with
the two time plaquettes, each based at the tested spatial site. The
backward loop is written in outward orientation. -/
def oddReading {G : Type*} (pair : G → G → ℝ) (b p m : G) : ℝ :=
  (pair b p - pair b m)/2

theorem odd_reflection {G : Type*} (pair : G → G → ℝ) (b p m : G) :
    oddReading pair b m p = -oddReading pair b p m := by unfold oddReading; ring

theorem odd_gauge {G : Type*} [Group G] (pair : G → G → ℝ)
    (hinv : ∀ a b c, pair (a*b*a⁻¹) (a*c*a⁻¹) = pair b c) (a b p m : G) :
    oddReading pair (a*b*a⁻¹) (a*p*a⁻¹) (a*m*a⁻¹) = oddReading pair b p m := by
  simp [oddReading,hinv]

def wilsonOdd {g : GaugeGroup} {l : ℕ+} (pair : g.image → g.image → ℝ)
    (A : Configuration g l) (t : ZMod l.val) (x : SpatialSite l) (i j k : SpaceAxis) : ℝ :=
  oddReading pair (spatialFace (spatialSlice A t) x j k)
    (mixed (spatialSlice A t) (spatialSlice A (t+1)) (temporalSlice A t) (x,i))
    (mixed (spatialSlice A t) (spatialSlice A (t-1)) (fun z => (temporalSlice A (t-1) z)⁻¹) (x,i))

theorem skew_term {a b s t : ℝ} (ab : b = -a) (hs : 0 ≤ s) (ht : 0 ≤ t) (h k : ℕ) :
    -(a*b*s^h*t^k) = a^2*s^h*t^k ∧ 0 ≤ a^2*s^h*t^k := by
  subst b
  exact ⟨by ring, by positivity⟩

/-- Magnitudes on two endpoints, each varied by half the flow. -/
theorem half_pair (a b : ℝ) : ((a+b)/2)^2 ≤ (a^2+b^2)/2 := by nlinarith [sq_nonneg (a-b)]

/-- Sum the two spatial endpoints per face and four incident faces per link.
The hypothesis states the incidence count for the chosen parallel direction. -/
theorem face_total {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ)
    (left right : κ → ι) (multiplicity : ∑ p, (a (left p)^2+a (right p)^2) = 4*∑ i, a i^2) :
    ∑ p, ((a (left p)+a (right p))/2)^2 ≤ 2*∑ i, a i^2 := by
  calc
    _ ≤ ∑ p, (a (left p)^2+a (right p)^2)/2 := Finset.sum_le_sum fun p _ => half_pair _ _
    _ = _ := by rw [← Finset.sum_div, multiplicity]; ring

theorem odd_contact {plus minus cross cap : ℝ} (nonneg : 0 ≤ cross)
    (score : plus+2*cross+minus ≤ cap) :
    (plus-2*cross+minus)/4 ≤ cap/4 := by linarith

/-- Bound every separation, including three contact or adjacent lags. -/
theorem susceptibility {ι : Type*} (S bad : Finset ι) (F C : ι → ℝ)
    (β K : ℝ) (cnt : bad.card ≤ 3) (hn : 0 ≤ β*K)
    (pos : ∀ i ∈ S, 0 ≤ C i) (nonlocal : ∀ i ∈ S, i ∉ bad → F i = -C i)
    (loc : ∀ i ∈ bad, |F i| ≤ 18*(β*K)/4) (budget : ∑ i ∈ S, C i ≤ 9*(β*K)) :
    ∑ i ∈ S, |F i| ≤ (45/2)*(β*K) := by
  classical
  have hcard : ((S ∩ bad).card : ℝ) ≤ 3 := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans cnt
  calc
    _ = (∑ i ∈ S ∩ bad, |F i|)+(∑ i ∈ S \ bad, |F i|) :=
      (Finset.sum_inter_add_sum_sdiff S bad _).symm
    _ ≤ (∑ _i ∈ S ∩ bad, 18*(β*K)/4)+(∑ i ∈ S \ bad, C i) := by
      apply add_le_add
      · exact Finset.sum_le_sum fun i hi => loc i (Finset.mem_inter.mp hi).2
      · apply Finset.sum_le_sum
        intro i hi
        have h := Finset.mem_sdiff.mp hi
        rw [nonlocal i h.1 h.2,abs_neg,abs_of_nonneg (pos i h.1)]
    _ ≤ 3*(18*(β*K)/4) + 9*(β*K) := by
      apply add_le_add
      · simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard (show 0 ≤ 18*(β*K)/4 by positivity)
      · exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i hi _ => pos i hi)).trans budget
    _ = _ := by ring

/-- The two-end twist Hessian gives a direct bound for a space-time test. -/
theorem tilted_variance {v curv K B Γ n : ℝ} (b : 0 < B)
    (stationary : B^2*v + curv ≤ 0) (geometry : -3*B*K ≤ curv)
    (magnetic : B*K ≤ 2*Γ*n) : v ≤ 6*Γ*n / B^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos b)).mpr
  nlinarith

/-- Cauchy converts a self-normalized exponential moment into a
moment for the unpenalized Wilson score. -/
theorem untilt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a b : Ω → ℝ) (ia : Integrable (fun x => a x^2) μ)
    (ib : Integrable (fun x => b x^2) μ) (iab : Integrable (fun x => a x*b x) μ)
    (p : ∫ x, a x^2 ∂μ ≤ 1) (Q : ℝ) (q : ∫ x, b x^2 ∂μ ≤ Real.exp (2*Q)) :
    ∫ x, a x*b x ∂μ ≤ Real.exp Q := by
  have h := YangMillsSlabScore.cs μ a b ia ib iab
  have h' := mul_le_mul_of_nonneg_right p (integral_nonneg (μ:=μ) fun x => sq_nonneg (b x))
  rw [one_mul] at h'
  have hh := (h.trans h').trans q
  rw [two_mul,Real.exp_add] at hh
  nlinarith [Real.exp_pos Q]

end
end YangMillsPeriodicForce
