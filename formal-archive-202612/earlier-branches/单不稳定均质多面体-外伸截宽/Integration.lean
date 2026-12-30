import Flux

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

open MeasureTheory

theorem flowInt {F : ℝ → ℝ} (cont : Continuous F) (p q : P) :
    Integrable (flow F p q) volume ∧
    (∫ t : ℝ, flow F p q t) = ∫ t in p.y..q.y, F t * atX p q t := by
  have e : Continuous (fun t => F t * atX p q t) := by unfold atX;fun_prop
  constructor
  · exact ((integrable_indicator_iff measurableSet_Ioc).mpr
      e.integrableOn_Ioc).sub ((integrable_indicator_iff measurableSet_Ioc).mpr
      e.integrableOn_Ioc)
  unfold flow
  rw [integral_sub ((integrable_indicator_iff measurableSet_Ioc).mpr e.integrableOn_Ioc)
    ((integrable_indicator_iff measurableSet_Ioc).mpr e.integrableOn_Ioc),
    integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc]
  rfl

variable {u : ℕ → P} {n : ℕ}

theorem Polygon.integrate (r : Polygon u n) {F : ℝ → ℝ} (cont : Continuous F) :
    Integrable (fun t => F t * width u n t) volume ∧
    (∫ t : ℝ, F t * width u n t) =
      ∑ i ∈ Finset.range n, ∫ t in (u i).y..(u (i+1)).y, F t * atX (u i) (u (i+1)) t := by
  have ae : (fun t => F t * width u n t) =ᵐ[volume]
      (fun t => ∑ i ∈ Finset.range n, flow F (u i) (u (i+1)) t) := by
    have h : ∀ᵐ (t : ℝ) ∂volume, t ∉ levels u n := by
      apply ae_iff.mpr
      simpa using (levels u n).finite_toSet.measure_zero (volume : Measure ℝ)
    exact h.mono fun _ h' => r.regular h' F
  have fl (i : ℕ) (_ : i ∈ Finset.range n) := (flowInt cont (u i) (u (i+1))).1
  refine ⟨(integrable_finsetSum _ fl).congr ae.symm,?_⟩
  rw [integral_congr_ae ae,integral_finsetSum _ fl]
  exact Finset.sum_congr rfl fun i _ => (flowInt cont (u i) (u (i+1))).2

theorem integrateLine (c d l h : ℝ) :
    (∫ t in l..h, c+d*t) = (c*h+d*h^2/2)-(c*l+d*l^2/2) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun x => c*x+d*x^2/2) _ ((by fun_prop : Continuous (fun t => c+d*t)).intervalIntegrable _ _)
  intro x _
  convert ((hasDerivAt_id' x).const_mul c).add
    ((((hasDerivAt_id' x).pow 2).const_mul d).div_const 2) using 1 <;> first | rfl | (norm_num;ring)

theorem integrateMoment (c d l h : ℝ) :
    (∫ t in l..h, t*(c+d*t)) = (c*h^2/2+d*h^3/3)-(c*l^2/2+d*l^3/3) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun x => c*x^2/2+d*x^3/3) _
    ((by fun_prop : Continuous (fun t => t*(c+d*t))).intervalIntegrable _ _)
  intro x _
  convert ((((hasDerivAt_id' x).pow 2).const_mul c).div_const 2).add
    ((((hasDerivAt_id' x).pow 3).const_mul d).div_const 3) using 1 <;> first | rfl | (norm_num;ring)

theorem edgeMoment (p q : P) :
    2*(∫ t in p.y..q.y, atX p q t) =
      Shadow.turn O p q+(q.x*q.y-p.x*p.y) ∧
    6*(∫ t in p.y..q.y, t*atX p q t) =
      Shadow.turn O p q*(p.y+q.y)+(2*q.x*q.y^2-2*p.x*p.y^2) := by
  by_cases e : q.y=p.y
  · simp only [e,intervalIntegral.integral_same,Shadow.turn,O]
    constructor <;> ring
  let d := (q.x-p.x)/(q.y-p.y)
  let c := p.x-d*p.y
  have g : atX p q = fun t => c+d*t := by funext t;unfold c d atX;ring
  rw [g,integrateLine,integrateMoment]
  have ne := sub_ne_zero.mpr e
  simp only [Shadow.turn,O,c,d]
  constructor <;> field_simp <;> ring

theorem Polygon.volume (r : Polygon u n) :
    2*(∫ t : ℝ, width u n t)=area u n a := by
  have eq := (r.integrate (continuous_const (y:=(1:ℝ)))).2
  simp only [one_mul] at eq
  rw [eq,Finset.mul_sum,areaShift r.last a O]
  simp_rw [fun i => (edgeMoment (u i) (u (i+1))).1,Finset.sum_add_distrib]
  rw [Finset.sum_range_sub (fun i => (u i).x*(u i).y),r.last,sub_self,add_zero]
  rfl

theorem Polygon.moment (r : Polygon u n) :
    6*(∫ t : ℝ, t*width u n t)=mass u n a P.y := by
  have eq := (r.integrate (continuous_id' (X:=ℝ))).2
  have h := massShift r.last a O ⟨0,1,0⟩
  have val : (Form.mk 0 1 0).eval=P.y := by funext v;simp [Form.eval]
  rw [val] at h
  rw [h,eq,Finset.mul_sum]
  simp_rw [fun i => (edgeMoment (u i) (u (i+1))).2,Finset.sum_add_distrib]
  rw [Finset.sum_range_sub (fun i => 2*(u i).x*(u i).y^2),r.last,sub_self,add_zero]
  simp only [mass,O,D,zero_add]

end
end Chord
