import Solid

namespace Chord
open Shadow Border
open Lens (O)
noncomputable section

open MeasureTheory

/-- Integration in normalized height s=z/h, with Jacobian h.
The affine test in space is F(x,y) + d*z. -/
def total (w : ℕ → P) (n : ℕ) (tip : V) (F : Form) (d : ℝ) :=
  tip.z * ∫ s in (0:ℝ)..1, inputMoment (Chord.layer w tip.p s) n F +
    d*tip.z*s*inputArea (Chord.layer w tip.p s) n

def vol (w : ℕ → P) (n : ℕ) (tip : V) :=
  tip.z * ∫ s in (0:ℝ)..1, inputArea (Chord.layer w tip.p s) n

theorem heightIntegral (c d : ℝ) :
    (∫ s in (0:ℝ)..1, (1-s)^2*((1-s)*c+s*d))=(3*c+d)/12 := by
  let f (s : ℝ) := -c*(1-s)^4/4 + d*((1-s)^4/4-(1-s)^3/3)
  have deriv (s : ℝ) (_ : s ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt f ((1-s)^2*((1-s)*c+s*d)) s := by
    have h := (hasDerivAt_id' s).const_sub 1
    unfold f
    convert (((h.pow 4).const_mul (-c)).div_const 4).add
      ((((h.pow 4).div_const 4).sub ((h.pow 3).div_const 3)).const_mul d) using 1 <;>
      first | rfl | (norm_num;ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv
    ((by fun_prop : Continuous (fun s => (1-s)^2*((1-s)*c+s*d))).intervalIntegrable _ _)]
  unfold f;ring

variable {w : ℕ → P} {n : ℕ} {f : Fan}

theorem Polygon.volume3 (r : Polygon w n) (tip : V) :
    vol w n tip=tip.z*inputArea w n/3 := by
  have e : (∫ s in (0:ℝ)..1, inputArea (Chord.layer w tip.p s) n) =
      (∫ s in (0:ℝ)..1, (1-s)^2*((1-s)*inputArea w n+s*inputArea w n)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [(r.layers tip.p ⟨0,0,0⟩ hs.2).1];ring
  rw [vol,e,heightIntegral];ring

theorem Polygon.moment3 (r : Polygon w n) (tip : V) (F : Form) (d : ℝ) :
    total w n tip F d =
      tip.z*(3*inputMoment w n F+(F.eval tip.p+d*tip.z)*inputArea w n)/12 := by
  have e : (∫ s in (0:ℝ)..1, inputMoment (Chord.layer w tip.p s) n F +
      d*tip.z*s*inputArea (Chord.layer w tip.p s) n) =
      (∫ s in (0:ℝ)..1, (1-s)^2*((1-s)*inputMoment w n F+
        s*((F.eval tip.p+d*tip.z)*inputArea w n))) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [Set.uIcc_of_le zero_le_one] at hs
    obtain ⟨a,b⟩ := r.layers tip.p F hs.2
    rw [a,b];ring
  rw [total,e,heightIntegral];ring

theorem Base.integrals (h : Base w n f) (r : Polygon w n) (F : Form) :
    0 < inputArea w n ∧ inputMoment w n F=inputArea w n * F.eval f.base := by
  have a : 2*inputArea w n=area w n (w 0) :=
    r.volume.trans (areaShift r.last _ _)
  have e := h.residual r.last F
  unfold Border.residual at e
  simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at e
  have b : mass w n (w 0) F.eval-area w n (w 0)*(3*F.eval f.base)=0 := e
  rw [massShift r.last _ Chord.a,← r.moments F,← a] at b
  exact ⟨by linarith only [a,h.positive r.last],by linarith only [b]⟩

/-- The affine volume test is normalized by the actual iterated
integrals and equals the value at the earlier tetrahedral centroid. -/
theorem Base.solid (h : Base w n f) (r : Polygon w n) (F : Form) (d : ℝ) :
    0 < vol w n f.tip ∧ total w n f.tip F d / vol w n f.tip =
      F.eval f.centroid.p+d*f.centroid.z := by
  obtain ⟨p,e⟩ := h.integrals r F
  have t := f.high
  have pos : 0 < vol w n f.tip := by rw [r.volume3];positivity
  refine ⟨pos,(div_eq_iff pos.ne').mpr ?_⟩
  rw [r.volume3,r.moment3,e]
  have x := coneMoment (f.directional F)
  have y := coneMoment f.height
  linarith only [congrArg (fun z => f.tip.z*inputArea w n*z) x,
    congrArg (fun z => d*f.tip.z*inputArea w n*z) y]

end
end Chord
