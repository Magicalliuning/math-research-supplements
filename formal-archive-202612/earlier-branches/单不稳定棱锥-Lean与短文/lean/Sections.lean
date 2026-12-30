import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Pyramid
open intervalIntegral

theorem section_mass : (∫ t in (0:ℝ)..1, (1-t)^2) = 1/3 := by
  have e : (fun t : ℝ => (1-t)^2) = (fun t => (1:ℝ) - 2*t + t^2) := by
    funext t; ring
  rw [e, integral_add, integral_sub, integral_const, integral_const_mul,
      integral_id, integral_pow]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem section_linear : (∫ t in (0:ℝ)..1, t*(1-t)^2) = 1/12 := by
  have e : (fun t : ℝ => t*(1-t)^2) = (fun t => t - 2*t^2 + t^3) := by
    funext t; ring
  rw [e, integral_add, integral_sub, integral_const_mul, integral_id,
    integral_pow, integral_pow]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- One Cartesian coordinate. The common positive height and area factors cancel. -/
theorem section_centroid (c p : ℝ) :
    (∫ t in (0:ℝ)..1, ((1-t)*c+t*p)*(1-t)^2) /
    (∫ t in (0:ℝ)..1, (1-t)^2) = (3*c+p)/4 := by
  have e : (fun t : ℝ => ((1-t)*c+t*p)*(1-t)^2) =
      (fun t => c*(1-t)^2+(p-c)*(t*(1-t)^2)) := by funext t; ring
  rw [e, integral_add, integral_const_mul, integral_const_mul,
      section_mass, section_linear]
  · ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem height_centroid (h : ℝ) :
    (∫ t in (0:ℝ)..1, t*h*(1-t)^2) / (∫ t in (0:ℝ)..1, (1-t)^2) = h/4 := by
  simpa using section_centroid 0 h

#print axioms section_mass
#print axioms section_linear
#print axioms section_centroid
#print axioms height_centroid
end Pyramid
