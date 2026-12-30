import Mathlib

/-! Local verification for the fixed-prime obstruction only. -/
namespace A402459.FixedIdeal

open Finset

theorem contract {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (P Q : ι → ι → K) (u v : ι → K) (l : K)
    (orth : ∀ i j, ∑ k, P i k * Q j k = if i = j then l else 0) :
    (∑ k, (∑ i, u i * P i k) * (∑ j, v j * Q j k)) =
      l * ∑ i, u i * v i := by
  calc
    _ = ∑ k, ∑ i, ∑ j, u i * v j * (P i k * Q j k) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact sum_congr rfl fun k _ => sum_congr rfl fun i _ =>
        sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, u i * v j * (∑ k, P i k * Q j k) := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [orth]
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp [mul_ite, mul_comm]

theorem digit_defect {ι : Type*} [Fintype ι] (w : ι → ℕ) (hw : ∀ i, w i ≤ 2) :
    (∑ i, (w i : ℤ)^2) - ∑ i, (w i : ℤ) =
      2 * ∑ i, (if w i = 2 then (1:ℤ) else 0) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := hw i
  interval_cases hi : w i <;> norm_num

theorem carry_defect (a b l c d : ℤ) (h : b+3*c=a+l+d) (he : d=c) :
    b-a-l= -2*c := by omega

theorem decimate_phase {K : Type*} [CommRing K] (x y z : K) :
    (3*x+z*y)-3*(x+y) = (z-3)*y := by ring

theorem repeat_phase {K : Type*} [CommRing K] (x y z : K) :
    (z*x+y)-(x+y) = (z-1)*x := by ring

theorem frequencies_cost (x y : ℝ) :
    (x-3*y)^2 ≤ 10*(x^2+y^2) := by
  nlinarith only [sq_nonneg (3*x+y)]

theorem reverse_split (A B Z d e : ℚ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hd : d=B*(Z+1)/A) (he : e=A*(Z-1)/(2*B)) :
    2*d*e=Z^2-1 ∧ (e-d)/2=(A/(4*B)-B/(2*A))*Z-(A/(4*B)+B/(2*A)) ∧
    (e+d)/2=(A/(4*B)+B/(2*A))*Z-(A/(4*B)-B/(2*A)) := by
  rw [hd,he]
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

theorem both_targets (t z : ℚ) (ht : t ≠ 0) :
    4*t*(1/(4*t)+t/2)=1+2*t^2 ∧
    (1/(4*t)+t/2)^2-(1/(4*t)-t/2)^2=1/2 ∧
    2*(t*(z+1))*((z-1)/(2*t))=z^2-1 := by
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem orbit_inputs :
    168=8*3*7 ∧ (3:ℕ)^8 % 17=16 ∧ 3^8 % 289 ≠ 288 ∧
    3^14 % 29=28 ∧ 3^14 % 841 ≠ 840 ∧ 3^4 % 29 ≠ 1 ∧
    29 % 3=2 ∧ 29^2 % 9 ≠ 1 := by norm_num

#print axioms contract
#print axioms digit_defect
#print axioms carry_defect
#print axioms decimate_phase
#print axioms repeat_phase
#print axioms frequencies_cost
#print axioms reverse_split
#print axioms both_targets
#print axioms orbit_inputs
end A402459.FixedIdeal
