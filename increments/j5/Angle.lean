import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Independent scalar verification for Li & Wang, U117, source 858786cc (11).
A two-term sum of squares replaces the auxiliary two-dimensional extension
in the final scalar comparison. -/
noncomputable section
open scoped Real
namespace Qutrit.U117

theorem scalar_resolvent {A B K l m c : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hl : l ≤ 1) (hm : m ≤ 1) (hm0 : 0 ≤ m)
    (hgeo : l*m ≤ (c + √(1-l)*√(1-m))^2)
    (hdet : B*(A+K*(1-l)) ≤ A*(A+K))
    (hzero : A = 0 → l = 1 ∧ B ≤ K) : B*m ≤ A + K*c^2 := by
  rcases hA.eq_or_lt with ha|ha
  · obtain ⟨hl1,hb⟩ := hzero ha.symm
    rw [hl1,sub_self,Real.sqrt_zero,zero_mul,add_zero,one_mul] at hgeo
    rw [← ha,zero_add]
    exact (mul_le_mul_of_nonneg_right hb hm0).trans (mul_le_mul_of_nonneg_left hgeo hK)
  have hpos : 0 < A + K*(1-l) :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg hK (sub_nonneg.mpr hl))
  apply le_of_mul_le_mul_left _ hpos
  have he :
      (A+K*(1-l))*(A+K*c^2) - A*(A+K)*m =
        (A*√(1-m) - K*√(1-l)*c)^2 +
        A*K*((c + √(1-l)*√(1-m))^2 - l*m) := by
    have hs := Real.sq_sqrt (sub_nonneg.mpr hl)
    have ht := Real.sq_sqrt (sub_nonneg.mpr hm)
    ring_nf
    rw [hs,ht]
    ring
  have hn := mul_nonneg (mul_nonneg hA hK) (sub_nonneg.mpr hgeo)
  linarith only [he,hn,sq_nonneg (A*√(1-m) - K*√(1-l)*c),mul_le_mul_of_nonneg_right hdet hm0]

def D (a b r : ℝ) : ℝ := 1-r*a-(a-b-r)^2/4
def loss (a b r l : ℝ) : ℝ := r*a*(1-l)+(a-b-r)^2/4
def theta (a b : ℝ) : ℝ := a*b/(1+a*b)

theorem det_square (a b r l : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let A := loss a b r l
    let K := D a b r * theta a b
    let B := r*b*(D a b r + A)
    A*(A+K) - B*(A+K*(1-l)) =
      ((2+b*(a-b-r))*A+b*D a b r*(a-b-r))^2 / (4*(1+a*b)) := by
  dsimp only [loss,theta,D]
  have hp : 0 < 1+a*b := by positivity
  field_simp
  ring

theorem angle_bound {a b r l m c : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hd : 0 ≤ D a b r) (hl : l ≤ 1) (hm : m ≤ 1) (hm0 : 0 ≤ m)
    (hgeo : l*m ≤ (c + √(1-l)*√(1-m))^2) :
    D a b r * (1 - theta a b * c^2) ≤ (1-r*a*l)*(1-r*b*m) := by
  let A := loss a b r l
  let K := D a b r * theta a b
  let B := r*b*(D a b r + A)
  have ha0 : 0 ≤ A := by unfold A loss; have := sub_nonneg.mpr hl; positivity
  have hk : 0 ≤ K := mul_nonneg hd (by unfold theta; positivity)
  have he : B*(A+K*(1-l)) ≤ A*(A+K) := by
    apply sub_nonneg.mp
    have eq : A*(A+K) - B*(A+K*(1-l)) =
        ((2+b*(a-b-r))*A+b*D a b r*(a-b-r))^2 / (4*(1+a*b)) :=
      det_square a b r l ha.le hb.le
    rw [eq]
    positivity
  have hz : A = 0 → l = 1 ∧ B ≤ K := by
    intro h
    have hA : r*a*(1-l)+(a-b-r)^2/4 = 0 := h
    have hpos := mul_nonneg (mul_pos hr ha).le (sub_nonneg.mpr hl)
    have hsq : (a-b-r)^2 = 0 := by nlinarith [sq_nonneg (a-b-r)]
    have her := sq_eq_zero_iff.mp hsq
    have hel : 1-l = 0 := (mul_eq_zero.mp
      (show r*a*(1-l) = 0 by linarith)).resolve_left (mul_pos hr ha).ne'
    have hmul : r*b ≤ theta a b := by
      rw [theta,le_div_iff₀ (by positivity : 0 < 1+a*b)]
      have hh : 0 ≤ 1-r*a := by unfold D at hd; linarith
      linarith only [mul_nonneg (sq_nonneg b) hh, congrArg (fun u => b*u) her]
    refine ⟨by linarith,?_⟩
    unfold B K
    rw [h,add_zero,mul_comm (r*b)]
    exact mul_le_mul_of_nonneg_left hmul hd
  have hbnd := scalar_resolvent ha0 hk hl hm hm0 hgeo he hz
  have hu : D a b r + A = 1-r*a*l := by unfold D A loss; ring
  unfold B K at hbnd
  rw [hu] at hbnd
  linarith

#print axioms angle_bound
end Qutrit.U117
