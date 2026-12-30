import Angle

/-! Scalar steps from Li–Wang's U117, source ce9c7402. The estimates use
the mixed-test quantity H. No rank-one restriction on a dual matrix is made. -/
noncomputable section
open scoped Real
namespace Qutrit.U117

def gamma (a b : ℝ) : ℝ := 2*(a*b)/(3+a*b)

theorem row_bound {a b r U : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : a+b+r ≤ 2) (hu : U^2 = 4-(a+b+r)^2) :
    gamma a b * (U+a) < 1-r*a := by
  let z := a*b
  let y := √(1-a*(b+r))
  have hz : 0 < z := mul_pos ha hb
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y^2 = 1-a*(b+r) := by
    apply Real.sq_sqrt
    nlinarith [sq_nonneg (a-b-r)]
  have hL : 1-r*a = y^2 + z := by unfold z; linarith
  have hU : (2*U+(a-b-r))^2 ≤ 20*y^2 := by
    nlinarith [sq_nonneg (U-2*(a-b-r))]
  have hc : 2*(U+a) ≤ 2+(9/2)*y := by
    have hx : 2*U+(a-b-r) ≤ (9/2)*y := by nlinarith
    linarith
  have hg : 3*z*y ≤ z^2+3*y^2 := by nlinarith [sq_nonneg (z-3*y/2)]
  have hpos : 0 < 1+y^2-3*y/2 := by nlinarith [sq_nonneg (y-3/4)]
  rw [hL,gamma,div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < 3+a*b)]
  change 2*z*(U+a) < (y^2+z)*(3+z)
  linarith only [hg,mul_pos hz hpos,mul_le_mul_of_nonneg_left hc hz.le]

theorem angle_parameters {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (hs : a+b+r ≤ 2) :
    0 < theta a b ∧ theta a b ≤ 1/2 ∧ 0 < gamma a b ∧ gamma a b ≤ 1/2 ∧
      3*gamma a b = 2 * theta a b * (1+gamma a b) := by
  have hz : a*b ≤ 1 := by nlinarith [sq_nonneg (a-b)]
  unfold gamma theta
  have hn : 0 < 1+a*b := by positivity
  have hm : 0 < 3+a*b := by positivity
  refine ⟨by positivity,?_,by positivity,?_,?_⟩
  · rw [div_le_iff₀ hn]; linarith
  · rw [div_le_iff₀ hm]; linarith
  · field_simp
    ring

theorem weighted_floor {T G L c H B J Q : ℝ}
    (ht : 0 < T) (hg : 0 < G) (hg' : G ≤ 1/2)
    (hl : 1/2 ≤ L) (he : L = 1-T*c^2)
    (htg : 3*G = 2*T*(1+G))
    (hJ : 0 ≤ J) (hH : 3*c^2/4 ≤ H) (hH' : H ≤ 1)
    (hB : B = 2*(H-J)) (hQ : Q ≤ H^2) :
    T*c^2 ≤ J + G/(L+G)*(B-2*G*Q/(L+2*G)) := by
  have hL : 0 < L := by linarith
  have hp : 0 < L+G := by positivity
  have hq : 0 < L+2*G := by positivity
  let u := 3*c^2/4
  have hu : u ≤ H := hH
  have hgap : 0 ≤ 2*(L+2*G)-(1+G)^2 := by nlinarith
  have h0 : (T*c^2)*(L+G)*(L+2*G) ≤ 2*G*u*(L+2*G-G*u) := by
    have e1 : 2*G*u = T*c^2*(1+G) := by
      unfold u
      linear_combination c^2 / 2 * htg
    rw [e1]
    have h2 : (L+G)*(L+2*G) ≤ (1+G)*(L+2*G-G*u) := by
      have h3 : (1+G)*G*u = T*c^2*(1+G)^2/2 := by
        linear_combination (1+G)/2 * e1
      have h4 := mul_nonneg (mul_nonneg ht.le (sq_nonneg c)) hgap
      linarith only [h3,h4,congrArg (fun x => (L+2*G)*x) he]
    have hh := mul_le_mul_of_nonneg_left h2 (mul_nonneg ht.le (sq_nonneg c))
    linarith
  have hmono : 2*G*u*(L+2*G-G*u) ≤ 2*G*H*(L+2*G-G*H) := by
    have hn : 0 ≤ L+2*G-G*(u+H) := by nlinarith
    linarith only [mul_nonneg (mul_nonneg hg.le (sub_nonneg.mpr hu)) hn]
  have hfinal : 2*G*H*(L+2*G-G*H) ≤ J*(L+G)*(L+2*G) + G*(B*(L+2*G)-2*G*Q) := by
    rw [hB]
    linarith only [mul_nonneg (mul_nonneg hJ (show 0 ≤ L-G by linarith)) hq.le,
      mul_le_mul_of_nonneg_left hQ (sq_nonneg G)]
  have h := (h0.trans hmono).trans hfinal
  rw [← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ hp,
    mul_sub, ← mul_div_assoc, le_sub_iff_add_le, ← le_sub_iff_add_le',div_le_iff₀ hq]
  linarith

#print axioms row_bound
#print axioms weighted_floor
end Qutrit.U117
