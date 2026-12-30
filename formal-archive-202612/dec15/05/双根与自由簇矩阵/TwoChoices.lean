import Mathlib
namespace TwoChoices

theorem pair_sum (a b c d f g k l : ℝ) :
    (a+b+c+d)*(b*g+c*k+2*d*l)-(b+c+2*d)*(a*f+b*g+c*k+d*l)=
    a*b*(g-f)+a*c*(k-f)+2*a*d*(l-f)+b*d*(l-g)+c*d*(l-k) := by ring

theorem pair_nonneg (a b c d f g k l : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hfg : f ≤ g) (hfk : f ≤ k) (hgl : g ≤ l) (hkl : k ≤ l) :
    0 ≤ (a+b+c+d)*(b*g+c*k+2*d*l)-(b+c+2*d)*(a*f+b*g+c*k+d*l) := by
  rw [pair_sum]
  have h1 := sub_nonneg.mpr hfg
  have h2 := sub_nonneg.mpr hfk
  have h3 := sub_nonneg.mpr (le_trans hfg hgl)
  have h4 := sub_nonneg.mpr hgl
  have h5 := sub_nonneg.mpr hkl
  positivity

theorem pick (a b c d f g k l : ℝ)
    (h : 0 ≤ (a+b+c+d)*(b*g+c*k+2*d*l)-(b+c+2*d)*(a*f+b*g+c*k+d*l)) :
    (b+d)*(a*f+c*k) ≤ (a+c)*(b*g+d*l) ∨
    (c+d)*(a*f+b*g) ≤ (a+b)*(c*k+d*l) := by
  by_contra! h0
  linarith only [h,h0.1,h0.2]

theorem normalize (P W U V D h : ℝ) (hd : 0 < D) (hw : 0 < W) :
    let R := P/W
    let Z := R-U/D-V/D+1
    let A := (R-h)*(V/D-1)-h*Z
    let B := (R-h)*(U/D-1)-h*Z
    let z := P*D-W*(U+V-D)
    let a := (P-h*W)*(V-D)-h*z
    let b := (P-h*W)*(U-D)-h*z
    (W*D)*Z=z ∧ (W*D)*A=a ∧ (W*D)*B=b ∧
    (W*D)^2*(A*B-h*Z^2)=a*b-h*z^2 := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem midpoint (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a*b=c^2) :
    0 ≤ a+b-2*c := by
  by_contra! hn
  have hh : 0 < (2*c-(a+b))*(2*c+(a+b)) := mul_pos (by linarith) (by linarith)
  nlinarith [sq_nonneg (a-b)]

#print axioms pair_sum
#print axioms pair_nonneg
#print axioms pick
#print axioms normalize
#print axioms midpoint
end TwoChoices
