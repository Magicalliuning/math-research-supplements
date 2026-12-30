import Geometry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace Pyramid
open Real

/-- A single prefix, in units of its terminal radius cubed. No maximizer is used. -/
structure Line where
  intercept : ℝ
  slope : ℝ
  nonneg : 0 ≤ slope
def Line.atZ (F : Line) (z : ℝ) := F.intercept + z*F.slope

theorem line_mono (F : Line) {z t : ℝ} (h : z ≤ t) : F.atZ z ≤ F.atZ t :=
  add_le_add_right (mul_le_mul_of_nonneg_right h F.nonneg) _

/-- An interpolation certificate only needs upper bounds on the two knots. -/
theorem chord (F : Line) (L R p q w s : ℝ)
    (hl : F.atZ L ≤ p) (hr : F.atZ R ≤ q)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hs : s ≤ (1-w)*L+w*R) :
    F.atZ s ≤ (1-w)*p+w*q := by
  apply (line_mono F hs).trans
  have ha := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hw')
  have hb := mul_le_mul_of_nonneg_left hr hw
  unfold Line.atZ at *
  linarith only [ha,hb]

/-- Integer interpolation including the right endpoint. D is the fixed-point
denominator, M the last knot. t is the knot index multiplied by D. -/
theorem knot_bound (F : Line) (D M i f t p q U : ℤ) (s : ℝ)
    (hd : 0 < D) (hm : 0 < M) (hf : 0 ≤ f) (hf' : f ≤ D)
    (ht : t = i*D+f)
    (hx : s ≤ (t:ℝ)/(D*M:ℝ))
    (hl : F.atZ ((i:ℝ)/M) ≤ (p:ℝ)/D)
    (hr : F.atZ (((i:ℝ)+1)/M) ≤ (q:ℝ)/D)
    (hceil : p*(D-f)+q*f ≤ U*D) :
    F.atZ s ≤ (U:ℝ)/D := by
  have hD : (0:ℝ) < D := by exact_mod_cast hd
  have hM : (0:ℝ) < M := by exact_mod_cast hm
  have hF : (0:ℝ) ≤ f := by exact_mod_cast hf
  have hfD : (f:ℝ) ≤ D := by exact_mod_cast hf'
  have hF' : (f:ℝ)/D ≤ 1 := (div_le_one hD).mpr hfD
  have hpp : (p:ℝ)*(D-f)+(q:ℝ)*f ≤ (U:ℝ)*D := by exact_mod_cast hceil
  have aux : s ≤ (1-(f:ℝ)/D)*((i:ℝ)/M)+((f:ℝ)/D)*(((i:ℝ)+1)/M) := by
    apply hx.trans_eq
    rw [ht]
    push_cast
    field_simp
    ring
  apply (chord F _ _ _ _ _ s hl hr (div_nonneg hF hD.le) hF' aux).trans
  field_simp
  linarith only [hpp]

/-- Normalization of a new fan triangle. P is the preceding sum at the
rescaled argument. -/
theorem wedge_step (P R r rho sn ca ct z : ℝ)
    (hR : 0 < R) (hp : 0 < rho) (hr : r = rho*R) :
    (P + R*r*sn*(-R*ca-r*ct+z*r))/r^3 =
      (P/R^3)/rho^3 + (sn/rho)*(z-ct-ca/rho) := by
  rw [hr]
  field_simp
  ring

noncomputable def nextLine (F : Line) (rho t ca ct : ℝ) (h : 0 < rho)
    (ht : 0 ≤ t) : Line where
  intercept := F.intercept/rho^3-t*(ct+ca/rho)
  slope := rho*F.slope/rho^3+t
  nonneg := by have := F.nonneg; positivity

theorem line_step (F : Line) (rho t ca ct z : ℝ) (h : 0 < rho) (ht : 0 ≤ t) :
    (nextLine F rho t ca ct h ht).atZ z =
    F.atZ (z*rho)/rho^3 + t*(z-ct-ca/rho) := by
  unfold Line.atZ nextLine
  simp only
  ring

noncomputable def divHi (a l u : ℝ) := a / (if 0 ≤ a then l else u)
noncomputable def divLo (a l u : ℝ) := a / (if 0 ≤ a then u else l)
noncomputable def mulHi (a l u : ℝ) := a * (if 0 ≤ a then u else l)

theorem signed_upper (a l d u : ℝ) (hl : 0 < l) (hd : l ≤ d) (hu : d ≤ u) :
    a / d ≤ divHi a l u := by
  unfold divHi
  split
  · exact div_le_div_of_nonneg_left (by assumption) hl hd
  · have ha : 0 ≤ -a := by linarith
    have he := div_le_div_of_nonneg_left ha (hl.trans_le hd) hu
    rw [neg_div,neg_div] at he
    linarith

theorem signed_lower (a l d u : ℝ) (hl : 0 < l) (hd : l ≤ d) (hu : d ≤ u) :
    divLo a l u ≤ a / d := by
  unfold divLo
  split
  · exact div_le_div_of_nonneg_left (by assumption) (hl.trans_le hd) hu
  · have ha : 0 ≤ -a := by linarith
    have he := div_le_div_of_nonneg_left ha hl hd
    rw [neg_div,neg_div] at he
    linarith

theorem signed_product (a l t u : ℝ) (hl : l ≤ t) (hu : t ≤ u) :
    a*t ≤ mulHi a l u := by
  unfold mulHi
  split
  · exact mul_le_mul_of_nonneg_left hu (by assumption)
  · exact mul_le_mul_of_nonpos_left hl (by linarith)

/-- This is the real interval operation, valid for every individual prefix. -/
theorem row_step (F : Line) (rho t ca ct z l u tl tu c C P W : ℝ)
    (hl : 0 < l) (hr : l ≤ rho) (hu : rho ≤ u)
    (ht : 0 ≤ t) (htl : tl ≤ t) (htu : t ≤ tu)
    (hc : c ≤ ca) (hC : C ≤ ct) (hz : 0 ≤ z)
    (hp : F.atZ (z*u) ≤ P) (hw : z-C-divLo c l u ≤ W) :
    (nextLine F rho t ca ct (hl.trans_le hr) ht).atZ z ≤
      divHi P (l^3) (u^3) + mulHi W tl tu := by
  rw [line_step]
  have hp' := (line_mono F (mul_le_mul_of_nonneg_left hu hz)).trans hp
  have hr' := hl.trans_le hr
  apply add_le_add
  · refine (div_le_div_of_nonneg_right hp' (by positivity : 0 ≤ rho^3)).trans ?_
    exact signed_upper _ _ _ _ (pow_pos hl 3) (by gcongr) (by gcongr)
  · have he := (signed_lower c l rho u hl hr hu).trans
       (div_le_div_of_nonneg_right hc hr'.le)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith : z-ct-ca/rho ≤ W) ht).trans
      (signed_product _ _ _ _ htl htu)

theorem turn_cell (a b d i j : ℝ)
    (ha : j*d ≤ a) (ha' : a ≤ (j+1)*d) (hb : i*d ≤ b)
    (hb' : b ≤ (i+1)*d) (hab : a ≤ b) (hpi : b ≤ π) (h0 : 0 ≤ a) :
    max 0 ((i-j-1)*d) ≤ b-a ∧ b-a ≤ min π ((i+1-j)*d) := by
  constructor
  · exact max_le (by linarith) (by linarith)
  · exact le_min (by linarith) (by linarith)

theorem end_step (F : Line) (s z Z S P : ℝ) (hz : 0 ≤ z) (hZ : z ≤ Z)
    (hs : 0 ≤ s) (hS : s ≤ S) (hp : F.atZ Z ≤ P) :
    F.atZ z + 3*z^2*s ≤ P + 3*Z^2*S := by
  exact add_le_add ((line_mono F hZ).trans hp) (by gcongr)

#print axioms line_mono
#print axioms chord
#print axioms knot_bound
#print axioms wedge_step
#print axioms line_step
#print axioms signed_upper
#print axioms signed_lower
#print axioms signed_product
#print axioms row_step
#print axioms turn_cell
#print axioms end_step
end Pyramid
