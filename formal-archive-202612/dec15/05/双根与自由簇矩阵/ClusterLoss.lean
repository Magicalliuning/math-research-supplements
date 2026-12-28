import Mathlib

namespace ClusterLoss

theorem normalization (g k z h : ℝ) (a : g+k+(1+h)*z=1) :
    (g+h*z)+(k+h*z)+(1-h)*z=1 := by linarith

theorem total_mass (A D Z h : ℝ) :
    A-Z+(D-Z)+(1-h)*Z=A+D-(1+h)*Z := by ring

theorem support (A D Z h r t : ℝ) :
    let d := h*(1+t^2)+2*r*t
    (1-h)*(A-Z+t^2*(D-Z))+d*(A-Z+(D-Z)-(A+D-(1+h)*Z)) =
    (1-h)*(A-(1+h)*Z+t^2*(D-(1+h)*Z)-2*r*t*Z) := by
  dsimp
  ring

theorem covariance (m S u : ℝ) :
    (m-u)-m*(1-S)=m*S-u := by ring

theorem square_bound (g k z r t c : ℝ)
    (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hc : 0 ≤ c) (hprod : (r*z)^2 ≤ c^2*(g*k)) :
    (1-c)*(g+t^2*k) ≤ g+t^2*k-2*r*t*z := by
  have hsq : (2*r*t*z)^2 ≤ (c*(g+t^2*k))^2 := by
    calc
      _ = 4*t^2*(r*z)^2 := by ring
      _ ≤ 4*t^2*(c^2*(g*k)) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg (c*(g-t^2*k))]
  have h1 : 2*r*t*z ≤ c*(g+t^2*k) :=
    le_of_sq_le_sq hsq (by positivity)
  linarith

theorem payment (L g k t h r δ Q : ℝ) (hL : 0 ≤ L)
    (hg : L ≤ g) (hk : L ≤ k) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hd : 0 < δ) (hQ : δ*(g+t^2*k) ≤ Q) :
    δ*((h*(1+t^2)+2*r*t)*L) ≤ (h+r)*Q := by
  have a : h*(1+t^2)+2*r*t ≤ (h+r)*(1+t^2) := by
    nlinarith only [mul_nonneg hr (sq_nonneg (1-t))]
  have b : (1+t^2)*L ≤ g+t^2*k := by
    nlinarith only [hg, mul_le_mul_of_nonneg_left hk (sq_nonneg t)]
  calc
    _ ≤ δ*(((h+r)*(1+t^2))*L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a hL) hd.le
    _ = (h+r)*(δ*((1+t^2)*L)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left b hd.le).trans hQ) (by positivity)

theorem threshold (b m h r δ : ℝ) (hh : 0 ≤ h) (hr : 0 ≤ r) (hd : 0 < δ)
    (hb : b ≤ 1) (hm : 0 ≤ m) (hs : (h+r)/(h+r+δ) ≤ b) :
    (1-m)*(h+r)*(1-b) ≤ δ*b := by
  have a := (div_le_iff₀ (show 0 < h+r+δ by positivity)).mp hs
  have k : 0 ≤ m*(h+r)*(1-b) := by have := sub_nonneg.mpr hb; positivity
  linarith


def Valid (h G H Z : ℝ) : Prop :=
  0 ≤ G ∧ 0 ≤ H ∧ 0 ≤ Z ∧ h*Z^2 ≤ G*H ∧ G+H+(1+h)*Z ≤ 1

def nextVal (h G Z g z : ℝ) : ℝ :=
  (G+(1+h)*Z)*(g+(1+h)*z)-(1+h)*Z*z

theorem next_lower (h G Z g z : ℝ)
    (hh : 0 ≤ h) (hG : 0 ≤ G) (hZ : 0 ≤ Z) (hg : 0 ≤ g) (hz : 0 ≤ z) :
    G*z ≤ nextVal h G Z g z := by
  unfold nextVal
  have a : 0 ≤ G*g+(1+h)*Z*g+h*G*z+(1+h)*h*Z*z := by positivity
  linarith only [a]

theorem insert_label (h G H Z g k z : ℝ)
    (hh : 0 ≤ h) (hb : h ≤ 1) (h0 : Valid h G H Z)
    (hg : 0 ≤ g) (hk : 0 ≤ k) (hz : 0 ≤ z)
    (s : g+k+(1+h)*z = 1) (hm : h*z^2 ≤ g*k) :
    Valid h (nextVal h G Z g z) (nextVal h H Z k z) (Z*z) ∧
    nextVal h G Z g z + nextVal h H Z k z + (1+h)*(Z*z)
      ≤ G+H+(1+h)*Z - (1-h)*h*Z*z := by
  obtain ⟨hG,hH,hZ,hM,hS⟩ := h0
  have l := next_lower h G Z g z hh hG hZ hg hz
  have r := next_lower h H Z k z hh hH hZ hk hz
  have lt := le_trans (mul_nonneg hG hz) l
  have rt := le_trans (mul_nonneg hH hz) r
  have hs : 2*h*Z*z ≤ G*k+H*g := by
    have hp := mul_le_mul hM hm (by positivity) (by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hp, sq_nonneg (G*k-H*g)]
  have sd : nextVal h G Z g z + nextVal h H Z k z + (1+h)*(Z*z)
      ≤ G+H+(1+h)*Z - (1-h)*h*Z*z := by
    unfold nextVal
    linarith only [hs, congrArg (fun u : ℝ => (G+H+(1+h)*Z)*u) s]
  refine ⟨⟨lt,rt,mul_nonneg hZ hz,?_,?_⟩,sd⟩
  · calc
      _ = h*Z^2*z^2 := by ring
      _ ≤ G*H*z^2 := mul_le_mul_of_nonneg_right hM (sq_nonneg z)
      _ = (G*z)*(H*z) := by ring
      _ ≤ _ := mul_le_mul l r (mul_nonneg hH hz) lt
  · have a : 0 ≤ (1-h)*h*Z*z :=
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) hh) hZ) hz
    linarith only [sd,hS,a]

theorem payment_from_valid (G H Z g k t h r δ Q : ℝ)
    (h0 : Valid h G H Z)
    (hg : 1-(G+H+(1+h)*Z) ≤ g) (hk : 1-(G+H+(1+h)*Z) ≤ k)
    (hr : 0 ≤ r) (hh : 0 ≤ h) (hd : 0 < δ) (hQ : δ*(g+t^2*k) ≤ Q) :
    δ*((h*(1+t^2)+2*r*t)*(1-(G+H+(1+h)*Z))) ≤ (h+r)*Q :=
  payment _ _ _ _ _ _ _ _ (sub_nonneg.mpr h0.2.2.2.2) hg hk hr hh hd hQ

theorem missing_product :
    let h : ℝ := 1/2
    let z : ℝ := 2/3
    (1+h)*z=1 ∧ 0 < h*z^2 ∧ 1 < nextVal h 0 z 0 z + nextVal h 0 z 0 z + (1+h)*(z*z) := by
  norm_num [nextVal]

#print axioms next_lower
#print axioms insert_label
#print axioms payment_from_valid
#print axioms missing_product
#print axioms normalization
#print axioms total_mass
#print axioms support
#print axioms covariance
#print axioms square_bound
#print axioms payment
#print axioms threshold
end ClusterLoss
