import Mathlib

/-! Algebra for two probe edges in finite random-cluster networks. -/
namespace CycleFlows

def mass (l a b n j : ℝ) := l + a + b + n + j
def k (q l a b n j u v : ℝ) :=
  mass l a b n j - (1-q)*(u*(l+a) + v*(l+b) + u*v*(j-(1-q)*l))
def residual (q l a b n j u v : ℝ) :=
  n + (1-u)*a + (1-v)*b + (1-u*v)*j + ((1-u)*(1-v)+q*(1-u*v))*l

theorem base_det (l a b n j : ℝ) :
    l * mass l a b n j - (l+a)*(l+b) = l*n-a*b+l*j := by
  unfold mass
  ring

theorem characteristic (q p s l j : ℝ) :
    j^2 - (1+j-(1-q)*l)*j + (j-(1-q)*(l-p*s)) =
      -(1-q)*(l-p*s-j*l) := by ring

theorem probe_mass (q l a b n j u v : ℝ) :
    k q l a b n j u v = l*(1-(1-q)*u)*(1-(1-q)*v)
      + a*(1-(1-q)*u) + b*(1-(1-q)*v) + n + j*(1-(1-q)*u*v) := by
  unfold k mass
  ring

theorem cyc_det (q l a b n j u v : ℝ) :
    (q*l+j) * k q l a b n j u v -
    q*(l+a+v*(j-(1-q)*l))*(l+b+u*(j-(1-q)*l)) =
    q*(l*n-a*b) + j*residual q l a b n j u v := by
  unfold k mass residual
  ring

theorem flow_det (q l a b n j u v t : ℝ) :
    ((q*l+j) + j*t) * k q l a b n j u v -
    q*(l+a+v*(j-(1-q)*l))*(l+b+u*(j-(1-q)*l)) =
    q*(l*n-a*b) + j*(residual q l a b n j u v + t*k q l a b n j u v) := by
  have H := cyc_det q l a b n j u v
  linear_combination H

theorem both_open (q l a b n j : ℝ) :
    n*(q^2*l + q*a + q*b + n + q*j) - (n+q*a)*(n+q*b) =
      q^2*(l*n-a*b) + q*n*j := by ring

theorem contact (q l a b n j u v : ℝ)
    (hq : 0 ≤ q) (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hj : 0 ≤ j) (hu : 0 ≤ u) (u1 : u ≤ 1) (v1 : v ≤ 1) :
    n ≤ residual q l a b n j u v := by
  have huv : 0 ≤ 1-u*v := sub_nonneg.mpr
    ((mul_le_of_le_one_right hu v1).trans u1)
  have su := sub_nonneg.mpr u1
  have sv := sub_nonneg.mpr v1
  unfold residual
  linarith only [mul_nonneg su ha, mul_nonneg sv hb, mul_nonneg huv hj,
    mul_nonneg (add_nonneg (mul_nonneg su sv) (mul_nonneg hq huv)) hl]

#print axioms base_det
#print axioms characteristic
#print axioms probe_mass
#print axioms cyc_det
#print axioms flow_det
#print axioms both_open
#print axioms contact
end CycleFlows
