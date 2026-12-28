import Mathlib

namespace SiteBound

theorem identities (x y T a b q h m z g : ℝ)
    (hq : 0 < q) (hq' : q+h=1) (hy : y=(1-x)*b+T)
    (hm : (1-h*x)*m=(1-x)*(a+b)+q*T)
    (hz : m=a+b+q*z) (hg : g=a-h*z) :
    T-x*m=(1-x)*z ∧ m-y=(1-x)*g := by
  have hw : T-x*m=(1-x)*z := by
    apply mul_left_cancel₀ hq.ne'
    linarith only [hm,congrArg (fun u : ℝ => u*m*x) hq',
      congrArg (fun u : ℝ => u*(1-x)) hz]
  refine ⟨hw, ?_⟩
  linarith only [hy,hw,congrArg (fun u : ℝ => u*(1-x)) hz,
    congrArg (fun u : ℝ => u*(1-x)) hg,congrArg (fun u : ℝ => u*(1-x)*z) hq']

theorem leaf (p c u m h L : ℝ) :
    p*(1-L*c)-h*(L*p*c-L*u*m)
      = p-L*p*((1+h)*c-h*u)+L*h*u*(m-p) := by ring

theorem activation (b q : ℝ) (hb : 0 ≤ b) (hq : 0 < q) :
    b/(1+b) ≤ (Real.exp (q*b)-1)/(Real.exp (q*b)-1+q) := by
  have a : q*b ≤ Real.exp (q*b)-1 := by linarith [Real.add_one_le_exp (q*b)]
  apply (div_le_div_iff₀ (by positivity)
    (by linarith [mul_nonneg hq.le hb] : 0 < Real.exp (q*b)-1+q)).mpr
  linarith only [a]

theorem scalar (b C D h L : ℝ) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hc : 0 ≤ C) (hc' : C ≤ 1) (hd : 0 ≤ D) (hl : b/(1+b) ≤ L) :
    Real.exp (b*((1+h)*C-h*D))*(1-C*L) ≤ Real.exp ((1+h)*b)/(1+b) := by
  let X := b*((1+h)*C-h*D)
  have h1 : (1-C*L)*(1+b) ≤ 1+(1-C)*b := by
    have hl' := (div_le_iff₀ (by positivity : 0 < 1+b)).mp hl
    linarith only [mul_le_mul_of_nonneg_left hl' hc]
  have h2 : 1+(1-C)*b ≤ Real.exp ((1+h)*b-X) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold X
    linarith only [mul_nonneg (mul_nonneg hh (sub_nonneg.mpr hc')) hb,
      mul_nonneg (mul_nonneg hh hd) hb]
  apply (le_div_iff₀ (by positivity : 0 < 1+b)).mpr
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos X).le)
  rw [←Real.exp_add,add_sub_cancel]

theorem product_bound (h z g k B D γ : ℝ)
    (hh : 0 < h) (hz : 0 ≤ z) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hc : 0 ≤ γ) (h1 : h*z ≤ B*g) (h2 : h*z ≤ D*k)
    (hab : γ*(B*D) ≤ h^2) : γ*z^2 ≤ g*k := by
  have a := mul_le_mul h1 h2 (mul_nonneg hh.le hz) ((mul_nonneg hh.le hz).trans h1)
  apply le_of_mul_le_mul_left _ (pow_pos hh 2)
  linarith only [mul_le_mul_of_nonneg_left a hc,
    mul_le_mul_of_nonneg_right hab (mul_nonneg hg hk)]

#print axioms identities
#print axioms leaf
#print axioms activation
#print axioms scalar
#print axioms product_bound
end SiteBound
