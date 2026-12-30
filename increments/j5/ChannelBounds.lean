import BudgetPhysical
/-! Scalar test function in U711. Its linear branch meets the
square-root branch at the same parameter g. -/
noncomputable section
open scoped Real
namespace Qutrit.U711

def envelope (g p q : ℝ) : ℝ :=
  if g ≤ p then 2 * (√p*√q) * √(g*(1-g)) else p*(1-g)+q*g

theorem positive_two {u v h : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hh : h^2 ≤ u*v)
    (r s : ℝ) : 2*h*r*s ≤ u*r^2+v*s^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg r) (sq_nonneg s)),
    sq_nonneg (u*r^2-v*s^2)]

theorem supported {a b g k l : ℝ} (hat : a ≤ 1) (hbp : 0 < b) (hbt : 2*b ≤ 1-b^2)
    (hgl : 1/2 ≤ g) (hgh : g ≤ 1)
    (hl : l ≤ capRow a b) (hk : k ≤ l)
    (hd : coupling a b g ^ 2 ≤ (capRow a b-k)*(1-l))
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1) :
    (1-a)*((1-b^2)*p + 2*b*envelope g p q) + (k*p+l*q) ≤ 1 := by
  have ha : 0 ≤ 1-a := sub_nonneg.mpr hat
  have hb := hbp
  have hg : 0 ≤ g := by linarith [hgl]
  have hg' : 0 ≤ 1-g := sub_nonneg.mpr hgh
  have hA : 0 ≤ 1-b^2 := by linarith [hbt]
  have htt : 0 ≤ 1-l := by unfold capRow at hl; linarith [mul_nonneg ha hA]
  have hh := positive_two (sub_nonneg.mpr (hk.trans hl)) htt hd
  rw [envelope]
  split
  · have he := hh (√p) (√q)
    rw [Real.sq_sqrt hp,Real.sq_sqrt hq] at he
    unfold capRow coupling at he
    linarith only [he,hs]
  next hgp =>
    have he := hh (√g) (√(1-g))
    rw [Real.sq_sqrt hg,Real.sq_sqrt hg',coupling] at he
    have ht : 0 ≤ g*(1-g) := mul_nonneg hg hg'
    have hi : 2*((1-a)*(2*b)*√(g*(1-g)))*√g*√(1-g) = 2*(1-a)*(2*b)*(g*(1-g)) := by
      rw [mul_assoc _ (√g),← Real.sqrt_mul hg]
      linarith only [congrArg (fun t => (1-a)*(2*b)*t) (Real.sq_sqrt ht)]
    have hg0 : 0 < g := by linarith [hgl]
    have h0 : (1-a)*(2*b*g)+l ≤ 1 := by
      unfold capRow at hl
      linarith only [hl,mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (by positivity : 0 ≤ 2*b) hgh).trans hbt) ha]
    have h1 : (1-a)*((1-b^2)*g+2*b*(2*g*(1-g))) + (k*g+l*(1-g)) ≤ 1 := by
      unfold capRow at he
      linarith only [he,hi]
    have heq : q = 1-p := by linarith
    rw [heq]
    apply le_of_mul_le_mul_left _ hg0
    linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr (le_of_not_ge hgp)),
      mul_le_mul_of_nonneg_left h1 hp]

theorem majorant {g p q : ℝ} (hg : 1/2 ≤ g) (hg1 : g ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : q ≤ p) (hs : p+q = 1) :
    ∃ u v : ℝ, q ≤ v ∧ v ≤ u ∧ u ≤ p ∧ p*q ≤ u*v ∧
      (1-g)*u + g*v = envelope g p q ∧ (g = 1/2 → u = v) := by
  unfold envelope
  split
  next h =>
    by_cases hh : g = 1
    · have hq' : q = 0 := by linarith
      exact ⟨p,q,le_rfl,hpq,le_rfl,le_rfl,by simp [hh,hq'],by intro h1; linarith⟩
    have hg0 : 0 < g := by linarith
    have hg' : 0 < 1-g := sub_pos.mpr (hg1.lt_of_ne hh)
    let u := √(p*q*g/(1-g))
    let v := √(p*q*(1-g)/g)
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hv : 0 ≤ v := Real.sqrt_nonneg _
    have hu2 : u^2 = p*q*g/(1-g) := Real.sq_sqrt (by positivity)
    have hv2 : v^2 = p*q*(1-g)/g := Real.sq_sqrt (by positivity)
    have he : p*(1-g) ≥ q*g := by nlinarith
    have h1 : q ≤ v := by
      apply le_of_sq_le_sq _ hv
      rw [hv2,le_div_iff₀ hg0]; linarith only [mul_le_mul_of_nonneg_left he hq]
    have h2 : v ≤ u := by
      apply le_of_sq_le_sq _ hu
      rw [hu2,hv2,div_le_div_iff₀ hg0 hg']
      have hsq : (1-g)^2 ≤ g^2 := by linarith
      linarith only [mul_le_mul_of_nonneg_left hsq (mul_nonneg hp hq)]
    have h3 : u ≤ p := by
      apply le_of_sq_le_sq _ hp
      rw [hu2,div_le_iff₀ hg']; linarith only [mul_le_mul_of_nonneg_left he hp]
    have h4 : p*q ≤ u*v := by
      apply le_of_sq_le_sq _ (mul_nonneg hu hv)
      rw [mul_pow u v,hu2,hv2]
      apply le_of_eq; field_simp
    refine ⟨u,v,h1,h2,h3,h4,?_,?_⟩
    · have he1 : (1-g)*u = √p*√q*√(g*(1-g)) := by
        apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
        rw [mul_pow,hu2,mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq,
          Real.sq_sqrt (by positivity : 0 ≤ g*(1-g))]
        field_simp
      have he2 : g*v = √p*√q*√(g*(1-g)) := by
        apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
        rw [mul_pow,hv2,mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq,
          Real.sq_sqrt (by positivity : 0 ≤ g*(1-g))]
        field_simp
      linarith only [he1,he2]
    · intro hg2
      unfold u v
      rw [hg2]; norm_num
  next h =>
    exact ⟨p,q,le_rfl,hpq,le_rfl,le_rfl,by ring,by intro he; linarith⟩

#print axioms majorant
#print axioms supported
end Qutrit.U711
