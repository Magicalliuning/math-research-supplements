import Mathlib
namespace E86Proxy
open Finset

theorem root_loss (a x b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hb : b ≤ 1) :
    a - a*(1-x) + b - 1 ≤ a*(x*b) := by
  have hx' : a*x ≤ 1 := (mul_le_of_le_one_left hx.1 ha.2).trans hx.2
  linarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hb)]

theorem intersection (h a b x y z w : ℝ)
    (hh : h ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1)
    (hz : z=0 ∨ z=1) (hw : w=0 ∨ w=1) (hs : x*y*z*w=0) :
    h*(x*a)*(y*b) ≤ a*(1-z) + b*(1-w) := by
  have h₁ := mul_le_of_le_one_right (mul_nonneg hh.1 ha.1) hb.2
  have h₂ := mul_le_of_le_one_left ha.1 hh.2
  have h₃ := mul_le_of_le_one_left hb.1 ((mul_le_of_le_one_left ha.1 hh.2).trans ha.2)
  have h₄ := ha.1
  have h₅ := hb.1
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;>
    norm_num at * <;> linarith

theorem count_pairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℝ) (u : ι → ℝ) (c : ι → ι → ℝ)
    (diag : ∀ i, h*u i*u i ≤ 1)
    (off : ∀ i j, i ≠ j → h*u i*u j ≤ c i j+c j i)
    (zero : ∀ i, c i i = 0) :
    h*(∑ i, u i)^2 ≤ (Fintype.card ι:ℝ) + 2*(∑ i, ∑ j, c i j) := by
  have bound (i j : ι) : h*u i*u j ≤ (if i=j then (1:ℝ) else 0) + c i j+c j i := by
    by_cases he : i=j
    · subst j; simp [zero, diag]
    · simpa [he] using off i j he
  have hs := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => bound i j
  simp only [← mul_sum, sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const,
    card_univ, nsmul_eq_mul, mul_one] at hs
  have he : (∑ i, ∑ j, c j i) = ∑ i, ∑ j, c i j := sum_comm
  rw [he] at hs
  have he' : (∑ i, h*u i*(∑ j, u j)) = h*(∑ j, u j)^2 := by
    rw [← sum_mul, ← mul_sum]; ring
  linarith

theorem normalize (n z e a : ℝ) (hn : 0 < n)
    (hs : z^2 ≤ a*(n + 2*n*(n-1)*e)) :
    (z/n)^2 ≤ a*(1/n+2*((n-1)/n)*e) := by
  rw [div_pow, div_le_iff₀ (by positivity)]
  calc
    _ ≤ a*(n + 2*n*(n-1)*e) := hs
    _ = _ := by field_simp

theorem projection (q y : ℝ) :
    (q-y)^2 - q*(1-y) = (q-1)*(q-y) + (y^2-y) := by ring

theorem averaged_projection {ι : Type*} [Fintype ι] (w q y : ι → ℝ)
    (hy : ∀ i, (y i)^2 = y i)
    (hm : (∑ i, w i * ((q i-1)*(q i-y i))) = 0) :
    (∑ i, w i * (q i-y i)^2) = ∑ i, w i * (q i*(1-y i)) := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub, projection, hy, sub_self, add_zero]
  exact hm

theorem positive_gap (a e : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e)
    (h : (max (2*a-1-e) 0)^2 ≤ 2*a*e) :
    2*a-1 ≤ e+Real.sqrt (2*a*e) := by
  have hs : 0 ≤ 2*a*e := by positivity
  nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg (2*a*e),
    le_max_left (2*a-1-e) 0, le_max_right (2*a-1-e) 0]

theorem lower_variance (p V : ℝ) (hp : 1/2 ≤ p) (hv : 0 ≤ V)
    (h : 2*p-1 ≤ V + Real.sqrt (2*p*V)) :
    (Real.sqrt (5*p-2)-Real.sqrt p)^2/2 ≤ V := by
  have hp' : 0 ≤ p := by linarith
  have h₀ : 0 ≤ 5*p-2 := by linarith
  have h₁ := Real.sq_sqrt hp'
  have h₂ := Real.sq_sqrt h₀
  have h₃ := Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hv)
  rw [show 2*p*V = p*(2*V) by ring, Real.sqrt_mul hp'] at h
  have h₄ : Real.sqrt (5*p-2) ≤ Real.sqrt p+Real.sqrt (2*V) := by
    nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg (2*V)]
  have h₅ := Real.sqrt_le_sqrt (show p ≤ 5*p-2 by linarith)
  nlinarith [Real.sqrt_nonneg (2*V)]

end E86Proxy

#print axioms E86Proxy.root_loss
#print axioms E86Proxy.intersection
#print axioms E86Proxy.count_pairs
#print axioms E86Proxy.normalize
#print axioms E86Proxy.projection
#print axioms E86Proxy.averaged_projection
#print axioms E86Proxy.positive_gap
#print axioms E86Proxy.lower_variance
