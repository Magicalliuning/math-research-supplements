import Weights
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

/-! Finite scalar array estimates for U117 (17)–(20).
Indices may label all entries in two different local eigenbases. -/
noncomputable section
namespace Qutrit.U117

theorem corner_interp {G L x y : ℝ} (hg : 0 < G) (hl : 0 < L)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    G/(L+G) * (x+y - 2*G/(L+2*G)*(x*y)) ≤ G*(x+y)/(L+G*(x+y)) := by
  have hx0 := sub_nonneg.mpr hx'
  have hy0 := sub_nonneg.mpr hy'
  have hp : 0 ≤ G * (L*(x*(1-x)+y*(1-y)) + 2*G*(x+y)*(1-x)*(1-y)) := by positivity
  have h1 : 0 < L+G := by positivity
  have h2 : 0 < L+2*G := by positivity
  have h3 : 0 < L+G*(x+y) := by positivity
  field_simp
  linarith only [hp]

variable {ι : Type} [Fintype ι]

theorem weighted_sum (x y u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    {T G L c H : ℝ} (ht : 0 < T) (hg : 0 < G) (hg' : G ≤ 1/2)
    (hl : 1/2 ≤ L) (he : L = 1-T*c^2) (htg : 3*G = 2*T*(1+G))
    (hj : 0 ≤ 1-∑ i, u i) (hh : 3*c^2/4 ≤ H) (hh' : H ≤ 1)
    (hb : (∑ i, (x i+y i)*u i) = 2*(H-(1-∑ i, u i)))
    (hq : (∑ i, (x i*y i)*u i) ≤ H^2) :
    (∑ i, u i / (L + G*(x i+y i))) ≤ 1 := by
  have hL : 0 < L := by linarith
  have h0 := weighted_floor ht hg hg' hl he htg hj hh hh' hb hq
  have hstep (i : ι) :
      G/(L+G) * ((x i+y i)*u i - (2*G/(L+2*G))*((x i*y i)*u i)) ≤
        u i - L*(u i/(L+G*(x i+y i))) := by
    have hh0 := mul_le_mul_of_nonneg_right
      (corner_interp hg hL (hx i).1 (hx i).2 (hy i).1 (hy i).2) (hu i)
    have hpos : 0 < L+G*(x i+y i) :=
      add_pos_of_pos_of_nonneg hL (mul_nonneg hg.le (add_nonneg (hx i).1 (hy i).1))
    have hid : u i - L*(u i/(L+G*(x i+y i))) =
        G*(x i+y i)/(L+G*(x i+y i))*u i := by field_simp; ring
    rw [hid]
    simpa only [sub_mul,mul_assoc] using hh0
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hstep i
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  rw [← div_mul_eq_mul_div] at h0
  apply le_of_mul_le_mul_left _ hL
  linarith only [h0,hsum,he]

theorem weighted_squares (d u v t : ι → ℝ)
    (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (ht : ∀ i, (t i)^2 ≤ u i*v i) (hs : (∑ i, u i / d i) ≤ 1) :
    (∑ i, t i)^2 ≤ ∑ i, d i*v i := by
  let r := ∑ i, t i
  have h (i : ι) : 2*r*t i ≤ d i*v i + r^2*(u i/d i) := by
    by_cases he : u i = 0
    · have h0 : t i = 0 := by
        have hh := ht i
        rw [he,zero_mul] at hh
        exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
      rw [he, h0, zero_div,mul_zero,mul_zero,add_zero]
      exact mul_nonneg (hd i).le (hv i)
    have hpos := (hu i).lt_of_ne (Ne.symm he)
    rw [← mul_div_assoc, ← sub_le_iff_le_add',le_div_iff₀ (hd i)]
    apply le_of_mul_le_mul_left _ hpos
    linarith only [mul_le_mul_of_nonneg_left (ht i) (sq_nonneg (d i)),
      sq_nonneg (r*u i-d i*t i)]
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at he
  have hupp := mul_le_mul_of_nonneg_left hs (sq_nonneg r)
  unfold r at *
  linarith

#print axioms weighted_sum
#print axioms weighted_squares
end Qutrit.U117
