import Mathlib

/- Scalar and local combinatorial checks for complementary thresholds.
The global random embedding and the passage to entropy are in the note. -/
namespace E86Threshold
open Finset
variable {ι : Type*}

theorem opposite_cap (a b c d : ℝ) :
    max (min a c + min b d - 1) 0 ≤ max (a+d-1) 0 ∧
    max (min a c + min b d - 1) 0 ≤ max (c+b-1) 0 := by
  constructor
  · exact max_le_max (sub_le_sub (add_le_add (min_le_left _ _) (min_le_right _ _)) le_rfl) le_rfl
  · exact max_le_max (sub_le_sub (add_le_add (min_le_right _ _) (min_le_left _ _)) le_rfl) le_rfl

theorem cubic_price (l u w q r e₁ e₂ : ℝ)
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hu : l ≤ u) (hw : l ≤ w)
    (hq : 0 ≤ q) (ha : u^2*q ≤ 2*e₁)
    (hb : w ≤ q+r) (hc : r^2 ≤ 2*e₂) :
    l^3 ≤ 4*e₁+2*e₂ := by
  have hq' : l^2*q ≤ 2*e₁ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu 2) hq).trans ha
  have ht := mul_le_mul_of_nonneg_left (hw.trans hb) (sq_nonneg l)
  have hp := mul_le_mul_of_nonneg_right hl' (pow_nonneg hl 3)
  nlinarith only [hq', ht, hp, hc, sq_nonneg (l^2-r)]

theorem trim (l h : ℝ) (hl : 0 ≤ l) (hh : 0 ≤ h) :
    27*h^2*max (l-h) 0 ≤ 4*l^3 := by
  rcases le_total 0 (l-h) with ha|ha
  · rw [max_eq_left ha]
    have hb := mul_nonneg (sq_nonneg (2*l-3*h))
      (show 0 ≤ l+3*h by linarith)
    linarith only [hb]
  · rw [max_eq_right ha, mul_zero]
    positivity

theorem trim_cost (h d c e : ℝ) (hh : 0 < h)
    (ha : 27*h^2*d ≤ 4*c) (hb : c ≤ 12*e) :
    d ≤ 16*e/(9*h^2) := by
  apply (le_div_iff₀ (by positivity : 0 < 9*h^2)).mpr
  linarith only [ha,hb]

theorem information_cost (t h j d e : ℝ)
    (hh : 0 < h) (he : 0 ≤ e)
    (ha : t-h ≤ j+d) (hb : d^2 ≤ 16*e/(9*h^2)) :
    t ≤ j+h+4*Real.sqrt e/(3*h) := by
  have hc := (le_div_iff₀ (by positivity : 0 < 9*h^2)).mp hb
  have hle : d*(3*h) ≤ 4*Real.sqrt e := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hc, Real.sq_sqrt he]
  have ht := (le_div_iff₀ (by positivity : 0 < 3*h)).mpr hle
  linarith

theorem good_scale (t j d e : ℝ) (ht : 0 < t)
    (ha : t-t/4 ≤ j+d) (hb : d^2 ≤ 16*e/(9*(t/4)^2))
    (hc : e ≤ 9*t^4/4096) :
    t/2 ≤ j ∧ t^2/2 ≤ (t-t/4)^2 - d^2 := by
  have hh := (le_div_iff₀ (by positivity : 0 < 9*(t/4)^2)).mp hb
  have hw : d^2 ≤ (t/4)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < t^2 by positivity)
    linarith only [hh,hc]
  have hv : d ≤ t/4 := le_of_sq_le_sq hw (by positivity)
  constructor <;> linarith

theorem weighted_square (s : Finset ι) (p f : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∑ i ∈ s, p i = 1) :
    (∑ i ∈ s, p i * f i)^2 ≤ ∑ i ∈ s, p i * (f i)^2 := by
  let m := ∑ i ∈ s, p i * f i
  have h : 0 ≤ ∑ i ∈ s, p i * (f i - m)^2 :=
    sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  have e : (∑ i ∈ s, p i * (f i - m)^2) =
      (∑ i ∈ s, p i * (f i)^2) - 2*m*(∑ i ∈ s, p i * f i) +
      m^2 * (∑ i ∈ s, p i) := by
    have h₁ : 2*m*(∑ i ∈ s, p i * f i) = ∑ i ∈ s, 2*m*(p i * f i) :=
      Finset.mul_sum _ _ _
    have h₂ : m^2 * (∑ i ∈ s, p i) = ∑ i ∈ s, m^2 * p i :=
      Finset.mul_sum _ _ _
    rw [h₁, h₂, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, ht] at h
  change 0 ≤ (∑ i ∈ s, p i * (f i)^2) - 2*m*m + m^2*1 at h
  change m^2 ≤ _
  linarith

theorem weighted_cube (s : Finset ι) (p f : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∑ i ∈ s, p i = 1)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, p i * f i)^3 ≤ ∑ i ∈ s, p i * (f i)^3 := by
  let m := ∑ i ∈ s, p i * f i
  have hm : 0 ≤ m := sum_nonneg fun i hi => mul_nonneg (hp i hi) (hf i hi)
  have ht' : 3*m^2*(∑ i ∈ s, p i * f i) ≤
      (∑ i ∈ s, p i * (f i)^3) + 2*m^3*(∑ i ∈ s, p i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hn := mul_nonneg (hp i hi)
      (mul_nonneg (sq_nonneg (f i - m)) (add_nonneg (hf i hi) (by positivity : 0 ≤ 2*m)))
    linarith only [hn]
  rw [ht] at ht'
  change 3*m^2*m ≤ (∑ i ∈ s, p i * (f i)^3) + 2*m^3*1 at ht'
  change m^3 ≤ _
  linarith

theorem packing_tangent (z h : ℕ) :
    2*(h : ℝ)*z - (h : ℝ)*(h+1) ≤ (z : ℝ)*(z-1) := by
  by_cases hh : z ≤ h
  · have hn : (z : ℝ) ≤ h := by exact_mod_cast hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (h:ℝ)+1-z by linarith)]
  · have hn : (h : ℝ)+1 ≤ z := by exact_mod_cast Nat.lt_of_not_ge hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (z:ℝ)-h by linarith)]

theorem extension_price (r h l b z δ : ℝ) (hr : 1 ≤ r)
    (ha : 2*h*(r*l)-h*(h+1) ≤ r*(r-1)*z)
    (hb : z ≤ b+δ) :
    2*h*r*l - h*(h+1) ≤ r*(r-1)*(b+δ) := by
  have hw := mul_le_mul_of_nonneg_left hb (show 0 ≤ r*(r-1) by nlinarith)
  linarith

def rowA (special : Bool) (u v : ℕ) : Prop :=
  u % 2 = 0 ∨ (special = true ∧ v % 2 = 0)
def rowB (u v : ℕ) : Prop := ((u+1)/2 + v) % 2 = 0

theorem ordinary_flip (u v : ℕ) :
    rowA false (u+1) v ↔ ¬ rowA false u v := by
  simp [rowA]
  omega

theorem second_flip (u v : ℕ) :
    rowB u (v+1) ↔ ¬ rowB u v := by
  unfold rowB
  omega

theorem marker (u v : ℕ) :
    (rowB (u+1) v ↔ ¬rowB u v) ↔ rowA false u v := by
  simp [rowB, rowA]
  omega

theorem mixed_square (special : Bool) (u v : ℕ) :
    ¬(rowA special u v ∧ rowA special u (v+1) ∧ rowB u v ∧ rowB (u+1) v) := by
  unfold rowA rowB
  omega

theorem density (a b : ℝ) :
    (a-1)/2+3/4+b/2 = (a+b)/2+1/4 := by ring

theorem binary_cost (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    p * |1-p| + (1-p) * |0-p| = 2*p*(1-p) ∧
    p*(1-p) ≤ p ∧ p*(1-p) ≤ 1-p := by
  rw [abs_of_nonneg (sub_nonneg.mpr hp'), zero_sub, abs_neg, abs_of_nonneg hp]
  exact ⟨by ring, by nlinarith, by nlinarith⟩

theorem obstruction (m a ρ h : ℝ)
    (hm : 1/4 - h - 8*ρ ≤ m) (ha : a ≤ 16*ρ) :
    1/16 - h/2 - 20*ρ ≤ m^2 - a := by
  nlinarith [sq_nonneg (m-1/4)]

theorem five_obstruction (l b δ ρ h : ℝ)
    (hl : 1/4-h-4*ρ ≤ l) (hb : b ≤ 8*ρ)
    (he : 2*1*5*l - 1*(1+1) ≤ 5*(5-1)*(b+δ)) :
    1/40 - h/2 - 10*ρ ≤ δ := by linarith

theorem selector_bias (g w b : ℝ)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hw : w ≤ g/4) (hb : g ≤ b) :
    g/2 ≤ (1-w)*b-w := by
  have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-w by linarith)
  have h' := mul_le_mul_of_nonneg_left hw hg
  nlinarith [mul_le_mul_of_nonneg_left hg' hg]

theorem missing_marker (m β p r : ℝ)
    (hm : 0 < m) (hb : 0 < β)
    (ha : p*(m*β)^2 ≤ r) (hc : r ≤ m*β*(1-β)) :
    p ≤ (1-β)/(m*β) := by
  have hmb := mul_pos hm hb
  apply (le_div_iff₀ hmb).mpr
  apply le_of_mul_le_mul_right _ hmb
  linarith

theorem selector_overhead (d z g : ℝ)
    (hd : 0 < d) (hg : 0 ≤ g) (hs : z ≤ d*g/4) (hz : 0 ≤ z)
    (ha : z ≤ d) :
    g/8 ≤ (d*(g/2)-z)/(d+z) := by
  apply (le_div_iff₀ (by positivity : 0 < d+z)).mpr
  linarith [mul_le_mul_of_nonneg_right ha hg]

theorem cross_mask (χ w : ℝ) (hh : χ = -1) (hw : 0 ≤ w) :
    0 ≤ -(1/2 : ℝ) * (χ*w) := by
  rw [hh]
  linarith

theorem risk_transfer (old₁ old₂ best₁ best₂ e drift : ℝ)
    (h₁ : old₁ ≤ old₂+drift) (h₂ : best₂ ≤ best₁+drift)
    (h₃ : old₂-best₂ = e) :
    old₁-best₁ ≤ e+2*drift := by linarith

theorem label_price (l e e₁ e₂ δ : ℝ)
    (hl : l ≤ 4*e₁+2*e₂)
    (h₁ : e₁ ≤ 2*e+2*δ) (h₂ : e₂ ≤ 2*e+2*δ) :
    l ≤ 12*(e+δ) := by linarith

theorem subset_budget (n s p ps comp a c δ h : ℝ)
    (hs : 0 < s) (hd : n*p = s*ps+comp)
    (hc : comp ≤ (n-s)*a+c*n*δ+h) :
    a-(n*(a-p+c*δ)+h)/s ≤ ps := by
  rw [sub_le_comm]
  apply (le_div_iff₀ hs).mpr
  linarith

theorem cut_telescope (u v g : ℝ)
    (hg : 0 ≤ g) (hg' : g ≤ 1) :
    (u-v)*g ≤ max (u-v) 0 ∧ (v-u)*g ≤ max (v-u) 0 := by
  constructor
  · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hg).trans
      (mul_le_of_le_one_right (le_max_right _ _) hg')
  · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hg).trans
      (mul_le_of_le_one_right (le_max_right _ _) hg')

#print axioms opposite_cap
#print axioms cubic_price
#print axioms trim
#print axioms trim_cost
#print axioms information_cost
#print axioms good_scale
#print axioms weighted_square
#print axioms weighted_cube
#print axioms packing_tangent
#print axioms extension_price
#print axioms ordinary_flip
#print axioms second_flip
#print axioms marker
#print axioms mixed_square
#print axioms density
#print axioms binary_cost
#print axioms obstruction
#print axioms five_obstruction
#print axioms selector_bias
#print axioms missing_marker
#print axioms selector_overhead
#print axioms cross_mask
#print axioms risk_transfer
#print axioms label_price
#print axioms subset_budget
#print axioms cut_telescope
end E86Threshold
