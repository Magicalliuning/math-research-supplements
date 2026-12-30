import Mathlib

/- Finite algebraic checks for transfer of a fixed local test.
The joint sampling, compactness, and martingale arguments are written out
in the companion notes. -/
namespace E86Propagation
open Finset
variable {ι : Type*}

/-- One and the same test controls all larger information increments. -/
theorem shared_score (t h delta b m a j : ℝ)
    (hm : t-h-delta ≤ m) (ha : a^2 ≤ h^2+delta)
    (hb : 0 ≤ h+b) (hb' : delta ≤ b^2) (hh : 0 ≤ h*b) (hj : m ≤ j+a) :
    t-2*h-delta-b ≤ j := by
  have ht : a ≤ h+b := le_of_sq_le_sq (by nlinarith) hb
  linarith

theorem shared_cov (t h delta m c : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hh : 0 ≤ h) (hd : 0 ≤ delta)
    (hm : t-h-delta ≤ m) (hc : c ≤ h^2+delta) :
    t^2-2*h-3*delta-h^2 ≤ m^2-c := by
  have hn := mul_le_mul_of_nonneg_left hm ht
  have hp := mul_le_mul_of_nonneg_right ht' (add_nonneg hh hd)
  nlinarith [sq_nonneg (m-t)]

theorem balanced_trim (e h : ℝ) (hh : 0 < h) (he : 16*e ≤ 9*h^4) :
    16*e/(9*h^2) ≤ h^2 := by
  apply (div_le_iff₀ (by positivity : 0 < 9*h^2)).mpr
  linarith

theorem energy_pick (s : Finset ι) (v : ι → ℝ) (hs : s.Nonempty)
    (ha : ∑ i ∈ s, v i ≤ 1/4) :
    ∃ i ∈ s, (s.card:ℝ)*v i ≤ 1/4 := by
  obtain ⟨i,hi,hmin⟩ := s.exists_min_image v hs
  refine ⟨i,hi,?_⟩
  have h := sum_le_sum hmin
  rw [sum_const, nsmul_eq_mul] at h
  exact h.trans ha

/-- Exact variance budget for a family with a common barycentre. -/
theorem variance_budget (s : Finset ι) (p f : ι → ℝ) (m : ℝ)
    (ht : ∑ i ∈ s, p i = 1) (hb : ∑ i ∈ s, p i*f i = m) :
    (∑ i ∈ s, p i*(f i-m)^2) = (∑ i ∈ s, p i*(f i)^2)-m^2 := by
  have h : (∑ i ∈ s, p i*(f i-m)^2) =
      (∑ i ∈ s, p i*(f i)^2)-2*m*(∑ i ∈ s, p i*f i)+m^2*(∑ i ∈ s, p i) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h,hb,ht]
  ring

theorem spectral_mask (s : Finset ι) (p f : ι → ℝ) (q : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∑ i ∈ s, p i ≤ q) :
    (∑ i ∈ s, p i*f i)^2 ≤ q * (∑ i ∈ s, p i*(f i)^2) := by
  let a := fun i => Real.sqrt (p i)
  let b := fun i => Real.sqrt (p i)*f i
  have e₁ : (∑ i ∈ s, a i*b i) = ∑ i ∈ s, p i*f i := by
    refine sum_congr rfl fun i hi => ?_
    dsimp [a,b]
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hp i hi)]
  have e₂ : (∑ i ∈ s, a i^2) = ∑ i ∈ s, p i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hp i hi)
  have e₃ : (∑ i ∈ s, b i^2) = ∑ i ∈ s, p i*(f i)^2 := by
    refine sum_congr rfl fun i hi => ?_
    dsimp [b]
    rw [mul_pow,Real.sq_sqrt (hp i hi)]
  have h := sum_mul_sq_le_sq_mul_sq s a b
  rw [e₁,e₂,e₃] at h
  exact h.trans (mul_le_mul_of_nonneg_right hm
    (sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)))

/-- Elementary contraction bound; no differentiation is needed. -/
theorem geometric_decay (x : ℝ) (j : ℕ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    (j:ℝ)*(1-x)*x^j ≤ 1-x^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := mul_le_mul_of_nonneg_right ih hx
    have hh := pow_le_one₀ hx hu (n := j+1)
    rw [Nat.cast_succ,pow_succ]
    have ht := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hu)
    rw [pow_succ] at ht
    nlinarith only [hs,ht]

theorem spectral_decay (ρ : ℝ) (j : ℕ) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) :
    2*(j:ℝ)*(1-ρ)*ρ^(2*j) ≤ 1 := by
  have h := geometric_decay ρ (2*j) hr hr'
  push_cast at h
  linarith [pow_nonneg hr (2*j)]

theorem union_cost (n r h j a b : ℝ)
    (hn : 0 < n) (hr : 0 < r) (hh : 0 ≤ h) (hb : 0 ≤ b)
    (ha : a ≤ h*j/n) (ht : 2*j*(r/n)*b ≤ 1) :
    a*b ≤ h/(2*r) := by
  have hn' := (le_div_iff₀ hn).mp ha
  have he : 2*j*r*b ≤ n := by
    rw [← mul_div_assoc, div_mul_eq_mul_div] at ht
    linarith [(div_le_iff₀ hn).mp ht]
  apply (le_div_iff₀ (show 0 < 2*r by positivity)).mpr
  apply le_of_mul_le_mul_right _ hn
  have h₁ := mul_le_mul_of_nonneg_right hn' (mul_nonneg hr.le hb)
  have h₂ := mul_le_mul_of_nonneg_left he hh
  linarith only [h₁,h₂]

theorem maximal_step (a b : ℝ) (ha : 0 ≤ a) (h : a^2 ≤ 2*b*a) :
    a ≤ 2*b ∨ a = 0 := by
  rcases ha.eq_or_lt with h'|h'
  · exact Or.inr h'.symm
  · exact Or.inl (le_of_mul_le_mul_right (by nlinarith) h')

theorem tv_triangle (a b e h : ℝ) (ha : a ≤ b+e) (hb : b ≤ h) :
    a ≤ h+e := by linarith

theorem covariance_survives (m l e b : ℝ)
    (hm : 1/4-b-4*e ≤ m) (hl : l ≤ 8*e) :
    1/16-b/2-10*e ≤ m^2-l := by
  nlinarith [sq_nonneg (m-1/4)]

theorem positive_excess (n p e : ℝ) (hn : 0 < n)
    (hp : 1/2+1/(4*n)-e ≤ p) (he : e ≤ 1/(8*n)) :
    1/2+1/(8*n) ≤ p := by
  have h : 1/(4*n) = 2*(1/(8*n)) := by field_simp; ring
  linarith

theorem ordinary_path_count (a y : ℝ) :
    y*(a-y) = a^2/4-(y-a/2)^2 := by ring

theorem ordinary_at_corner (a y n : ℝ)
    (hy : 0 ≤ y) (ha : a ≤ n) :
    y*(a-y) ≤ n*y := by nlinarith

theorem marker_cov (m c f e : ℝ)
    (hm : 1/4-f-2*e ≤ m) (hc : c ≤ 4*e) :
    1/16-f/2-5*e ≤ m^2-c := by
  nlinarith [sq_nonneg (m-1/4)]

theorem marker_information (m c j f e : ℝ)
    (hm : 1/4-f-2*e ≤ m) (hc : c ≤ 4*e) (he : 0 ≤ e)
    (hi : m ≤ j+Real.sqrt c) :
    1/4-f-2*e-2*Real.sqrt e ≤ j := by
  have h : Real.sqrt c ≤ 2*Real.sqrt e := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt he]⟩
  linarith

theorem variance_defect (g a : ℝ)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |g*(1-g)-a*(1-a)| ≤ |g-a| := by
  have h : g*(1-g)-a*(1-a) = (g-a)*(1-g-a) := by ring
  rw [h, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem swap_covariance (x y : ℝ) :
    ((x+y)/2)^2 - (x*y+y*x)/2 = (x-y)^2/4 := by ring

theorem table_diameter (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1)
    (h₁ : ∑ i ∈ s, p i = 1) (h₂ : ∑ i ∈ s, q i = 1) :
    (∑ i ∈ s, (p i-q i)^2) ≤ 2 := by
  have h : (∑ i ∈ s, (p i-q i)^2) ≤ ∑ i ∈ s, (p i+q i) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨ha,hb⟩ := hp i hi
    obtain ⟨hc,hd⟩ := hq i hi
    nlinarith [mul_nonneg ha hc]
  rw [sum_add_distrib,h₁,h₂] at h
  linarith

theorem bad_cells (s : Finset ι) (w a : ι → ℝ) (δ : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hd : 0 < δ)
    (ha : ∀ i ∈ s, δ ≤ a i) :
    (∑ i ∈ s, w i) ≤ (∑ i ∈ s, w i*(a i)^2)/δ^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
  rw [sum_mul]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (ha i hi) 2) (hw i hi)

#print axioms shared_score
#print axioms shared_cov
#print axioms balanced_trim
#print axioms energy_pick
#print axioms variance_budget
#print axioms spectral_mask
#print axioms geometric_decay
#print axioms spectral_decay
#print axioms union_cost
#print axioms maximal_step
#print axioms tv_triangle
#print axioms covariance_survives
#print axioms positive_excess
#print axioms ordinary_path_count
#print axioms ordinary_at_corner
#print axioms marker_cov
#print axioms marker_information
#print axioms variance_defect
#print axioms swap_covariance
#print axioms table_diameter
#print axioms bad_cells
end E86Propagation
