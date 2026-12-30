import Mathlib

/- Local finite checks for the shared missing edge argument. -/
namespace E86Fans
open Finset
variable {ι : Type*}

theorem reversal (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    s/t + t/s = 2 + (s-t)^2/(s*t) := by
  field_simp
  ring

theorem small_endpoint (m a b : ℝ) (hb : 0 ≤ b)
    (h : m^2 ≤ a*m+b) (ha : 0 ≤ a) :
    m ≤ a+Real.sqrt b := by
  by_contra! hg
  have h1 : Real.sqrt b < m-a := by linarith
  have h2 : Real.sqrt b < m := by linarith
  have hw := mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
  have hz := mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr (le_of_lt h2))
  have hy := mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr (le_of_lt h1))
  nlinarith [Real.sq_sqrt hb]

theorem sum_defect (s : Finset ι) (w f : ι → ℝ) :
    (∑ i ∈ s, w i)*(∑ i ∈ s, w i*(f i)^2) - (∑ i ∈ s, w i*f i)^2 =
      (∑ i ∈ s, ∑ j ∈ s, w i*w j*(f i-f j)^2)/2 := by
  have h : (∑ i ∈ s, ∑ j ∈ s, w i*w j*(f i-f j)^2) =
      (∑ i ∈ s, w i*(f i)^2)*(∑ i ∈ s, w i) +
      (∑ i ∈ s, w i)*(∑ i ∈ s, w i*(f i)^2) -
      2*((∑ i ∈ s, w i*f i)*(∑ i ∈ s, w i*f i)) := by
    rw [sum_mul_sum, sum_mul_sum, sum_mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h]
  ring

theorem split_counts (s t : Finset ι) (w : ι → ℝ) [DecidableEq ι] :
    (∑ i ∈ s, w i)-(∑ i ∈ t, w i) =
    (∑ i ∈ s \ t, w i)-(∑ i ∈ t \ s, w i) := by
  have h₁ := sum_sdiff (show s ∩ t ⊆ s from inter_subset_left) (f := w)
  have h₂ := sum_sdiff (show s ∩ t ⊆ t from inter_subset_right) (f := w)
  have es : s \ (s ∩ t) = s \ t := by ext; simp
  have et : t \ (s ∩ t) = t \ s := by ext; simp
  rw [es] at h₁
  rw [et] at h₂
  linarith

theorem fan_account (m2 mass loss plus minus diag conflict variance : ℝ)
    (h₁ : m2 + variance = mass+plus+diag+conflict-minus)
    (h₂ : loss = m2-2*mass) :
    mass + loss + variance + minus = plus+diag+conflict := by linarith

theorem transport_balance (p q g r h c v u d b : ℝ)
    (hl : h = g+r) (hm : c = u-2*h+q)
    (ht : u+v = h+d+b) :
    p-q = p-g+d+b-c-r-v := by linarith

theorem cap_weight (t η : ℝ) (he : 0 < η) (ht : η ≤ t) :
    (1/t)^2 ≤ 1/η^2 := by
  rw [div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ he.le ht 2)

theorem directed_sign (a b : ℝ) (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) :
    (a-b)^2 = a+b-2*a*b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

theorem cycle_cost (a b c x y z : ℝ) :
    (a+b+c)^2 = ((a-(x-y))+(b-(y-z))+(c-(z-x)))^2 := by ring

theorem cycle_square (a b c : ℝ) :
    (a+b+c)^2 = a^2+b^2+c^2+2*(a*b+b*c+c*a) := by ring

theorem fan_orientation (ij jk ki : ℝ)
    (h₁ : ij = 1) (h₂ : jk = 1) (h₃ : ki = -1) :
    (ij+jk+ki)^2 = 1 := by rw [h₁,h₂,h₃]; norm_num

theorem optimal_gradient (d f a : ℝ) :
    d-4*f*a+2*f^2 = d-2*a^2+2*(f-a)^2 := by ring

theorem circulation (u v r : ℝ) (h : r = 3*u-6*v) :
    u-2*v = r/3 := by linarith

theorem lower_fan (η gap b err t : ℝ) (he : 0 < η)
    (h : gap ≤ 2*η+err+(t+b)/η^2) :
    η^2*(gap-2*η-err)-b ≤ t := by
  have hh : gap-2*η-err ≤ (t+b)/η^2 := by linarith
  linarith [(le_div_iff₀ (by positivity : 0 < η^2)).mp hh]

theorem optimized (e : ℝ) :
    (e/3)^2*(e-2*(e/3)) = e^3/27 := by ring

theorem binary_local (a b e c u m t : ℝ)
    (h : a+b=1) (hc : c=b*m)
    (he : e ≤ (a^2-u)/2+c) (hu : m^2-u ≤ 2*t) :
    e-a^2+a-1/2 + (m-b)^2/2 ≤ t := by
  rw [show a = 1-b by linarith] at *
  linarith

theorem binary_cap (a b e : ℝ)
    (h : a+b=1) (hb : 0 ≤ b)
    (he : e ≤ a^2/2+a*b) :
    e-a^2+a-1/2 ≤ b := by
  rw [show a = 1-b by linarith] at *
  nlinarith

theorem binary_product (x b t : ℝ)
    (hx : x ≤ b) (hy : b*x ≤ t) :
    x ≤ Real.sqrt t := by
  rcases le_total x 0 with h|h
  · exact h.trans (Real.sqrt_nonneg _)
  · exact Real.le_sqrt_of_sq_le (by nlinarith)

theorem prefix_counts (x c : ℝ) :
    ((1-x)^2-(1-c)^2)/2+(1-c)^2 = ((1-x)^2+(1-c)^2)/2 := by ring

theorem prefix_gap (c L : ℝ) (hc' : c ≤ 1) :
    L/2-3/4 ≤ (L-c)/2-c*(2-c)/4 := by
  nlinarith [sq_nonneg (1-c)]

theorem column_scalar (v t h η : ℝ)
    (he : 0 < η) (hv : η ≤ v) (ht : η ≤ t)
    (hh : 0 ≤ h) (hc : v-t ≤ h) :
    1/t ≤ 1/v + h/η^2 := by
  have ht' : 0 < t := he.trans_le ht
  have hv' : 0 < v := he.trans_le hv
  have hp : η^2 ≤ t*v := by
    rw [pow_two]
    exact mul_le_mul ht hv he.le ht'.le
  have h₁ : (v-t)/(t*v) ≤ h/η^2 :=
    (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ t*v)).trans
      (div_le_div_of_nonneg_left hh (by positivity) hp)
  have h₂ : 1/t-1/v = (v-t)/(t*v) := by field_simp
  linarith

/-- The whole shared column estimate, with arbitrary weights. -/
theorem column (s : Finset ι) (w t h : ι → ℝ) (η : ℝ)
    (he : 0 < η) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : ∀ i ∈ s, η ≤ t i) (hh : ∀ i ∈ s, 0 ≤ h i)
    (hc : ∀ i ∈ s, (∑ j ∈ s, w j)-t i ≤ h i) :
    (∑ i ∈ s, w i * (1/t i)) ≤ 1+(∑ i ∈ s, w i*h i)/η^2 := by
  let v := ∑ i ∈ s, w i
  rcases le_total v η with hv|hv
  · have h₁ : (∑ i ∈ s, w i * (1/t i)) ≤ ∑ i ∈ s, w i * (1/η) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le he (ht i hi)) (hw i hi)
    rw [← sum_mul, ← mul_div_assoc, mul_one] at h₁
    have h₂ : 0 ≤ ∑ i ∈ s, w i*h i :=
      sum_nonneg fun i hi => mul_nonneg (hw i hi) (hh i hi)
    exact (h₁.trans ((div_le_one he).mpr hv)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hv' := he.trans_le hv
    have h₁ : (∑ i ∈ s, w i * (1/t i)) ≤
        ∑ i ∈ s, (w i * (1/v) + w i*h i/η^2) := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_div_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (column_scalar v (t i) (h i) η he hv (ht i hi) (hh i hi) (hc i hi)) (hw i hi)
    rw [sum_add_distrib, ← sum_mul, ← sum_div, ← mul_div_assoc, mul_one] at h₁
    change (∑ i ∈ s, w i * (1/t i)) ≤ v/v + (∑ i ∈ s, w i*h i)/η^2 at h₁
    rwa [div_self hv'.ne'] at h₁

theorem six_orders (w h : ℝ) (hc : h^2 = 1) :
    2*w ≤ 6*w*h^2 / 3 := by rw [hc]; linarith

theorem prefix_marker (x y : ℝ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    (x*(1-y)-y*x)^2 = x := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num

/-- Advance along the six edges around the two unvisited opposite corners. -/
def spin {X : Type*} (flip : ι → X → X) :
    X × ι × ι × ι → X × ι × ι × ι
  | (x,i,j,k) => (flip j x,j,k,i)

theorem spin_six {X : Type*} (flip : ι → X → X)
    (hi : ∀ i, Function.Involutive (flip i))
    (hc : ∀ i j, Function.Commute (flip i) (flip j))
    (z : X × ι × ι × ι) : (spin flip)^[6] z = z := by
  obtain ⟨x,i,j,k⟩ := z
  change (flip i (flip k (flip j (flip i (flip k (flip j x))))),i,j,k) =
    (x,i,j,k)
  rw [hc j i (flip k (flip j x)), hc k i (flip j (flip k (flip j x))),
      hi i _, hc j k (flip j x), hi k _, hi j _]

theorem stopped_injection {X : Type*} (f : X → X) (hf : Function.Injective f)
    (S : X → Prop) (x y : X) (a b : ℕ)
    (hx : S x) (hy : S y)
    (h₁ : ∀ k, 0 < k → k < a → ¬ S (f^[k] x))
    (h₂ : ∀ k, 0 < k → k < b → ¬ S (f^[k] y))
    (ha : 0 < a) (hb : 0 < b)
    (h : f^[a] x = f^[b] y) : x = y := by
  rcases lt_trichotomy a b with hlt|heq|hgt
  · have h' : x = f^[b-a] y := by
      apply hf.iterate a
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
      exact h
    exact False.elim (h₂ (b-a) (by omega) (by omega) (h' ▸ hx))
  · subst b
    exact hf.iterate a h
  · have h' : y = f^[a-b] x := by
      apply hf.iterate b
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hgt.le]
      exact h.symm
    exact False.elim (h₁ (a-b) (by omega) (by omega) (h' ▸ hy))

theorem four_steps (incoming stop dark : ℕ → Prop)
    (h : incoming 1) (h5 : ¬ dark 5)
    (next : ∀ k, 1 ≤ k → k < 4 → incoming k → ¬ stop k →
        dark (k+1) → incoming (k+1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 4 ∧ incoming k ∧ (stop k ∨ ¬ dark (k+1)) ∧
      ∀ r, 1 ≤ r → r < k → incoming r ∧ ¬ stop r ∧ dark (r+1) := by
  classical
  let P := fun k => 1 ≤ k ∧ (stop k ∨ ¬ dark (k+1))
  have hex : ∃ k, P k := ⟨4, by decide, Or.inr h5⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have h4 : k ≤ 4 := Nat.find_min' hex ⟨by decide, Or.inr h5⟩
  have before : ∀ r, 1 ≤ r → r < k → ¬ stop r ∧ dark (r+1) := by
    intro r hr hlt
    have hh : ¬ (stop r ∨ ¬ dark (r+1)) :=
      fun hbad => Nat.find_min hex hlt ⟨hr,hbad⟩
    exact ⟨fun hs => hh (Or.inl hs), by by_contra hn; exact hh (Or.inr hn)⟩
  have walk : ∀ r, 1 ≤ r → r ≤ k → incoming r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => h
    | succ r hr ih =>
      intro hs
      have hh := before r hr (by omega)
      exact next r hr (by omega) (ih (by omega)) hh.1 hh.2
  exact ⟨k, hk.1, h4, walk k hk.1 le_rfl, hk.2, fun r hr hlt =>
    ⟨walk r hr hlt.le, before r hr hlt⟩⟩

theorem price_drop (a b η γ : ℝ) (hp : 0 < η) (ha : η ≤ a) (hb : η ≤ b)
    (hg : 0 ≤ γ) (hd : b ≤ a + γ) :
    1 / a^2 - 1 / b^2 ≤ 2 * γ / η^3 := by
  have h1 := hp.trans_le ha
  have h2 := hp.trans_le hb
  have h3 : η^2 ≤ a*b := by
    rw [pow_two]
    exact mul_le_mul ha hb hp.le h1.le
  have h4 : 1/a - 1/b ≤ γ/η^2 := by
    rw [show 1/a-1/b = (b-a)/(a*b) by field_simp]
    exact (div_le_div_of_nonneg_right (by linarith : b-a ≤ γ)
      (by positivity : 0 ≤ a*b)).trans (div_le_div_of_nonneg_left hg (by positivity) h3)
  have h5 : 1/a + 1/b ≤ 2/η := by
    rw [show (2:ℝ)/η = 1/η+1/η by ring]
    exact add_le_add (one_div_le_one_div_of_le hp ha) (one_div_le_one_div_of_le hp hb)
  have h6 := mul_le_mul h4 h5 (by positivity : 0 ≤ 1/a+1/b)
    (by positivity : 0 ≤ γ/η^2)
  calc
    _ = (1/a-1/b)*(1/a+1/b) := by field_simp; ring
    _ ≤ γ/η^2 * (2/η) := h6
    _ = _ := by field_simp

theorem residual_constant (e : ℝ) :
    (e/4)^2 * (e-2*(e/4)-e/8-e/8) = e^3/64 := by ring

/-- A mixed square through the exceptional axis cannot have four zero labels. -/
theorem exceptional_face {R : Type*} [CommRing R] [Nontrivial R] (l u v : R) :
    ¬ ((1+v)*l = 0 ∧ (1+v)*(l+1) = 0 ∧ u = 0 ∧ u+v = 0) := by
  rintro ⟨h1,h2,h3,h4⟩
  subst u
  simp only [zero_add] at h4
  subst v
  simp only [add_zero, one_mul] at h1 h2
  rw [h1, zero_add] at h2
  exact one_ne_zero h2

/-- The decoder sums three mixed markers and one elementary-symmetric marker. -/
theorem marker_decode {R : Type*} [CommRing R] (u₀ u₁ u₂ c₀ c₁ c₂ v q x r : R) :
    (c₀ + u₁*(v+1) - (c₀ + u₁*v)) +
    (c₁ + u₂*(v+1) - (c₁ + u₂*v)) +
    (c₂ + u₀*(v+1) - (c₂ + u₀*v)) +
    (q+(x+1)*r - (q+x*r)) = u₀+u₁+u₂+r := by ring

theorem mixed_read {R : Type*} [CommRing R] (u v c a b : R) :
    (c+a+b+(u+1)*(v+1)) - (c+a+(u+1)*v) -
      (c+b+u*(v+1)) + (c+u*v) = 1 := by ring

theorem special_density (n : ℝ) (hn : 0 < n) :
    ((n-1)/2+3/4)/n = 1/2+1/(4*n) := by field_simp; ring

theorem charge_limits :
    (1:ℝ)/10 < 1/6 ∧ (1:ℝ)/6+1/24 < 1/4 ∧
    ((1:ℝ)/12)^3 = 1/1728 ∧ (1/4:ℝ)*(1/2+1/4) = 3/16 ∧
    (3/16:ℝ)^2 = 9/256 := by norm_num

#print axioms exceptional_face
#print axioms marker_decode
#print axioms mixed_read
#print axioms special_density
#print axioms charge_limits
#print axioms spin_six
#print axioms stopped_injection
#print axioms four_steps
#print axioms price_drop
#print axioms residual_constant
#print axioms reversal
#print axioms small_endpoint
#print axioms sum_defect
#print axioms split_counts
#print axioms fan_account
#print axioms transport_balance
#print axioms cap_weight
#print axioms directed_sign
#print axioms cycle_cost
#print axioms cycle_square
#print axioms fan_orientation
#print axioms optimal_gradient
#print axioms circulation
#print axioms lower_fan
#print axioms optimized
#print axioms binary_local
#print axioms binary_cap
#print axioms binary_product
#print axioms prefix_counts
#print axioms prefix_gap
#print axioms column_scalar
#print axioms column
#print axioms six_orders
#print axioms prefix_marker
end E86Fans
