import Mathlib

/-! Arithmetic implications in the square-free kernel and period estimates. -/
namespace A402459.KernelMoment

theorem injection_bound {α β : Type*} [DecidableEq β] (k : Finset α) (S R : Finset β)
    (f : α → β) (hin : Set.InjOn f k) (h : ∀ i ∈ k, f i ∈ S ∨ f i ∈ R) :
    k.card ≤ S.card + R.card := by
  classical
  calc
    _ = (k.image f).card := (Finset.card_image_of_injOn hin).symm
    _ ≤ (S ∪ R).card := Finset.card_le_card (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_union.mpr (h x hx))
    _ ≤ _ := Finset.card_union_le S R

theorem growth_balance (t W r : ℝ) (hr : 0 < r)
    (hb : 2*W ≤ r*t) : W/r ≤ t/2 := by
  apply (div_le_iff₀ hr).mpr
  linarith

theorem kernel_log (D W K : ℝ) (hK : 0 < K) (hW : 1 < W)
    (hD : 1 < D) (h : D^2 ≤ K*W*Real.log W) (h2 : W ≤ D^2) :
    D^2 / (2*K*Real.log D) ≤ W := by
  have he := Real.log_le_log (by linarith : 0 < W) h2
  rw [Real.log_pow, Nat.cast_ofNat] at he
  rw [div_le_iff₀ (by have := Real.log_pos hD; positivity : 0 < 2*K*Real.log D)]
  have hl := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ K*W)
  linarith

theorem tail_cost (c A W t : ℝ) (ht : 0 < t) (hW : 0 < W)
    (hk : 0 < A) (hb : 2*W ≤ c*t*A) : t/A ≤ c*t^2/(2*W) := by
  rw [div_le_div_iff₀ hk (by positivity : 0 < 2*W)]
  nlinarith [mul_le_mul_of_nonneg_left hb ht.le]

theorem odd_after_lift (a b : ℕ) (ha : a % 2 = 1)
    (he : (a+b) % 2 = 0) : 0 < b := by omega

theorem same_sign (x y : ℤ) (p : ℕ) (hp : Nat.Prime p)
    (h : (p:ℤ) ∣ y^2-x^2) : (p:ℤ) ∣ y-x ∨ (p:ℤ) ∣ y+x := by
  rw [sq_sub_sq, mul_comm] at h
  exact (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h

theorem normalized_plus (u v : ℚ) (hd : v-u ≠ 0) (he : v+u ≠ 0) :
    (u^2+u*v)/(2*((v-u)*(v+u))) = u/(2*(v-u)) := by
  field_simp
  ring

theorem normalized_minus (u v : ℚ) (hd : v-u ≠ 0) (he : v+u ≠ 0) :
    (u^2-u*v)/(2*((v-u)*(v+u))) = -u/(2*(v+u)) := by
  field_simp
  ring

theorem denominator_period (u v N s : ℕ) (hu : v.Coprime u)
    (h : N*(2*v) = u*s) : v ∣ s := by
  apply hu.dvd_of_dvd_mul_left
  exact ⟨2*N, by rw [← h]; ring⟩

theorem anchor_loss (p b s : ℕ) (hp : 0 < b) (h : p^(b-1) ∣ s) :
    p^b ∣ p*s := by
  have hd := Nat.mul_dvd_mul_left p h
  rwa [← pow_succ', Nat.sub_add_cancel hp] at hd

theorem valuation_cost (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (hb : v^2 ≥ 2*u^2) :
    (v-u)*(v+u) ≤ 6*(v-u)^2 := by
  have hr : 7*u ≤ 5*v := by nlinarith
  nlinarith [mul_nonneg (show 0 ≤ v-u by linarith) (sub_nonneg.mpr hr)]

theorem moment_one (a p : ℝ) (hp : p ≠ 0) :
    (a-1)/(p*(1-a/p)) = (a-1)/(p-a) := by
  rw [show p*(1-a/p) = p-a by field_simp]

#print axioms injection_bound
#print axioms growth_balance
#print axioms kernel_log
#print axioms tail_cost
#print axioms odd_after_lift
#print axioms same_sign
#print axioms normalized_plus
#print axioms normalized_minus
#print axioms denominator_period
#print axioms anchor_loss
#print axioms valuation_cost
#print axioms moment_one
end A402459.KernelMoment
