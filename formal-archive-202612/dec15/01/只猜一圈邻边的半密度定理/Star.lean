import Mathlib

namespace E86Star
open Finset

theorem pair_price (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) :
    x+y ≤ 1+x*y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem conditional_disagreement (q v h : ℝ) (hv : q^2 ≤ v)
    (hh : 2*q*(1-q) ≤ h) : 2*(q-v) ≤ h := by linarith

theorem common_gram (a b m : ℝ) (hm : 0 < m) (ha : a ≤ 1) (hb : 0 ≤ b) :
    2*((a+(m-1)*b)/m)-2*b ≤ 2/m := by
  field_simp
  linarith

theorem step_cost (x a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x ≤ b) :
    (max x 0)^2 ≤ (max (x-a) 0)^2 + 2*a*b := by
  have hc := mul_le_mul_of_nonneg_left h ha
  rcases le_total x 0 with hx|hx
  · rw [max_eq_right hx, zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [max_eq_left hx]
  rcases le_total (x-a) 0 with ht|ht
  · rw [max_eq_right ht]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr (show x ≤ a by linarith))]
  · rw [max_eq_left ht]
    nlinarith [sq_nonneg a]

theorem prefix_energy (n : ℕ) (a b : ℕ → ℝ) (d : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i < n, d ≤ (∑ r ∈ range i, a r) + b i) :
    (max d 0)^2 ≤ (max (d - ∑ r ∈ range n, a r) 0)^2 +
      2*(∑ i ∈ range n, a i * b i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hs := step_cost (d - ∑ r ∈ range n, a r) (a n) (b n)
      (ha n) (hb n) (sub_le_iff_le_add'.mpr (h n n.lt_succ_self))
    rw [sum_range_succ, sum_range_succ, ← sub_sub]
    linarith

theorem triangular_energy (n : ℕ) (a b : ℕ → ℝ) (d : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hd : 0 ≤ d) (he : d ≤ ∑ r ∈ range n, a r)
    (h : ∀ i < n, d ≤ (∑ r ∈ range i, a r) +
        ∑ s ∈ Ioc i n, b s) :
    d^2 ≤ 2*(∑ i ∈ range n, a i * ∑ s ∈ Ioc i n, b s) := by
  have hc := prefix_energy n a (fun i => ∑ s ∈ Ioc i n, b s) d ha
    (fun _ => sum_nonneg (fun i _ => hb i)) h
  rw [max_eq_left hd, max_eq_right (sub_nonpos.mpr he)] at hc
  simpa using hc

theorem odd_sum (n : ℕ) : (∑ i ∈ range n, (2*(i:ℝ)+1)) = (n:ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem trim_density (t n a b a' b' c x : ℝ)
    (h : t-n ≤ a+b) (h₁ : a-a' ≤ x) (h₂ : b-b' ≤ c)
    (hn : 0 ≤ a'+b') : max (t-n-(x+c)) 0 ≤ a'+b' := by
  exact max_le (by linarith) hn

theorem blocked_paths (a b u v : Bool) (h : ¬(a && b && u && v) = true) :
    a.toNat * b.toNat ≤ (!u).toNat + (!v).toNat := by
  revert a b u v
  decide

theorem one_cross (m u : ℝ) :
    2*((m+1)*m/2)*(2*u)=2*m*(m+1)*u := by ring

theorem mass_charge (m u t p d : ℝ) (hd : d^2 ≤ 2*m*(m+1)*u)
    (hp : p ≤ 2*m^2*u) (ht : t ≤ m+1+p+d) :
    t ≤ m+1+2*m^2*u+Real.sqrt (2*m*(m+1)*u) := by
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq_eq_abs] at h
  linarith [le_abs_self d]

theorem local_window (m u t : ℝ) (hm : 0 < m)
    (ht : t ≤ m+1+2*m^2*u+Real.sqrt (2*m*(m+1)*u)) :
    t/m-1 ≤ 1/m+2*m*u+Real.sqrt (2*m*(m+1)*u)/m := by
  generalize Real.sqrt (2*m*(m+1)*u) = w at *
  field_simp
  linarith

theorem entropy_threshold (m u δ : ℝ) (hu : 0 ≤ u) (hd : 0 < δ)
    (hm : 1 ≤ m) (hlo : 1 ≤ m*δ) (hhi : m*δ ≤ 3/2)
    (h : 2*δ ≤ 1/m+2*m*u+Real.sqrt (2*(1+1/m)*u)) :
    δ^2/9 ≤ u := by
  have hm' : 0 < m := by linarith
  have h1 : 1/m ≤ δ := (div_le_iff₀ hm').mpr (by linarith)
  have h2 : 1/m ≤ 1 := (div_le_iff₀ hm').mpr (by linarith)
  have h3 : Real.sqrt (2*(1+1/m)*u) ≤ 2*Real.sqrt u := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hu]
    nlinarith [mul_le_mul_of_nonneg_right h2 hu]
  have ha : δ ≤ 2*m*u+2*Real.sqrt u := by linarith
  have hc : δ^2 ≤ 3*u+2*δ*Real.sqrt u := by
    nlinarith [mul_le_mul_of_nonneg_left ha hd.le, mul_le_mul_of_nonneg_right hhi hu]
  have he : δ ≤ 3*Real.sqrt u := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg hd (Real.sqrt_nonneg u)),
      Real.sq_sqrt hu]
  nlinarith [mul_self_le_mul_self hd.le he, Real.sq_sqrt hu]

theorem ball_cost (logB t h c : ℝ) (ht : 0 < t)
    (hbudget : logB/t+h < c) : logB+t*h < t*c := by
  have hh := (div_lt_iff₀ ht).mp (show logB/t < c-h by linarith)
  linarith

theorem fixed_window (logB t δ : ℝ) (ht : 0 < t) (h : 9*logB < t*δ^2) :
    logB/t < δ^2/9 := by
  apply (div_lt_iff₀ ht).mpr
  linarith

theorem failure_gap (t e r f : ℝ) (hr : 0 ≤ r)
    (h : (r+1)*f ≤ t*e) : f ≤ t*e/(r+1) := by
  apply (le_div_iff₀ (by linarith : 0 < r+1)).mpr
  linarith

end E86Star

#print axioms E86Star.pair_price
#print axioms E86Star.conditional_disagreement
#print axioms E86Star.common_gram
#print axioms E86Star.step_cost
#print axioms E86Star.prefix_energy
#print axioms E86Star.triangular_energy
#print axioms E86Star.odd_sum
#print axioms E86Star.trim_density
#print axioms E86Star.blocked_paths
#print axioms E86Star.one_cross
#print axioms E86Star.mass_charge
#print axioms E86Star.local_window
#print axioms E86Star.entropy_threshold
#print axioms E86Star.ball_cost
#print axioms E86Star.fixed_window
#print axioms E86Star.failure_gap
