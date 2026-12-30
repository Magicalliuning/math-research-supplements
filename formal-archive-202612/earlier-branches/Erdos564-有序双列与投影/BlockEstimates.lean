import Mathlib.Tactic

/- Finite estimates accompanying the written argument. These do not
construct a tree or formalize the entire probabilistic proof. -/
namespace BlockEstimates
open Finset

/-- The product step in the distinct-label argument of Yi Yu. -/
theorem yu_step (s a b u v : ℕ) (count : 2*s = 2+u+v)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h0 : u ≤ (a-1)*(b+1)) (h1 : v ≤ (b-1)*(a+1)) :
    s ≤ a*b := by
  have h : (a-1)*(b+1)+(b-1)*(a+1)+2 = 2*(a*b) := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hb
    rw [hi, hj, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    ring
  omega

theorem width (n : ℕ) (hn : 3 ≤ n) :
    2*((2*n-2)^2+1) ≤ 8*n^2 := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hn
  rw [hi, show 2*(3+i)-2 = 4+2*i by omega]
  nlinarith

/-- One fork block. At most one of the groups is routed to a
descendant. A specified group value can hit either endpoint. -/
theorem block3 (K L x y z : ℝ)
    (hx : x ≤ L) (hy : y ≤ L) (hz : z ≤ L) :
    K^3 + x*K^2 + y*K^2 + z*K^2 ≤ K^3 + 3*L*K^2 := by
  have h := mul_le_mul_of_nonneg_right (show x+y+z ≤ 3*L by linarith) (sq_nonneg K)
  linarith

theorem overlap (C p x : ℝ) (k : ℕ) (hC : 2 ≤ C) (hp : 0 ≤ p)
    (h0 : k = 0 → x = p) (h : x ≤ C^k) :
    x - p ≤ 2*(C^k-1) := by
  cases k with
  | zero => simp [h0 rfl]
  | succ k =>
    have h1 : 1 ≤ C^k := one_le_pow₀ (by linarith)
    have h2 : 2 ≤ C^(k+1) := by
      rw [pow_succ]
      nlinarith
    linarith

/-- Bound the excess of the binomial moment by twice its linear term. -/
theorem binomial (x : ℝ) (k : ℕ) (hx : 0 ≤ x) (hk : 2*(k:ℝ)*x ≤ 1) :
    (1+x)^k - 1 ≤ 2*(k:ℝ)*x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ] at hk ⊢
    have h : 2*(k:ℝ)*x ≤ 1 := by linarith
    have hi := ih h
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hi hx, mul_le_mul_of_nonneg_right h hx]

theorem scale (C n d : ℝ) (hn : 3 ≤ n) (hc : 2 ≤ C)
    (hd : 65536*C*n^9 ≤ d-2) :
    (16*n^2)*(8*n^2)^2 * (4*(2*n)*((C-1)*(8*n^2)/(d-2))) ≤ 1 := by
  have hp : 0 < d-2 := lt_of_lt_of_le (by positivity) hd
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hp, one_mul]
  linarith [show 0 < n^9 by positivity]

/-- The mixed density identity after summing over the two independently
selected level sets. Neither the p_t nor the densities need be equal. -/
theorem second_moment {ι α : Type*} (S : Finset ι) (X : Finset α)
    (u : α → ℝ) (w : ι → ℝ) (f : ι → α → ℝ) :
    (∑ x ∈ X, u x * (∑ t ∈ S, w t*f t x)^2) =
    ∑ t ∈ S, w t * ∑ s ∈ S, w s * ∑ x ∈ X, u x * f t x * f s x := by
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  exact sum_congr rfl fun x _ => by ring

theorem variance {α : Type*} (X : Finset α) (u f : α → ℝ) (p v : ℝ)
    (hn : ∑ x ∈ X, u x = 1) (hm : ∑ x ∈ X, u x*f x = p)
    (hs : ∑ x ∈ X, u x*(f x)^2 ≤ p^2 + p*v) :
    ∑ x ∈ X, u x*(f x - p)^2 ≤ p*v := by
  have h : (∑ x ∈ X, u x*(f x - p)^2) =
      (∑ x ∈ X, u x*(f x)^2) - 2*p*(∑ x ∈ X, u x*f x) + p^2*(∑ x ∈ X, u x) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [h, hn, hm]
  linarith

/-- Here a = 1/(h(h-1)). This version also allows a [0,1] loss
averaged over independent choices inside the word fibres. -/
theorem charge {α : Type*} (X : Finset α) (u f e : α → ℝ) (p a z : ℝ)
    (hu : ∀ x ∈ X, 0 ≤ u x) (he : ∀ x ∈ X, e x ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 ≤ p) (ha : 0 < a)
    (herr : ∑ x ∈ X, u x*e x ≤ z)
    (hv : ∑ x ∈ X, u x*(f x - p)^2 ≤ p*(a*z)) :
    (∑ x ∈ X, u x*f x*e x) ≤ (3*p+a)*z/2 := by
  have h : 2*a*(∑ x ∈ X, u x*f x*e x) ≤
      (∑ x ∈ X, u x*(f x - p)^2) + (2*a*p+a^2)*(∑ x ∈ X, u x*e x) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have ht := he x hx
    have he2 : (e x)^2 ≤ e x := by nlinarith [ht.1, ht.2]
    have hi := mul_le_mul_of_nonneg_left he2 (sq_nonneg a)
    have hb : 2*a*f x*e x ≤ (f x - p)^2 + (2*a*p+a^2)*e x := by
      nlinarith [sq_nonneg (f x - p - a*e x)]
    linarith [mul_le_mul_of_nonneg_left hb (hu x hx)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  linarith [mul_le_mul_of_nonneg_left herr (show 0 ≤ 2*a*p+a^2 by positivity)]

theorem aggregate {ι : Type*} (S : Finset ι) (w p E : ι → ℝ) (a z : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hz : 0 ≤ z)
    (he : ∀ i ∈ S, E i ≤ (3*p i+a)*z/2)
    (hp : ∑ i ∈ S, w i*p i ≤ 1) (ha : (∑ i ∈ S, w i)*a = 1) :
    (∑ i ∈ S, w i*E i) ≤ 2*z := by
  calc
    _ ≤ ∑ i ∈ S, w i*((3*p i+a)*z/2) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (he i hi) (hw i hi)
    _ = (3*(∑ i ∈ S, w i*p i) + (∑ i ∈ S, w i)*a)*z/2 := by
      simp only [div_eq_mul_inv, sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by rw [ha]; nlinarith

theorem projection (n : ℕ) (z t D : ℝ) (h : 1 ≤ 3*z*(D^n*t))
    (hd : 0 < D) (hz : 0 < z) :
    1/(3*z*D^n) ≤ t := by
  rw [div_le_iff₀ (by positivity)]
  linarith

#print axioms yu_step
#print axioms width
#print axioms block3
#print axioms overlap
#print axioms binomial
#print axioms scale
#print axioms second_moment
#print axioms variance
#print axioms charge
#print axioms aggregate
#print axioms projection
end BlockEstimates
