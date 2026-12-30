import Mathlib.Tactic

/- Local checks for the two-colour triple link estimates.
   All logarithmic variables below are real. No Ramsey conjecture is assumed. -/
namespace LinkTree

def weight (a e p : ℝ) : ℝ := a + e + p - 3

theorem record_drop (L l w v r : ℝ) (hv : l ≤ r * v) (hw : L = r * w) :
    r * (w - v) ≤ L - l := by
  rw [hw, mul_sub]
  linarith

theorem weight_majorant {a e p h : ℝ}
    (ha : 2 ≤ a) (he : 2 ≤ e) (hp : 2 ≤ p) (hh : h = max a p) :
    h ≤ weight a e p := by
  rw [hh]
  unfold weight
  exact max_le (by linarith) (by linarith)

theorem quadratic_budget {a e p h : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hpa : p ^ 2 = a * e)
    (hah : a ≤ h) (hph : p ≤ h) :
    a * weight a e p ≤ 3 * h ^ 2 := by
  have hh : 0 ≤ h := le_trans hp hph
  have aa := mul_self_le_mul_self ha hah
  have pp := mul_self_le_mul_self hp hph
  have ap := mul_le_mul hah hph hp hh
  unfold weight
  nlinarith

theorem half_drop {a e p a' e' p' : ℝ} (ha' : 0 ≤ a') (he' : 0 ≤ e')
    (hp : 0 ≤ p) (h1 : p ^ 2 = a * e) (h2 : p' ^ 2 = a' * e')
    (he : e' ≤ e) (ha : 2 * a' ≤ a) :
    max a p / 4 ≤ weight a e p - weight a' e' p' := by
  have hprod : 2 * p' ^ 2 ≤ p ^ 2 := by
    rw [h2, h1, ← mul_assoc]
    exact mul_le_mul ha he he' (by linarith)
  have hr : 4 * p' ≤ 3 * p := by
    by_contra! h
    have hsq := mul_self_lt_mul_self (by positivity : 0 ≤ 3 * p) h
    nlinarith [sq_nonneg p]
  unfold weight
  rcases le_total a p with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- The target for common neighbours uses exactly half the allowed exponent. -/
theorem bad_set_exponent {a L h r t b : ℝ}
    (hr : 0 < r) (hh : 0 < h) (ht : 64*h ≤ t)
    (hL : a*L ≤ 3*r*h^2) (hb : b ≤ r*h/16) :
    a*L + (b - r*h/8)*t < 0 := by
  have hx := mul_le_mul_of_nonneg_right hb (show 0 ≤ t by linarith)
  have hy := mul_le_mul_of_nonneg_left ht (show 0 ≤ r*h by positivity)
  nlinarith [show 0 < r*h^2 by positivity]

/-- Input variables are log D, log b, log(2B), k, h, log(1/rho), t, lambda. -/
theorem common_neighbour_budget {D b B k h g t r : ℝ}
    (hD : 0 ≤ D) (hb : 0 ≤ b) (hB : 0 ≤ B) (hk : 2 ≤ k) (hh : k ≤ h)
    (hg : g ≤ 11 + 6*b + 2*D) (ht0 : 0 ≤ t) (ht : t ≤ 65*h)
    (hr : 4096*(1+D+b+k+B/k) < r) : 1 + B + t*g ≤ r*h/8 := by
  have hk0 : 0 < k := by linarith
  have hh0 : 0 < h := by linarith
  have hb' : B ≤ B/k*h := by
    calc B = B/k*k := (div_mul_cancel₀ _ hk0.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  have hbase : 1 + 65*(11+6*b+2*D) + B/k ≤ r/8 := by
    linarith [show 0 ≤ B/k by positivity]
  have hu := mul_le_mul_of_nonneg_right hbase hh0.le
  have hv := mul_le_mul_of_nonneg_left hg ht0
  have hw := mul_le_mul_of_nonneg_right ht (show 0 ≤ 11+6*b+2*D by positivity)
  linarith

theorem union_cost {b : ℝ} (hb : 2 ≤ b) :
    b * (b-1) / 2 * (2/(16*b^2) + 2/(8*b^2)) < 1/4 := by
  have hb' : 0 < b := by linarith
  field_simp
  nlinarith

theorem representative_budget {D b B k r : ℝ}
    (hD : 0 ≤ D) (hb : 0 ≤ b) (hB : 0 ≤ B) (hk : 2 ≤ k)
    (hr : 4096*(1+D+b+k+B/k) < r) :
    B + 2 + k*b + (k-1)*(4+D+2*b) + (k-1)*(k-2)/2 < r*(k-1)/2 := by
  have hk0 : 0 < k := by linarith
  have hc : 1 + D + b + k + B/k < r / 4096 := by linarith
  have hx := mul_lt_mul_of_pos_right hc hk0
  rw [add_mul, div_mul_cancel₀ _ hk0.ne'] at hx
  have hp : 0 ≤ r := by linarith [show 0 ≤ B/k by positivity]
  nlinarith [mul_nonneg hk0.le hD, mul_nonneg hk0.le hb,
    mul_nonneg (sub_nonneg.mpr hk) hp]

theorem join_cliques {a i j : ℕ} (hi : a < 2*i) (hj : a < 2*j) :
    a < i + j := by omega

/-- z is last in layer j exactly when s_j is true. -/
def splitBit (s internal external : Bool) : Bool := if s then internal else external

theorem opposite_bits (s₁ s₂ : Bool) :
    let w := s₁ == s₂
    splitBit s₁ true false ≠ splitBit s₂ (!w) w := by
  cases s₁ <;> cases s₂ <;> decide

theorem three_words {u alone both out : ℕ} (h : 1 ≤ u) (ha : alone ≤ u)
    (hb : both ≤ 2*u-1) (ho : out + 1 ≤ alone + both) :
    out ≤ 3*u-2 := by omega

theorem target_transfer {k J q : ℕ} (h : q ≤ J*(k-2)+1) :
    3*q-2 < 3*J*(k-2)+2 := by
  rw [mul_assoc]
  omega

theorem all_trees {u x m d B : ℕ}
    (hu : 48*B*m*d < u) (hx : u ≤ 2*B*x) : 24*m*d < x := by
  by_contra! hc
  have hmul := Nat.mul_le_mul_left (2*B) hc
  nlinarith

end LinkTree

#print axioms LinkTree.record_drop
#print axioms LinkTree.weight_majorant
#print axioms LinkTree.quadratic_budget
#print axioms LinkTree.half_drop
#print axioms LinkTree.bad_set_exponent
#print axioms LinkTree.common_neighbour_budget
#print axioms LinkTree.union_cost
#print axioms LinkTree.representative_budget
#print axioms LinkTree.join_cliques
#print axioms LinkTree.opposite_bits
#print axioms LinkTree.three_words
#print axioms LinkTree.target_transfer
#print axioms LinkTree.all_trees
