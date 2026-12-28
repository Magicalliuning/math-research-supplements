import Mathlib

namespace WilsonInformation

/-- Tail of a product test, evaluated conditionally on the observed core.
There are k good patches, each retained with independent probability p. -/
theorem product_tail (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (m k : ℕ) (hk : m ≤ 2*k) :
    Real.exp ((m:ℝ)*p/8) * (1-p/2)^k ≤ Real.exp (-((m:ℝ)*p)/8) := by
  have h1 : 1-p/2 ≤ Real.exp (-(p/2)) := by linarith [Real.add_one_le_exp (-(p/2))]
  have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ 1-p/2) h1 k
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have h : (m:ℝ) ≤ 2*k := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_right h hp]

/-- The binary data-processing cost of missing an event which is
exponentially unlikely under the reference conditional distribution. -/
theorem discard_loss {p q I r : ℝ} (hp : 0 ≤ p)
    (hq : 0 < q) (h : q ≤ Real.exp (-r))
    (kl : p * (-Real.log q) ≤ I + Real.log 2) :
    p*r ≤ I + Real.log 2 := by
  have hs : Real.log q ≤ -r := by
    simpa using Real.log_le_log hq h
  exact (mul_le_mul_of_nonneg_left (by linarith : r ≤ -Real.log q) hp).trans kl

/-- Scalar form of the recovery test, after disintegration over the
observed pair of walls. No assertion of uniform likelihood ratios. -/
theorem recovery {joint good missed conditionalKL r : ℝ} (hr : 0 < r)
    (mass : 1-joint ≤ 1-good+missed) (loss : missed*r ≤ conditionalKL + Real.log 2) :
    1-joint ≤ 1-good+(conditionalKL+Real.log 2)/r := by
  exact mass.trans (add_le_add_right ((le_div_iff₀ hr).mpr loss) _)

/-- One extra layer costs only a terminal difference of entropy slopes.
d i is f(i+1)-f(i). -/
theorem terminal_cost (f : ℕ → ℝ) (j n : ℕ) (hj : 0 < j) (hn : j ≤ n)
    (mon : MonotoneOn (fun i => f (i+1)-f i) (Set.Icc 1 n))
    (last : f (n+1) ≤ f n) (nonneg : 0 ≤ f (j+1)) :
    f (n+1) - f n - (f (j+1) - f j) ≤ f 1 / j := by
  have le (i : ℕ) (hi : i ∈ Finset.range j) :
      f (i+1+1)-f (i+1) ≤ f (j+1)-f j := by
    have h := Finset.mem_range.mp hi
    exact mon (show i+1 ∈ Set.Icc 1 n from ⟨by omega,by omega⟩)
      (show j ∈ Set.Icc 1 n from ⟨hj,hn⟩) (by omega)
  have s := Finset.sum_le_sum le
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Finset.sum_range_sub (fun i => f (i+1))] at s
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [s, nonneg, mul_le_mul_of_nonneg_right last (Nat.cast_nonneg (α := ℝ) j)]

/-- Averaging TV over an adjacent Gibbs resampling. If at least half of
the candidates have original failure probability at most twice the mean,
a single successful flag detects a change of conditional distribution. -/
theorem resampling {a b p q r : ℝ} (h : 1 - 2*a - b ≤ p-q) (d : p-q ≤ r) :
    1-r ≤ 2*a+b := by linarith

/-- Entropy is defined with 0 log 0 = 0. -/
theorem entropy_term (x : ℝ) (hx : 0 ≤ x) :
    x * (-Real.log x) ≤ x*Real.log 2 + 1/2 - x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1/(2*x))
  rw [Real.log_div (by norm_num) (by positivity), Real.log_one,
    Real.log_mul (by norm_num) (by positivity)] at hl
  have hh := mul_le_mul_of_nonneg_left hl hx
  rw [mul_sub x (1/(2*x)), show x*(1/(2*x)) = 1/2 by field_simp] at hh
  linarith only [hh]

/-- Two-event data processing after projection to a Bernoulli law.
The formula is written without dividing by the event probability p. -/
theorem binary_cost {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    p*(-Real.log q) ≤
      p*(Real.log p-Real.log q) + (1-p)*(Real.log (1-p)-Real.log (1-q)) + Real.log 2 := by
  have hl := Real.log_nonpos (sub_nonneg.mpr hq1) (by linarith : 1-q ≤ 1)
  linarith only [entropy_term p hp, entropy_term (1-p) (sub_nonneg.mpr hp1),
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp1) hl]

/-- An abstract size loss when the extra layer is removed. The lower
bound on the TV distance uses a test of the two retained walls only. -/
theorem single_wall {A missed κ r ε p q : ℝ} (hr : 0 < r)
    (test : 1-ε ≤ A) (reject : A-p ≤ missed) (kl : missed*r ≤ κ+Real.log 2)
    (ref : q ≤ Real.exp (-r)) :
    1-ε-(κ+Real.log 2)/r-Real.exp (-r) ≤ p-q := by
  linarith only [test,reject,(le_div_iff₀ hr).mpr kl,ref]

end WilsonInformation

#print axioms WilsonInformation.product_tail
#print axioms WilsonInformation.discard_loss
#print axioms WilsonInformation.recovery
#print axioms WilsonInformation.terminal_cost
#print axioms WilsonInformation.resampling
#print axioms WilsonInformation.entropy_term
#print axioms WilsonInformation.binary_cost
#print axioms WilsonInformation.single_wall
