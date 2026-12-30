import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution
import FormalConjectures.ErdosProblems.«66»

/-! Weighted incidences for conditionally independent dyadic extensions. -/

namespace Erdos66Bridge

open Finset AdditiveCombinatorics Filter
open scoped Topology

/-- The sum of the row variances is also the sum of the column variances
weighted by the number of targets using each fresh coordinate. -/
theorem row_column_mass {ι κ : Type*} [DecidableEq κ] (rows : Finset ι)
    (cols : Finset κ) (support : ι → Finset κ) (v : κ → ℝ)
    (inside : ∀ j ∈ rows, support j ⊆ cols) :
    (∑ j ∈ rows, ∑ i ∈ support j, v i) =
      ∑ i ∈ cols, ∑ j ∈ rows, if i ∈ support j then v i else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter]
  exact ⟨fun hi ↦ ⟨inside j hj hi, hi⟩, fun hi ↦ hi.2⟩

/-- The expected number of disagreements from the conditional-majority bit
is between one and two copies of its conditional variance. -/
theorem majority_error {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) :
    p * (1-p) ≤ min p (1-p) ∧ min p (1-p) ≤ 2 * (p*(1-p)) := by
  by_cases h : p ≤ 1-p
  · rw [min_eq_left h]
    constructor
    · nlinarith [sq_nonneg p]
    · nlinarith [mul_nonneg hp (sub_nonneg.mpr h)]
  · have h' := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right h']
    constructor
    · nlinarith [sq_nonneg (1-p)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h')]

/-- Thresholding at the positive root of t²+t=1 minimizes the worst
multiplicative cost relative to pair variance. -/
theorem pair_threshold {t p q : ℝ} (ht : 0 < t) (root : t*t+t=1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    |(if t ≤ p ∧ t ≤ q then (1 : ℝ) else 0) - p*q| ≤
      (2+t) * (p*q*(1-p*q)) := by
  have hu : 0 ≤ p*q := mul_nonneg hp hq
  have hv : 0 ≤ 1-p*q := sub_nonneg.mpr (by simpa using mul_le_mul hp' hq' hq zero_le_one)
  have hk : 0 ≤ 2+t := by linarith
  have lower : (2+t)*(1-t)=1 := by nlinarith
  have upper : (2+t)*(t*t)=1 := by rw [show t*t=1-t by linarith]; exact lower
  by_cases both : t ≤ p ∧ t ≤ q
  · rw [if_pos both, abs_of_nonneg hv]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul both.1 both.2 ht.le hp) hk
    rw [upper] at h
    nlinarith only [mul_le_mul_of_nonneg_right h hv]
  · have prod : p*q ≤ t := by
      by_cases hh : t ≤ p
      · have hqt : q ≤ t := le_of_lt (lt_of_not_ge fun h ↦ both ⟨hh,h⟩)
        exact (by simpa using mul_le_mul_of_nonneg_right hp' hq : p*q ≤ q) |>.trans hqt
      · have hpt : p ≤ t := le_of_lt (lt_of_not_ge hh)
        exact (by simpa using mul_le_mul_of_nonneg_left hq' hp : p*q ≤ p) |>.trans hpt
    rw [if_neg both, zero_sub, abs_neg, abs_of_nonneg hu]
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_left prod 1) hk
    rw [lower] at h
    nlinarith only [mul_le_mul_of_nonneg_right h hu]

/-- A universal factor must pay for an incorrectly included or omitted pair.
These two necessary inequalities already force the golden-ratio factor. -/
theorem pair_factor_lower {t K : ℝ} (ht : 0 < t) (root : t*t+t=1)
    (obstruction : 1 ≤ K*(1-t) ∨ 1 ≤ K*(t*t)) : 2+t ≤ K := by
  have h : (2+t)*(t*t)=1 := by
    rw [show t*t=1-t by linarith]
    nlinarith
  have hk : 1 ≤ K*(t*t) := by rwa [show 1-t = t*t by linarith, or_self] at obstruction
  rw [← h] at hk
  exact le_of_mul_le_mul_right hk (mul_pos ht ht)

/-- For a diagonal pair only one coordinate needs to be chosen. -/
noncomputable def pairMean (p : ℕ → ℝ) (v : ℕ × ℕ) : ℝ :=
  if v.1 = v.2 then p v.1 else p v.1 * p v.2

noncomputable def expectedCount (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ v ∈ Finset.HasAntidiagonal.antidiagonal n, pairMean p v

noncomputable def varianceMass (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ v ∈ Finset.HasAntidiagonal.antidiagonal n, pairMean p v * (1 - pairMean p v)

/-- The same deterministic threshold rounds all ordered representation counts,
including the diagonal, with no term depending on the length of the prefix. -/
theorem threshold_count {t : ℝ} (ht : 0 < t) (root : t*t+t=1)
    (p : ℕ → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) (n : ℕ) :
    |(sumRep {i | t ≤ p i} n : ℝ) - expectedCount p n| ≤
      (2+t) * varianceMass p n := by
  classical
  let good (v : ℕ × ℕ) := t ≤ p v.1 ∧ t ≤ p v.2
  have count : (sumRep {i | t ≤ p i} n : ℝ) =
      ∑ v ∈ Finset.HasAntidiagonal.antidiagonal n, if good v then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, sumRep_def]
    simp [good]
  rw [count, expectedCount, ← Finset.sum_sub_distrib, varianceMass, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  by_cases hd : v.1 = v.2
  · have ht1 : t ≤ 1 := by nlinarith [sq_nonneg t]
    simpa [good, pairMean, hd, ht1] using
      (pair_threshold ht root (hp v.2).1 (hp v.2).2 zero_le_one (le_refl (1 : ℝ)))
  · simpa [good, pairMean, hd] using
      (pair_threshold ht root (hp v.1).1 (hp v.1).2 (hp v.2).1 (hp v.2).2)

/-- A low-variance fractional model for the logarithmic law supplies an
explicit witness by applying one fixed threshold to its coordinates. -/
theorem threshold_limit {t c : ℝ} (ht : 0 < t) (root : t*t+t=1)
    (p : ℕ → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (hm : Tendsto (fun n : ℕ ↦ expectedCount p n / Real.log n) atTop (𝓝 c))
    (hv : Tendsto (fun n : ℕ ↦ varianceMass p n / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (sumRep {i | t ≤ p i} n : ℝ) / Real.log n) atTop (𝓝 c) := by
  have upper := hv.const_mul (2+t)
  rw [mul_zero] at upper
  have gap : Tendsto (fun n : ℕ ↦ (sumRep {i | t ≤ p i} n : ℝ) / Real.log n -
      expectedCount p n / Real.log n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) _ upper
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    rw [← sub_div, abs_div, abs_of_pos hl, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (threshold_count ht root p hp n) hl.le
  simpa only [sub_add_cancel, zero_add] using gap.add hm

/-- Squaring the marginals retains exactly the second term of the variance mass. -/
theorem variance_as_difference (p : ℕ → ℝ) (n : ℕ) :
    varianceMass p n = expectedCount p n - expectedCount (fun i ↦ (p i)^2) n := by
  unfold varianceMass expectedCount
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : v.1 = v.2 <;> simp [pairMean, h] <;> ring

/-- A common logarithmic limit before and after squaring the marginals is
equivalent to the ordered representation limit for an ordinary set. -/
theorem two_moments_iff (c : ℝ) :
    (∃ A : Set ℕ, Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ)/Real.log n) atTop (𝓝 c)) ↔
      ∃ p : ℕ → ℝ, (∀ i, p i ∈ Set.Icc 0 1) ∧
        Tendsto (fun n : ℕ ↦ expectedCount p n / Real.log n) atTop (𝓝 c) ∧
        Tendsto (fun n : ℕ ↦ expectedCount (fun i ↦ (p i)^2) n / Real.log n) atTop (𝓝 c) := by
  classical
  let t : ℝ := (Real.sqrt 5 - 1) / 2
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have ht : 0 < t := by
    dsimp [t]
    have h : 1 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have root : t*t+t=1 := by dsimp [t]; nlinarith
  constructor
  · rintro ⟨A, ha⟩
    let p (i : ℕ) : ℝ := if i ∈ A then 1 else 0
    have hp (i : ℕ) : p i ∈ Set.Icc 0 1 := by by_cases h : i ∈ A <;> simp [p, h]
    have sqp : (fun i ↦ (p i)^2) = p := by
      funext i
      by_cases h : i ∈ A <;> simp [p, h]
    have set_eq : {i | t ≤ p i} = A := by
      ext i
      have ht1 : t ≤ 1 := by nlinarith [sq_nonneg t]
      by_cases h : i ∈ A <;> simp [p, h, ht1, not_le.mpr ht]
    have he (n : ℕ) : expectedCount p n = (sumRep A n : ℝ) := by
      have bound := threshold_count ht root p hp n
      rw [set_eq, variance_as_difference, sqp, sub_self, mul_zero,
        abs_nonpos_iff, sub_eq_zero] at bound
      exact bound.symm
    refine ⟨p, hp, ?_, ?_⟩
    · simpa only [he] using ha
    · simpa only [sqp, he] using ha
  · rintro ⟨p,hp,hm,hsq⟩
    refine ⟨_, threshold_limit ht root p hp hm ?_⟩
    simpa only [variance_as_difference, sub_div, sub_self] using hm.sub hsq

/-- Match the upstream type while retaining the nonzero-constant requirement. -/
theorem original_iff_two_moments : (type_of% @Erdos66.erdos_66) ↔
    ∃ (c : ℝ) (p : ℕ → ℝ), c ≠ 0 ∧ (∀ i, p i ∈ Set.Icc 0 1) ∧
      Tendsto (fun n : ℕ ↦ expectedCount p n / Real.log n) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ ↦ expectedCount (fun i ↦ (p i)^2) n / Real.log n) atTop (𝓝 c) := by
  constructor
  · rintro ⟨A,c,hc,ha⟩
    obtain ⟨p,hp,hm,hsq⟩ := (two_moments_iff c).mp ⟨A,ha⟩
    exact ⟨c,p,hc,hp,hm,hsq⟩
  · rintro ⟨c,p,hc,hp,hm,hsq⟩
    obtain ⟨A,ha⟩ := (two_moments_iff c).mpr ⟨p,hp,hm,hsq⟩
    exact ⟨A,c,hc,ha⟩

/-- Every contiguous interval in a sequence with one point in each adjacent
pair differs from half its length by at most one. -/
theorem paired_interval (f : ℕ → ℝ) (unit : ∀ i, f i ∈ Set.Icc 0 1)
    (pair : ∀ i, f (2*i) + f (2*i+1) = 1) (a b : ℕ) :
    |((∑ i ∈ Finset.range b, f i) - ∑ i ∈ Finset.range a, f i) -
      ((b : ℝ) - a)/2| ≤ 1 := by
  have even_sum (k : ℕ) : (∑ i ∈ Finset.range (2*k), f i) = (k : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1)=(2*k+1)+1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      push_cast
      linarith [pair k]
  have bound (n : ℕ) : |(∑ i ∈ Finset.range n, f i) - (n : ℝ)/2| ≤ 1/2 := by
    let k := n/2
    have split : n=2*k ∨ n=2*k+1 := by dsimp [k]; omega
    rcases split with he | ho
    · rw [he, even_sum]
      push_cast
      rw [show (k : ℝ) - 2*k/2 = 0 by ring, abs_zero]
      norm_num
    · rw [ho, Finset.sum_range_succ, even_sum]
      push_cast
      rw [abs_le]
      constructor <;> linarith [(unit (2*k)).1, (unit (2*k)).2]
  have ha := abs_le.mp (bound a)
  have hb := abs_le.mp (bound b)
  rw [abs_le]
  constructor <;> linarith

/-- On the first half of the next shell the missing reference mass pays for
three extra copies of the middle-middle integral. -/
theorem next_shell_margin {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    3*s / Real.sqrt (1+s) ≤ 4*Real.sqrt s / Real.sqrt (2+s) := by
  have ha : 0 < 1+s := by linarith
  have hb : 0 < 2+s := by linarith
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)).mpr
  have h : 9*s*(2+s) ≤ 16*(1+s) := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hs : (3*s*Real.sqrt (2+s))^2 ≤ (4*Real.sqrt s*Real.sqrt (1+s))^2 := by
    simp only [mul_pow, Real.sq_sqrt h0, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    nlinarith only [mul_le_mul_of_nonneg_right h h0]
  exact le_of_sq_le_sq hs (by positivity)

/-- Excluding every coordinate used in another selected row leaves mutually
disjoint private sets. The rows themselves may overlap. -/
theorem private_disjoint {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (chosen : Finset ι) (support : ι → Finset κ) {j k : ι}
    (hj : j ∈ chosen) (hne : j ≠ k) :
    Disjoint ((support j).filter fun i ↦ ∀ t ∈ chosen, t ≠ j → i ∉ support t)
      ((support k).filter fun i ↦ ∀ t ∈ chosen, t ≠ k → i ∉ support t) := by
  apply Finset.disjoint_left.mpr
  intro i hi hk
  exact (Finset.mem_filter.mp hk).2 j hj hne (Finset.mem_filter.mp hi).1

end Erdos66Bridge

#print axioms Erdos66Bridge.row_column_mass
#print axioms Erdos66Bridge.majority_error
#print axioms Erdos66Bridge.pair_threshold
#print axioms Erdos66Bridge.pair_factor_lower
#print axioms Erdos66Bridge.threshold_count
#print axioms Erdos66Bridge.threshold_limit
#print axioms Erdos66Bridge.variance_as_difference
#print axioms Erdos66Bridge.two_moments_iff
#print axioms Erdos66Bridge.original_iff_two_moments
#print axioms Erdos66Bridge.paired_interval
#print axioms Erdos66Bridge.next_shell_margin
#print axioms Erdos66Bridge.private_disjoint
