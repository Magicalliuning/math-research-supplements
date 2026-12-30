import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution

/-! Alternating samples of translates of long intervals. -/

namespace Erdos66AlternatingRuns

open Finset

def alt (k : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range k, (f (2*i) - f (2*i+1))

theorem telescope (k : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range k, (f (2*i) - f (2*i+2))) = f 0 - f (2*k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, Nat.mul_succ]; ring

theorem on_increasing (k : ℕ) (f : ℕ → ℝ)
    (h : ∀ i j, i ≤ j → j ≤ 2*k → f i ≤ f j) :
    f 0 - f (2*k) ≤ alt k f ∧ alt k f ≤ 0 := by
  constructor
  · rw [← telescope k f]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact sub_le_sub_left (h _ _ (by omega) (by omega)) _
  · apply sum_nonpos
    intro i hi
    have hi' := mem_range.mp hi
    exact sub_nonpos.mpr (h _ _ (by omega) (by omega))

theorem on_decreasing (k : ℕ) (f : ℕ → ℝ)
    (h : ∀ i j, i ≤ j → j ≤ 2*k → f j ≤ f i) :
    0 ≤ alt k f ∧ alt k f ≤ f 0 - f (2*k) := by
  constructor
  · apply sum_nonneg
    intro i hi
    have hi' := mem_range.mp hi
    exact sub_nonneg.mpr (h _ _ (by omega) (by omega))
  · rw [← telescope k f]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact sub_le_sub_left (h _ _ (by omega) (by omega)) _

def hit (lo hi : ℕ) (pos : ℕ → ℕ) (i : ℕ) : ℝ :=
  if lo ≤ pos i ∧ pos i < hi then 1 else 0

theorem long_interval (k lo hi : ℕ) (pos : ℕ → ℕ) (hm : Monotone pos)
    (hlen : pos (2*k) - pos 0 ≤ hi - lo) :
    -hit lo hi pos (2*k) ≤ alt k (hit lo hi pos) ∧
      alt k (hit lo hi pos) ≤ hit lo hi pos 0 := by
  have hn (i : ℕ) : 0 ≤ hit lo hi pos i := by unfold hit; split <;> norm_num
  by_cases hempty : hi ≤ lo
  · have hz (i : ℕ) : hit lo hi pos i = 0 := by simp [hit, show ¬(lo ≤ pos i ∧ pos i < hi) by omega]
    simp [alt, hz]
  by_cases hleft : lo ≤ pos 0
  · have h := on_decreasing k (hit lo hi pos) (by
      intro i j hij _
      have h₁ := hleft.trans (hm (Nat.zero_le i))
      have h₂ := hm hij
      unfold hit
      split <;> split <;> norm_num
      omega)
    constructor <;> linarith [hn (2*k)]
  · have hright : pos (2*k) < hi := by omega
    have h := on_increasing k (hit lo hi pos) (by
      intro i j hij hj
      have h₁ := (hm hj).trans_lt hright
      have h₂ := hm hij
      unfold hit
      split <;> split <;> norm_num
      omega)
    constructor <;> linarith [hn 0]

theorem mixture {ι : Type*} (s : Finset ι) (k : ℕ) (w : ι → ℝ)
    (f : ι → ℕ → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a)
    (hf : ∀ a ∈ s, -f a (2*k) ≤ alt k (f a) ∧ alt k (f a) ≤ f a 0) :
    let g := fun i ↦ ∑ a ∈ s, w a * f a i;
    -g (2*k) ≤ alt k g ∧ alt k g ≤ g 0 := by
  dsimp only
  have he : alt k (fun i ↦ ∑ a ∈ s, w a * f a i) = ∑ a ∈ s, w a * alt k (f a) := by
    simp only [alt, ← sum_sub_distrib, mul_sum, mul_sub]
    rw [sum_comm]
  rw [he, ← sum_neg_distrib]
  constructor
  · apply sum_le_sum
    intro a ha
    simpa only [mul_neg] using mul_le_mul_of_nonneg_left (hf a ha).1 (hw a ha)
  · exact sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hf a ha).2 (hw a ha)

theorem flatness_test (k : ℕ) (b u : ℕ → ℝ) (target err : ℝ)
    (hlower : -u (2*k) ≤ alt k u)
    (hflat : ∀ i ≤ 2*k, |(b i + u i) - target| ≤ err) :
    alt k b ≤ u (2*k) + 2*k*err := by
  have he : alt k b + alt k u = alt k (fun i ↦ b i + u i) := by
    unfold alt
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have hs : alt k (fun i ↦ b i + u i) ≤ ∑ _i ∈ range k, (2*err) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have h₁ := (abs_le.mp (hflat (2*i) (by omega))).2
    have h₂ := (abs_le.mp (hflat (2*i+1) (by omega))).1
    dsimp
    linarith
  simp only [sum_const, card_range, nsmul_eq_mul] at hs
  linarith

open Filter AdditiveCombinatorics
open scoped Topology

/-- A sequence of sampled windows whose residual oscillation exceeds the endpoint
budget rules out convergence of the actual ordered representation counts for `A`. -/
theorem excludes_candidate (A : Set ℕ) (c gain : ℝ) (k : ℕ)
    (row : ℕ → ℕ → ℕ) (b u : ℕ → ℕ → ℝ) (hgap : c < gain)
    (hrow : ∀ i ≤ 2*k, Tendsto (fun n ↦ row n i) atTop atTop)
    (hfit : ∀ i ≤ 2*k, Tendsto (fun n ↦ b n i + u n i -
      (sumRep A (row n i) : ℝ) / Real.log (row n i)) atTop (𝓝 0))
    (hbase : ∀ᶠ n in atTop, gain ≤ alt k (b n))
    (hend : ∀ᶠ n in atTop, 0 ≤ b n (2*k))
    (hcorr : ∀ᶠ n in atTop, -u n (2*k) ≤ alt k (u n)) :
    ¬Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c) := by
  intro hc
  have htotal (i : ℕ) (hi : i ≤ 2*k) :
      Tendsto (fun n ↦ b n i + u n i) atTop (𝓝 c) := by
    have h := (hfit i hi).add (hc.comp (hrow i hi))
    simpa [Function.comp_def] using h
  have hdiff (i : ℕ) (hi : i ∈ range k) :
      Tendsto (fun n ↦ (b n (2*i) + u n (2*i)) -
        (b n (2*i+1) + u n (2*i+1))) atTop (𝓝 0) := by
    have h := mem_range.mp hi
    simpa using (htotal (2*i) (by omega)).sub (htotal (2*i+1) (by omega))
  have ha : Tendsto (fun n ↦ alt k (fun i ↦ b n i + u n i)) atTop (𝓝 0) := by
    simpa [alt] using tendsto_finsetSum (range k) hdiff
  have hl : Tendsto (fun n ↦ alt k (fun i ↦ b n i + u n i) +
      (b n (2*k) + u n (2*k))) atTop (𝓝 c) := by
    simpa using ha.add (htotal (2*k) le_rfl)
  apply hgap.not_ge
  apply ge_of_tendsto hl
  filter_upwards [hbase, hend, hcorr] with n h₁ h₂ h₃
  have he : alt k (fun i ↦ b n i + u n i) = alt k (b n) + alt k (u n) := by
    unfold alt
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  linarith

#print axioms telescope
#print axioms on_increasing
#print axioms on_decreasing
#print axioms long_interval
#print axioms mixture
#print axioms flatness_test
#print axioms excludes_candidate

end Erdos66AlternatingRuns
