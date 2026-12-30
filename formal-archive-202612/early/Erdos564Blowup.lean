import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

namespace Erdos564Blowup
open Finset

/-- At step i, clone one coordinate s i times. Conditional on the other
coordinates, the new box density is the s i-th power of the old fibre density. -/
theorem box_density {X : Type*} (space : Finset X) (w : ℕ → X → ℝ)
    (s : ℕ → ℕ) (density : ℕ → ℝ) (fibre : ℕ → X → ℝ)
    (hw : ∀ i x, x ∈ space → 0 ≤ w i x) (hn : ∀ i, ∑ x ∈ space, w i x = 1)
    (hf : ∀ i x, x ∈ space → 0 ≤ fibre i x)
    (hold : ∀ i, density i = ∑ x ∈ space, w i x * fibre i x)
    (hnew : ∀ i, density (i+1) = ∑ x ∈ space, w i x * fibre i x ^ s i)
    (n : ℕ) : density 0 ^ (∏ i ∈ range n, s i) ≤ density n := by
  have hpos (i) : 0 ≤ density i := by
    rw [hold]
    exact sum_nonneg fun x hx => mul_nonneg (hw i x hx) (hf i x hx)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (hpos 0) _) ih _).trans ?_
    rw [hnew, hold n]
    exact Real.pow_arith_mean_le_arith_mean_pow space _ _ (hw n) (hn n) (hf n) _

/-- A deterministic embedding changes the Hamming distance by at most the
number of faces through a pair from the same class. -/
theorem support_bound {I E : Type*} [DecidableEq I] [DecidableEq E]
    (bad : Finset E) (pairs : Finset I) (through : I → Finset E)
    (hcover : bad ⊆ pairs.biUnion through) (k : ℕ)
    (hcap : ∀ i ∈ pairs, (through i).card ≤ k - 2) :
    bad.card ≤ pairs.card * (k-2) := by
  calc
    bad.card ≤ (pairs.biUnion through).card := card_le_card hcover
    _ ≤ ∑ i ∈ pairs, (through i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ pairs, (k-2) := sum_le_sum hcap
    _ = _ := by simp

/-- Substituting the sampling rate 3s/(2k) in the deletion inequality. -/
theorem margin_from_sampling (k s e : ℚ) (hk : 0 < k) (hs : 0 < s)
    (hr : 3*s ≤ 2*k)
    (bound : ∀ p : ℚ, 0 ≤ p → p ≤ 1 → p*k - p^3*e ≤ s) :
    4*k^3 ≤ 27*s^2*e := by
  have h := bound (3*s/(2*k)) (by positivity) ((div_le_one (by positivity)).2 hr)
  field_simp at h
  nlinarith

end Erdos564Blowup
