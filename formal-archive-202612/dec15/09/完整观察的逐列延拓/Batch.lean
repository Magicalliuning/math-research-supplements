import Mathlib.Tactic
namespace Erdos564Batch
open Finset

/-- Direction reversal is a counting argument, with a factor of two loss. -/
theorem reverseCut {I J : Type*} (S : Finset I) (U T : Finset J)
    (f : I → J → ℝ) (nn : ∀ i j, 0 ≤ f i j)
    (sub : T ⊆ U) (maj : (U.card : ℝ) < 2 * T.card)
    (hs : S.Nonempty) {e : ℝ} (he : 0 < e)
    (good : ∀ j ∈ T, e*S.card ≤ ∑ i ∈ S, f i j) :
    ∃ i ∈ S, (e/2)*U.card ≤ ∑ j ∈ U, f i j := by
  by_contra! low
  have upper := sum_lt_sum_of_nonempty hs low
  rw [sum_const, nsmul_eq_mul, sum_comm] at upper
  have lower : ∑ _j ∈ T, e*S.card ≤ ∑ j ∈ U, ∑ i ∈ S, f i j :=
    (sum_le_sum good).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => sum_nonneg fun i _ => nn i j))
  rw [sum_const, nsmul_eq_mul] at lower
  have pos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have big := mul_lt_mul_of_pos_left maj (mul_pos he pos)
  linarith

theorem filtered {a b d : ℝ} (nd : 0 ≤ d) (sd : d < 1)
    (lo : 1-d ≤ b) (hi : a ≤ d) : a/b ≤ d/(1-d) := by
  have pos : 0 < 1-d := by linarith
  exact (div_le_div_of_nonneg_right hi (pos.le.trans lo)).trans
    (div_le_div_of_nonneg_left nd pos lo)

theorem step {d t : ℝ} (h : d ≤ 1/2) (t0 : 0 ≤ t) (sm : d*d ≤ t/2) :
    d/(1-d) + 2*t ≤ d + 4*t := by
  have pos : 0 < 1-d := by linarith
  have v : d/(1-d) ≤ d+t := by
    apply (div_le_iff₀ pos).2
    nlinarith [mul_le_mul_of_nonneg_right h t0]
  linarith

theorem accumulated {q t : ℝ} (hq : 1 ≤ q) (ht : 0 ≤ t) (size : 32*q^2*t ≤ 1) :
    ∀ j : ℕ, (j : ℝ) ≤ q → 4*(j : ℝ)*t ≤ 1/2 ∧ (4*(j : ℝ)*t)^2 ≤ t/2 := by
  intro j hj
  have hq2 : q ≤ q^2 := by nlinarith
  have hj2 : (j : ℝ)^2 ≤ q^2 := pow_le_pow_left₀ (by positivity) hj 2
  constructor
  · linarith [mul_le_mul_of_nonneg_right (hj.trans hq2) ht]
  · have h := mul_le_mul_of_nonneg_right size ht
    linarith [mul_le_mul_of_nonneg_right hj2 (sq_nonneg t)]

theorem batchError (a : ℕ → ℝ) (q : ℕ) {t : ℝ}
    (start : a 0 = 0) (pos : 0 ≤ t) (hq : 1 ≤ (q : ℝ)) (bound : 32*(q : ℝ)^2*t ≤ 1)
    (inc : ∀ j : ℕ, j < q → ∀ d : ℝ, a j ≤ d → d ≤ 1/2 →
      a (j+1) ≤ d/(1-d) + 2*t) : ∀ j : ℕ, j ≤ q → a j ≤ 4*(j : ℝ)*t := by
  intro j hj
  induction j with
  | zero => simp [start]
  | succ j ih =>
    have lt : j < q := hj
    obtain ⟨small, sq⟩ := accumulated hq pos bound j (by exact_mod_cast lt.le)
    have s := step small pos (by linarith)
    have r := inc j lt _ (ih lt.le) small
    push_cast
    linarith

theorem columnMass {p a b : ℝ} (history : 0 < a) (factor : 0 < p)
    (law : b = p*a) : 0 < b := by rw [law]; exact mul_pos factor history

theorem samples {n c x y : ℝ} (hc : 0 < c) (q : 0 < n)
    (h : n*c < x) (k : x ≤ n*y) : c < y ∧ 0 < y := by
  have w := lt_of_mul_lt_mul_left (h.trans_le k) q.le
  exact ⟨w, hc.trans w⟩

#print axioms reverseCut
#print axioms filtered
#print axioms step
#print axioms accumulated
#print axioms batchError
#print axioms columnMass
#print axioms samples
end Erdos564Batch
