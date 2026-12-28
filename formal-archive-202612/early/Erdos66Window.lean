import Mathlib.Analysis.SpecialFunctions.Log.Basic
import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution

/-!
A one-sided Tauberian criterion for the ordered representation counts in Erdős
problem 66. The window length is fixed before sending the initial index to infinity.
-/

open Filter Finset AdditiveCombinatorics
open scoped Topology

namespace Erdos66Window

/-- Mean over `k` consecutive indices starting at `n`. -/
noncomputable def mean (u : ℕ → ℝ) (n k : ℕ) : ℝ := (∑ h ∈ range k, u (n + h)) / k

/-- Each accuracy has a fixed positive window size that works everywhere on a tail. -/
def windows (u : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, |mean u n k - c| < ε

/-- All sufficiently late positive increments are smaller than any fixed tolerance. -/
def smallRises (u : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, u (n + 1) - u n ≤ δ

private theorem advance {u : ℕ → ℝ} {δ : ℝ} {M n : ℕ} (hn : M ≤ n)
    (hstep : ∀ t ≥ M, u (t + 1) - u t ≤ δ) (h : ℕ) :
    u (n + h) ≤ u n + (h : ℝ) * δ := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hs := hstep (n + h) (by omega)
    rw [Nat.add_succ, Nat.cast_succ]
    linarith

private theorem mean_le {u : ℕ → ℝ} {n k : ℕ} {b : ℝ} (hk : 0 < k)
    (hb : ∀ h < k, u (n+h) ≤ b) : mean u n k ≤ b := by
  have hsum := Finset.sum_le_sum (s := range k) (g := fun _ ↦ b)
    (fun h hh ↦ hb h (mem_range.mp hh))
  unfold mean
  apply (div_le_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mpr
  simpa [mul_comm] using hsum

private theorem le_mean {u : ℕ → ℝ} {n k : ℕ} {b : ℝ} (hk : 0 < k)
    (hb : ∀ h < k, b ≤ u (n+h)) : b ≤ mean u n k := by
  have hsum := Finset.sum_le_sum (s := range k) (f := fun _ ↦ b)
    (fun h hh ↦ hb h (mem_range.mp hh))
  unfold mean
  apply (le_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)).mpr
  simpa [mul_comm] using hsum

/-- Forward and backward windows recover the value using upper bounds on increments. -/
theorem tendsto_of_windows {u : ℕ → ℝ} {c : ℝ} (hw : windows u c) (hr : smallRises u) :
    Tendsto u atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk, hwin⟩ := hw (ε / 2) (by linarith)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let δ := (ε / 2) / (k : ℝ)
  have hδ : 0 < δ := div_pos (by linarith) hk'
  have hprod : (k : ℝ) * δ = ε / 2 := by
    dsimp [δ]
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hk')]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hwin
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hr δ hδ)
  refine ⟨max M N + k, ?_⟩
  intro n hn
  have hforward : mean u n k ≤ u n + ε / 2 := by
    apply mean_le hk
    intro h hh
    have hbound : (h : ℝ) * δ ≤ (k : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hh.le) hδ.le
    linarith [advance (n := n) (by omega : M ≤ n) hM h]
  have hback : u n - ε / 2 ≤ mean u (n-k) k := by
    apply le_mean hk
    intro h hh
    let s := n-k+h
    have hs : s ≤ n := by dsimp [s]; omega
    have hsk : n-s ≤ k := by dsimp [s]; omega
    have hstart : M ≤ s := by dsimp [s]; omega
    have hv := advance hstart hM (n-s)
    rw [Nat.add_sub_of_le hs] at hv
    have hbound : ((n-s : ℕ) : ℝ) * δ ≤ (k : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) hδ.le
    change u n - ε / 2 ≤ u s
    linarith
  have h1 := (abs_lt.mp (hN n (by omega))).1
  have h2 := (abs_lt.mp (hN (n-k) (by omega))).2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Both conditions are also necessary. -/
theorem tendsto_iff_windows_smallRises {u : ℕ → ℝ} {c : ℝ} :
    Tendsto u atTop (𝓝 c) ↔ windows u c ∧ smallRises u := by
  refine ⟨fun h ↦ ?_, fun h ↦ tendsto_of_windows h.1 h.2⟩
  rw [Metric.tendsto_atTop] at h
  constructor
  · intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨1, Nat.zero_lt_one, eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩⟩
    simpa [mean, Real.dist_eq] using hN n hn
  · intro δ hδ
    obtain ⟨N, hN⟩ := h (δ/2) (by linarith)
    refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    have h2 := hN (n+1) (by omega)
    rw [Real.dist_eq, abs_lt] at h1 h2
    linarith [h1.1, h2.2]

/-- An exact reformulation for the original ordered additive representation function. -/
theorem erdos66_iff :
    (∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) ↔
    ∃ (A : Set ℕ) (c : ℝ), c ≠ 0 ∧
      windows (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) c ∧
      smallRises (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) := by
  simp only [tendsto_iff_windows_smallRises]

/-- At the last residue of a block the two remainder digits add without a carry. -/
theorem last_residue_quotients {a b L m : ℕ} (hL : 0 < L)
    (ht : a + b + 1 = L * (m + 1)) : a / L + b / L = m := by
  let s := a / L + b / L
  have hrem : L * s + (a % L + b % L + 1) = L * (m + 1) := by
    rw [← ht]
    dsimp [s]
    rw [Nat.mul_add]
    have hx := Nat.mod_add_div a L
    have hy := Nat.mod_add_div b L
    omega
  have ha := Nat.mod_lt a hL
  have hb := Nat.mod_lt b hL
  change s = m
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hmul := Nat.mul_le_mul_left L (show s + 2 ≤ m + 1 by omega)
    rw [Nat.mul_add, Nat.mul_two] at hmul
    omega
  · have hmul := Nat.mul_le_mul_left L (show m + 1 ≤ s by omega)
    omega

open scoped Classical in
/-- A missing sum of occupied block indices gives a missing integer sum. -/
theorem missing_block_sum {A : Set ℕ} {L m : ℕ} (hL : 0 < L)
    (hmiss : ∀ a ∈ A, ∀ b ∈ A, a / L + b / L ≠ m) :
    sumRep A (L * (m + 1) - 1) = 0 := by
  rw [sumRep_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ hp
  obtain ⟨hs, ha, hb⟩ := Finset.mem_filter.mp hp
  have hadd := Finset.mem_antidiagonal.mp hs
  have hpos : 0 < L * (m + 1) := Nat.mul_pos hL (by omega)
  exact hmiss a ha b hb (last_residue_quotients hL (by change a + b = _ at hadd; omega))

end Erdos66Window
