import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! A finite list of independent non-isolation factors approximates a
chosen target from above. All estimates are real inequalities. -/
namespace OMA.S_half_connected_spanning_subgraphs.Tune
open Finset
open scoped Classical

noncomputable def step (d : ℕ) : ℝ := (1/2:ℝ)^d
noncomputable def keep (d : ℕ) : ℝ := 1 - step d
noncomputable def cum (d : ℕ → ℕ) (r : ℕ) := ∏ j ∈ range r, keep (d j)

lemma step_pos (d : ℕ) : 0 < step d := by unfold step;positivity
lemma step_le (d : ℕ) : step d ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
lemma step_mono {d e : ℕ} (h : d ≤ e) : step e ≤ step d :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
lemma keep_ge (d : ℕ) : 0 ≤ keep d := sub_nonneg.mpr (step_le d)
lemma keep_le (d : ℕ) : keep d ≤ 1 := sub_le_self _ (step_pos d).le
lemma step_succ (d : ℕ) : step (d+1) = step d/2 := by
  unfold step; rw [pow_succ];ring

lemma lower_pow (t : ℝ) (_ht : 0 ≤ t) (hu : t ≤ 1) (r : ℕ) :
    1 - r*t ≤ (1-t)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,Nat.cast_add_one]
    have he := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu)
    linarith only [he, show 0 ≤ (r:ℝ)*t^2 by positivity]

lemma upper_pow (t : ℝ) (_ht : 0 ≤ t) (hu : t ≤ 1) (r : ℕ) :
    (1-t)^r * (1+r*t) ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,Nat.cast_add_one]
    have he : (1-t)*(1+((r:ℝ)+1)*t) ≤ 1+r*t := by
      linarith only [show 0 ≤ ((r:ℝ)+1)*t^2 by positivity]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left he (pow_nonneg (sub_nonneg.mpr hu) r)).trans ih

lemma initial (s : ℕ) : keep s ^ (2*2^s) ≤ 1/3 := by
  have h := upper_pow _ (step_pos s).le (step_le s) (2*2^s)
  have ht : ((2*2^s:ℕ):ℝ)*step s = 2 := by
    unfold step;push_cast;rw [one_div_pow];field_simp
  rw [ht] at h
  unfold keep;linarith

lemma refine_step {s : ℕ} (h : 2 ≤ s) : keep (s+1)^3 ≤ keep s := by
  have hu : step s ≤ 1/4 := (step_mono h).trans (by norm_num [step])
  have hp := step_pos s
  unfold keep
  rw [step_succ]
  linarith only [hp,mul_le_mul_of_nonneg_left hu hp.le,pow_nonneg hp.le 3]

lemma take_some {p x y : ℝ} {k : ℕ} (hp : y ≤ p) (ha : p*x^k < y) :
    ∃ j, j < k ∧ y ≤ p*x^j ∧ p*x^j*x < y := by
  have hex : ∃ j : ℕ, p*x^j < y := ⟨k,ha⟩
  have h0 : Nat.find hex ≠ 0 := by
    intro he; have := Nat.find_spec hex
    rw [he,pow_zero,mul_one] at this
    exact (not_lt_of_ge hp) this
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hk := Nat.find_min' hex ha
  have hl := Nat.find_min hex (show j < Nat.find hex by omega)
  have hh := Nat.find_spec hex
  rw [hj,pow_succ,← mul_assoc] at hh
  exact ⟨j,by omega,le_of_not_gt hl,hh⟩

lemma append_const (d : ℕ → ℕ) (r q s : ℕ) :
    cum (fun i => if i < r then d i else s) (r+q) = cum d r * keep s ^ q := by
  unfold cum
  rw [prod_range_add]
  congr 1
  · exact prod_congr rfl fun i hi => by simp only [if_pos (mem_range.mp hi)]
  · simp

lemma greedy {s m : ℕ} (hs : 2 ≤ s) (hm : s ≤ m) (y : ℝ)
    (hy : 1/3 < y) (hy' : y ≤ 1) :
    ∃ (r : ℕ) (d : ℕ → ℕ), r ≤ 2*2^s + 2*m ∧
      (∀ j < r, s ≤ d j ∧ d j ≤ m) ∧ y ≤ cum d r ∧ cum d r * keep m < y := by
  induction m,hm using Nat.le_induction with
  | base =>
    have hh : 1 * keep s ^ (2*2^s) < y := by rw [one_mul];exact (initial s).trans_lt hy
    obtain ⟨r,h1,h2,h3⟩ := take_some hy' hh
    refine ⟨r,fun _ => s,by omega,fun _ _ => ⟨le_rfl,le_rfl⟩,?_⟩
    simpa [cum] using And.intro h2 h3
  | succ m hsm ih =>
    obtain ⟨r,d,h1,h2,h3,h4⟩ := ih
    have hp : 0 ≤ cum d r := by linarith
    have h5 := (mul_le_mul_of_nonneg_left (refine_step (hs.trans hsm)) hp).trans_lt h4
    obtain ⟨j,hj,hlo,hhi⟩ := take_some h3 h5
    refine ⟨r+j,fun i => if i < r then d i else m+1,by omega,?_,?_⟩
    · intro i _
      dsimp only
      split
      next hi => exact ⟨(h2 i hi).1,(h2 i hi).2.trans (Nat.le_succ _)⟩
      next => omega
    rw [append_const]
    exact ⟨hlo,hhi⟩

theorem tune {s m : ℕ} (hs : 2 ≤ s) (hm : s ≤ m) (y : ℝ)
    (hy : 1/3 < y) (hy' : y ≤ 1) :
    ∃ (r : ℕ) (d : ℕ → ℕ), r ≤ 2*2^s + 2*m ∧
      (∀ j < r, s ≤ d j ∧ d j ≤ m) ∧ y ≤ cum d r ∧ cum d r < y + step m := by
  obtain ⟨r,d,h,h1,h2,h3⟩ := greedy hs hm y hy hy'
  have he : cum d r ≤ 1 := by
    unfold cum
    exact prod_le_one (fun i _ => keep_ge _) (fun i _ => keep_le _)
  unfold keep at h3
  exact ⟨r,d,h,h1,h2,by linarith only [h3,mul_le_mul_of_nonneg_right he (step_pos m).le]⟩

#print axioms tune
end OMA.S_half_connected_spanning_subgraphs.Tune
