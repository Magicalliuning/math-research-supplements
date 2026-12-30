/-
Copyright 2025–2026 The Formal Conjectures Authors.
Adapted from Formal Conjectures and OpenAI under Apache-2.0.
Modified to compare definitions and theorem types in separate namespaces.
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! These are type comparisons, not proofs of the input propositions. -/
open Finset
namespace B06

namespace Solution

noncomputable def multiZeta : List ℕ → ℝ
  | [] => 1
  | s :: rest => ∑' n : ℕ, (1 / (n + 1 : ℝ) ^ s) * multiZeta.aux rest n
where
  /-- Auxiliary function for `multiZeta`: computes the inner sum
  $\sum_{n_2 > \cdots > n_k > 0, n_2 < \text{bound}} \frac{1}{n_2^{s_2} \cdots n_k^{s_k}}$. -/
  aux : List ℕ → ℕ → ℝ
  | [], _ => 1
  | s :: rest, bound => ∑ m ∈ Finset.range bound, (1 / (m + 1 : ℝ) ^ s) * aux rest m

/-- The *weight* of an MZV index $(s_1, \ldots, s_k)$ is $s_1 + \cdots + s_k$. -/
def weight (s : List ℕ) : ℕ := s.sum

/--
An MZV index is *admissible* if it is either empty or if the first entry is at least 2
and all entries are positive. The empty list convention ensures $\mathcal{Z}_0 = \mathbb{Q}$.
-/
def AdmissibleIndex : List ℕ → Prop
  | [] => True
  | s₁ :: rest => 1 < s₁ ∧ ∀ sᵢ ∈ rest, 0 < sᵢ

/-- The set of all MZV values of weight $n$. -/
def mzvSetOfWeight (n : ℕ) : Set ℝ :=
  multiZeta '' {s | AdmissibleIndex s ∧ weight s = n}

/-- The $\mathbb{Q}$-submodule of $\mathbb{R}$ spanned by all MZVs of weight $n$. -/
noncomputable def mzvSpanOfWeight (n : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (mzvSetOfWeight n)

/--
The conjectured Zagier dimension sequence $d_n$, defined by $d_0 = 1$, $d_1 = 0$, $d_2 = 1$,
and $d_n = d_{n-2} + d_{n-3}$ for $n \geq 3$.
-/
def zagierDim : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | (n + 3) => zagierDim (n + 1) + zagierDim n

def zagier_conjecture : Prop :=
    ∀ n : ℕ, Module.finrank ℚ (mzvSpanOfWeight n) = zagierDim n

def irrational_seven : Prop := ∃ x, Irrational x ∧ riemannZeta 7 = x

def irrational_nine : Prop := ∃ x, Irrational x ∧ riemannZeta 9 = x

def irrational_eleven : Prop := ∃ x, Irrational x ∧ riemannZeta 11 = x

def irrational_odd : Prop := ∀ (n : ℕ) (_hn : 0 < n),
    ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x

def transcendental_three : Prop := Transcendental ℚ (riemannZeta 3)

end Solution

namespace Target

noncomputable def multiZeta : List ℕ → ℝ
  | [] => 1
  | s :: rest => ∑' n : ℕ, (1 / (n + 1 : ℝ) ^ s) * multiZeta.aux rest n
where
  /-- Auxiliary function for `multiZeta`: computes the inner sum
  $\sum_{n_2 > \cdots > n_k > 0, n_2 < \text{bound}} \frac{1}{n_2^{s_2} \cdots n_k^{s_k}}$. -/
  aux : List ℕ → ℕ → ℝ
  | [], _ => 1
  | s :: rest, bound => ∑ m ∈ Finset.range bound, (1 / (m + 1 : ℝ) ^ s) * aux rest m

/-- The *weight* of an MZV index $(s_1, \ldots, s_k)$ is $s_1 + \cdots + s_k$. -/
def weight (s : List ℕ) : ℕ := s.sum

/--
An MZV index is *admissible* if it is either empty or if the first entry is at least 2
and all entries are positive. The empty list convention ensures $\mathcal{Z}_0 = \mathbb{Q}$.
-/
def AdmissibleIndex : List ℕ → Prop
  | [] => True
  | s₁ :: rest => 1 < s₁ ∧ ∀ sᵢ ∈ rest, 0 < sᵢ

/-- The set of all MZV values of weight $n$. -/
noncomputable def mzvSetOfWeight (n : ℕ) : Set ℝ :=
  multiZeta '' {s | AdmissibleIndex s ∧ weight s = n}

/-- The $\mathbb{Q}$-submodule of $\mathbb{R}$ spanned by all MZVs of weight $n$. -/
noncomputable def mzvSpanOfWeight (n : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (mzvSetOfWeight n)

/--
The conjectured Zagier dimension sequence $d_n$, defined by $d_0 = 1$, $d_1 = 0$, $d_2 = 1$,
and $d_n = d_{n-2} + d_{n-3}$ for $n \geq 3$.
-/
def zagierDim : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | (n + 3) => zagierDim (n + 1) + zagierDim n

def zagier_conjecture : Prop :=
    ∀ n : ℕ, Module.finrank ℚ (mzvSpanOfWeight n) = zagierDim n

def irrational_seven : Prop := ∃ x, Irrational x ∧ riemannZeta 7 = x

def irrational_nine : Prop := ∃ x, Irrational x ∧ riemannZeta 9 = x

def irrational_eleven : Prop := ∃ x, Irrational x ∧ riemannZeta 11 = x

def irrational_odd : Prop := ∀ (n : ℕ) (_hn : 0 < n),
    ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x

def transcendental_three : Prop := Transcendental ℚ (riemannZeta 3)

end Target

theorem aux_eq (s : List ℕ) (m : ℕ) :
    Solution.multiZeta.aux s m = Target.multiZeta.aux s m := by
  induction s generalizing m with
  | nil => simp [Solution.multiZeta.aux, Target.multiZeta.aux]
  | cons a s ih => simp only [Solution.multiZeta.aux, Target.multiZeta.aux, ih]

theorem series_eq : Solution.multiZeta = Target.multiZeta := by
  funext s
  cases s with
  | nil => simp [Solution.multiZeta, Target.multiZeta]
  | cons a s => simp only [Solution.multiZeta, Target.multiZeta, aux_eq]

theorem admissible_eq : Solution.AdmissibleIndex = Target.AdmissibleIndex := by
  funext s
  cases s <;> simp [Solution.AdmissibleIndex, Target.AdmissibleIndex]

theorem span_eq : Solution.mzvSpanOfWeight = Target.mzvSpanOfWeight := by
  funext n
  unfold Solution.mzvSpanOfWeight Target.mzvSpanOfWeight Solution.mzvSetOfWeight Target.mzvSetOfWeight
  rw [series_eq, admissible_eq]
  rfl

theorem dimension_eq (n : ℕ) : Solution.zagierDim n = Target.zagierDim n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [Solution.zagierDim, Target.zagierDim]
    | k + 3 =>
      rw [Solution.zagierDim, Target.zagierDim, ih (k + 1) (by omega), ih k (by omega)]

theorem compare_zagier_conjecture : Solution.zagier_conjecture ↔ Target.zagier_conjecture := by
  unfold Solution.zagier_conjecture Target.zagier_conjecture
  rw [span_eq, funext dimension_eq]
#print axioms compare_zagier_conjecture

theorem compare_irrational_seven : Solution.irrational_seven ↔ Target.irrational_seven := Iff.rfl
#print axioms compare_irrational_seven

theorem compare_irrational_nine : Solution.irrational_nine ↔ Target.irrational_nine := Iff.rfl
#print axioms compare_irrational_nine

theorem compare_irrational_eleven : Solution.irrational_eleven ↔ Target.irrational_eleven := Iff.rfl
#print axioms compare_irrational_eleven

theorem compare_irrational_odd : Solution.irrational_odd ↔ Target.irrational_odd := Iff.rfl
#print axioms compare_irrational_odd

theorem compare_transcendental_three : Solution.transcendental_three ↔ Target.transcendental_three := Iff.rfl
#print axioms compare_transcendental_three

end B06
