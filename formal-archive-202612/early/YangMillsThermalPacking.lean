import Mathlib.Analysis.Convex.Birkhoff

/-! A finite-temperature spectral window tests both row and column budgets of
a source. Its optimum is attained by a partial permutation, including signed costs. -/
namespace YangMillsThermalPacking
open scoped BigOperators
open Matrix
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def score (C M : Matrix ι ι ℝ) := ∑ i, ∑ j, C i j*M i j

def block (M : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks M (Matrix.diagonal fun i => 1-∑ j, M i j)
    (Matrix.diagonal fun j => 1-∑ i, M i j) M.transpose

theorem block_stochastic (M : Matrix ι ι ℝ) (hn : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j ≤ 1) (hc : ∀ j, ∑ i, M i j ≤ 1) :
    block M ∈ doublyStochastic ℝ (ι ⊕ ι) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_,?_,?_⟩
  · intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hn i j
      | inr j =>
        change (0 : ℝ) ≤ Matrix.diagonal (fun i => 1-∑ j, M i j) i j
        by_cases h : i=j
        · subst j; simpa using sub_nonneg.mpr (hr i)
        · simp [Matrix.diagonal,h]
    | inr i =>
      cases j with
      | inr j => exact hn j i
      | inl j =>
        change (0 : ℝ) ≤ Matrix.diagonal (fun j => 1-∑ i, M i j) i j
        by_cases h : i=j
        · subst j; simpa using sub_nonneg.mpr (hc i)
        · simp [Matrix.diagonal,h]
  · intro i
    cases i <;> simp [block,Fintype.sum_sum_type,Matrix.diagonal,Matrix.transpose_apply]
  · intro j
    cases j <;> simp [block,Fintype.sum_sum_type,Matrix.diagonal,Matrix.transpose_apply]

def corner (σ : Equiv.Perm (ι ⊕ ι)) : Matrix ι ι ℝ :=
  fun i j => σ.permMatrix ℝ (Sum.inl i) (Sum.inl j)

/-- A bound checked on partial permutations bounds the actual matrix.
No positivity of the test costs is required. -/
theorem bound_of_matchings (C M : Matrix ι ι ℝ) (hn : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j ≤ 1) (hc : ∀ j, ∑ i, M i j ≤ 1)
    {b : ℝ} (upper : ∀ σ, score C (corner σ) ≤ b) : score C M ≤ b := by
  classical
  obtain ⟨w,hw,hs,h⟩ := exists_eq_sum_perm_of_mem_doublyStochastic (block_stochastic M hn hr hc)
  have entry (i j : ι) : M i j = ∑ σ, w σ * corner σ i j := by
    have q := congrArg (fun N : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ => N (Sum.inl i) (Sum.inl j)) h
    simpa [block,corner,Matrix.sum_apply,Matrix.smul_apply] using q.symm
  have eqn : score C M = ∑ σ, w σ * score C (corner σ) := by
    unfold score
    simp_rw [entry, Finset.mul_sum]
    calc
      _ = ∑ i, ∑ σ, ∑ j, w σ * (C i j * corner σ i j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro σ _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := Finset.sum_comm
  rw [eqn]
  calc
    _ ≤ ∑ σ, w σ*b := Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (upper σ) (hw σ)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

omit [DecidableEq ι] in
/-- Nonnegative vertex prices certify a window bound without enumerating sources. -/
theorem cover (C M : Matrix ι ι ℝ) (l r : ι → ℝ) (hn : ∀ i j, 0 ≤ M i j)
    (hr : ∀ i, ∑ j, M i j ≤ 1) (hc : ∀ j, ∑ i, M i j ≤ 1)
    (hl : ∀ i, 0 ≤ l i) (hr' : ∀ j, 0 ≤ r j) (bound : ∀ i j, C i j ≤ l i+r j) :
    score C M ≤ (∑ i, l i)+(∑ j, r j) := by
  calc
    _ ≤ ∑ i, ∑ j, (l i+r j)*M i j := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (bound i j) (hn i j)
    _ = (∑ i, l i*(∑ j, M i j)) + ∑ j, r j*(∑ i, M i j) := by
      simp_rw [add_mul,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
    _ ≤ _ := add_le_add (Finset.sum_le_sum (fun i _ => by
      simpa using mul_le_mul_of_nonneg_left (hr i) (hl i)))
      (Finset.sum_le_sum (fun j _ => by simpa using mul_le_mul_of_nonneg_left (hc j) (hr' j)))
end
end YangMillsThermalPacking
