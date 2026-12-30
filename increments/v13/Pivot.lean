import Certificate

namespace V13.Gram

def pivot {n : ℕ} (M : Mat (n+1)) : Mat n := fun i j =>
  M 0 0 * M i.succ j.succ - M 0 i.succ * M 0 j.succ

def pivots : {n : ℕ} → Mat n → Bool
  | 0, _ => true
  | _+1, M => decide (0 < M 0 0) && pivots (pivot M)

def validMatrix {n : ℕ} (M : Mat n) : Bool :=
  decide (∀ i j, M i j = M j i) && pivots M

noncomputable section
variable {n : ℕ}

theorem sumSquare (X : Fin n → E) (a : Row n) :
    ‖lin X a‖^2 = ∑ i, ∑ j, (a i:ℝ)*(a j:ℝ)*inner ℝ (X i) (X j) := by
  rw [← real_inner_self_eq_norm_sq,bilinear]
  simp only [Int.cast_mul]

theorem pivotId (M : Mat (n+1)) (sym : ∀ i j, M i j=M j i) (X : Fin (n+1) → E) :
    (M 0 0:ℝ) * form X M =
      ‖lin X (M 0)‖^2 + form (fun i : Fin n => X i.succ) (pivot M) := by
  have deflate (i j : Fin (n+1)) :
      ((M 0 0:ℝ)*(M i j:ℝ) - (M 0 i:ℝ)*(M 0 j:ℝ)) * inner ℝ (X i) (X j) =
      (M 0 0:ℝ) * ((M i j:ℝ)*inner ℝ (X i) (X j)) -
       (M 0 i:ℝ)*(M 0 j:ℝ)*inner ℝ (X i) (X j) := by ring
  rw [sumSquare,← sub_eq_iff_eq_add',form,Finset.mul_sum,← Finset.sum_sub_distrib]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    arg 2; ext j; rw [← deflate]
  rw [Fin.sum_univ_succ]
  simp only [sub_self,zero_mul,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ,sym i.succ 0]
  simp only [mul_comm (M 0 i.succ : ℝ) (M 0 0 : ℝ),sub_self,zero_mul,zero_add,
    pivot,Int.cast_sub,Int.cast_mul]

theorem pivotSym (M : Mat (n+1)) (sym : ∀ i j, M i j=M j i) :
    ∀ i j, pivot M i j = pivot M j i := by
  intro i j
  unfold pivot
  rw [sym i.succ j.succ,mul_comm (M 0 i.succ) (M 0 j.succ)]

theorem pivotPositive (M : Mat n) (sym : ∀ i j, M i j=M j i) (yes : pivots M = true)
    (X : Fin n → E) (nonzero : ∃ i, X i ≠ 0) : 0 < form X M := by
  induction n with
  | zero =>
    obtain ⟨i,_⟩ := nonzero; exact Fin.elim0 i
  | succ n ih =>
    rw [pivots,Bool.and_eq_true,decide_eq_true_eq] at yes
    have pos : (0:ℝ) < (M 0 0:ℝ) := by exact_mod_cast yes.1
    apply (mul_lt_mul_iff_right₀ pos).mp
    rw [pivotId M sym, mul_zero]
    let Y := fun i : Fin n => X i.succ
    by_cases nz : ∃ i, Y i ≠ 0
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (ih _ (pivotSym M sym) yes.2 Y nz)
    push Not at nz
    have zero : ∀ i : Fin n, X i.succ = 0 := nz
    have root : X 0 ≠ 0 := by
      intro e; obtain ⟨i,d⟩ := nonzero
      induction i using Fin.cases with
      | zero => exact d e
      | succ i => exact d (zero i)
    have eq : lin X (M 0) = (M 0 0:ℝ) • X 0 := by
      rw [lin,Fin.sum_univ_succ]
      simp [zero]
    rw [eq]
    have f : 0 < ‖(M 0 0:ℝ) • X 0‖^2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero pos.ne' root))
    simpa [form,zero] using f

theorem checkPivot (r : Fin n) (ts : List (Term n)) (M : Mat n) (qs : List ℕ)
    (pass : validMatrix (plus M (combine ts qs)) = true) :
    positiveGiven r ts M := by
  intro X nz ok
  rw [validMatrix,Bool.and_eq_true,decide_eq_true_eq] at pass
  have p := pivotPositive _ pass.1 pass.2 X ⟨r,nz⟩
  rw [addForm] at p
  exact lt_of_lt_of_le p (add_le_of_nonpos_right (negative ok qs))

end
end V13.Gram
