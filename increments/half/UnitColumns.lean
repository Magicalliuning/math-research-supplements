import Tunable

/-! Adjacency columns with independently tunable degrees. Subtracting
column zero whenever a column starts with one gives a triangular matrix
with diagonal entries ±1. -/
namespace OMA.S_half_connected_spanning_subgraphs.Matching
open SimpleGraph Join Bundle Finset FairStates
open scoped Classical
variable {k : ℕ}

/-- Subtract the constant prefix of each selected nonzero column. -/
def sweep (M : Matrix (Labels k) (Labels k) ℤ) (s : Finset (Labels k)) :=
  Matrix.of fun i j => if j ∈ s then M i j - M 0 j else M i j

lemma sweep_det (M : Matrix (Labels k) (Labels k) ℤ) (h0 : ∀ i, M i 0 = 1)
    (s : Finset (Labels k)) (h : 0 ∉ s) : (sweep M s).det = M.det := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show sweep M ∅ = M by ext; simp [sweep]]
  | @insert j s hj ih =>
    have hh : 0 ∉ s := fun ht => h (mem_insert.mpr (Or.inr ht))
    have hne : j ≠ 0 := fun he => h (mem_insert.mpr (Or.inl he.symm))
    have he : sweep M (insert j s) = Matrix.updateCol (sweep M s) j
        (fun i => sweep M s i j + (-M 0 j) • sweep M s i 0) := by
      ext i t
      by_cases ht : t=j
      · subst t
        simp [Matrix.updateCol_self,sweep,hj,hh,h0,sub_eq_add_neg]
      · rw [Matrix.updateCol_ne ht]
        simp [sweep,ht]
    rw [he,Matrix.det_updateCol_add_smul_self _ hne,ih hh]

theorem staircase (M : Matrix (Labels k) (Labels k) ℤ) (h0 : ∀ i, M i 0 = 1)
    (he : ∀ j : Fin k, ∀ i : Labels k, i < j.succ → M i j.succ = M 0 j.succ)
    (hd : ∀ j : Fin k, |M j.succ j.succ - M 0 j.succ|=1) :
    |M.det|=1 := by
  let S := (univ : Finset (Labels k)).erase 0
  have hs : (0:Labels k) ∉ S := by simp [S]
  have mem (j : Fin k) : j.succ ∈ S := by simp [S]
  have ht : (sweep M S).IsLowerTriangular := by
    intro i j
    change i < j → _
    cases j using Fin.cases with
    | zero => exact fun h => (not_lt_of_ge (Fin.zero_le _) h).elim
    | succ j =>
      intro h
      simp only [sweep,Matrix.of_apply,if_pos (mem j),he _ _ h,sub_self]
  rw [← sweep_det M h0 S hs,Matrix.det_of_isLowerTriangular _ ht,Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  cases i using Fin.cases with
  | zero => simp [sweep,hs,h0]
  | succ j => simpa only [sweep,Matrix.of_apply,if_pos (mem j)] using hd j

def regular (S : Columns k) :=
  ∀ j : Fin k, ((j.succ ∈ S j) ∧ (∀ i ∈ S j, j.succ ≤ i)) ∨ S j = univ.erase j.succ

theorem regular_det (S : Columns k) (hs : regular S) :
    |(matrix (design S) (a k) (b k) (t k)).det| = 1 := by
  have he (i : Labels k) (j : Fin k) :
      matrix (design S) (a k) (b k) (t k) i j.succ = if i ∈ S j then 1 else 0 := by
    simp [matrix,fan_a,fan_b]
  apply staircase
  · intro i; simp [matrix]
  · intro j i hi
    rw [he,he]
    rcases hs j with ⟨_,h⟩|h
    · rw [if_neg (fun hh => (not_le_of_gt hi) (h i hh)),
        if_neg (fun hh => (not_le_of_gt (Fin.succ_pos j)) (h 0 hh))]
    · simp [h,hi.ne,Ne.symm j.succ_ne_zero]
  intro j
  rw [he,he]
  rcases hs j with ⟨hj,h⟩|h
  · rw [if_pos hj,if_neg (fun he => (not_le_of_gt (Fin.succ_pos j)) (h 0 he))]
    norm_num
  · simp [h,Ne.symm j.succ_ne_zero]

theorem regular_sum (hk : 0 < k) (S : Columns k) (hs : regular S) (z : ℤ) :
    |∑ π : Order k, ε π * ((connectingCount (wire S π):ℤ) - z)| = k.factorial := by
  unfold wire
  rw [centered hk (design_core S).toPorts z, index_det (design_core S).toRows,abs_mul,
    regular_det S hs,abs_mul,abs_pow]
  simp

def Admissible (k r : ℕ) (d : ℕ → ℕ) :=
  r ≤ k ∧ ∀ j < r, 2 ≤ d j ∧ j+d j ≤ k+1

def pattern {r : ℕ} {d : ℕ → ℕ} (h : Admissible k r d) : Columns k :=
  fun j => if hj : j.val < r then
    Finset.Icc j.succ (⟨j.val+d j.val-1,by have := h.2 j hj;omega⟩ : Labels k)
    else univ.erase j.succ

lemma pattern_regular {r : ℕ} {d : ℕ → ℕ} (h : Admissible k r d) :
    regular (pattern h) := by
  intro j
  unfold pattern
  split
  next hj =>
    have hv := h.2 j hj
    left
    exact ⟨Finset.mem_Icc.mpr ⟨le_rfl,by simp only [Fin.le_def,Fin.val_succ];omega⟩,
      fun _ he => (Finset.mem_Icc.mp he).1⟩
  next => exact Or.inr rfl

lemma pattern_size {r : ℕ} {d : ℕ → ℕ} (h : Admissible k r d) (j : Fin k) :
    (pattern h j).card+1 = if j.val < r then d j.val else k+1 := by
  unfold pattern
  split
  next hj =>
    rw [Fin.card_Icc]
    have hv := h.2 j hj
    simp only [Fin.val_succ];omega
  next hj => simp [Labels]

#print axioms regular_sum
#print axioms pattern_regular
#print axioms pattern_size
end OMA.S_half_connected_spanning_subgraphs.Matching
