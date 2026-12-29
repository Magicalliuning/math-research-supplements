import ThreeRows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! All within-row edges are invisible to the signed sum. -/
namespace OMA.S_half_connected_spanning_subgraphs.Matching
open SimpleGraph Join Bundle Equiv Equiv.Perm Finset
open scoped Classical
variable {k n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A : Labels k → Fin n} {B I : Fin k → Fin n}

private lemma slot_label (h : Rows H A B I) (τ : Order k) :
    ∃ t : Fin n → Labels k, (∀ i, t (A i)=i) ∧
      (∀ j : Fin k, t (B j) = τ j.succ) ∧ (∀ j : Fin k, t (I j) = τ j.succ) := by
  have ex (v : Fin n) : ∃ w : Labels k, (∀ i, v=A i → w=i) ∧
      (∀ j : Fin k, v=B j → w=τ j.succ) ∧ (∀ j : Fin k, v=I j → w=τ j.succ) := by
    rcases h.cover v with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨i,fun _ e => h.injA e,fun _ e => (h.apart _ _ e).elim,
        fun _ e => (h.ai _ _ e).elim⟩
    · exact ⟨τ i.succ,fun _ e => (h.apart _ _ e.symm).elim,
        fun _ e => congrArg (fun j : Fin k => τ j.succ) (h.injB e),
        fun _ e => (h.bi _ _ e).elim⟩
    · exact ⟨τ i.succ,fun _ e => (h.ai _ _ e.symm).elim,
        fun _ e => (h.bi _ _ e.symm).elim,
        fun _ e => congrArg (fun j : Fin k => τ j.succ) (h.injI e)⟩
  choose t ht using ex
  exact ⟨t,fun i => (ht _).1 i rfl,fun j => (ht _).2.1 j rfl,fun j => (ht _).2.2 j rfl⟩

theorem paths_layout (h : Rows H A B I) (τ : Order k) :
    Layout (paths A B I τ) A B τ := by
  have hf := fits_paths h τ
  have tie (i : Fin k) : (paths A B I τ).Reachable (A (τ i.succ)) (B i) :=
    (hf i).1.reachable.trans (hf i).2.symm.reachable
  refine ⟨?_,?_,tie⟩
  · intro v
    rcases h.cover v with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨i,.refl _⟩
    · exact ⟨_,tie i⟩
    · exact ⟨_,(hf i).1.reachable⟩
  · obtain ⟨t,ta,tb,ti⟩ := slot_label h τ
    have step (v w) (e : (paths A B I τ).Adj v w) : t v = t w := by
      rcases e with e|e
      · obtain ⟨j,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := at_link e <;> simp [headRow,ta,ti]
      · obtain ⟨j,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := at_link e <;> simp [tb,ti]
    have pass {v w} (r : (paths A B I τ).Reachable v w) : t v = t w := by
      obtain ⟨p⟩ := r
      induction p with
      | nil => rfl
      | cons e _ ih => exact (step _ _ e).trans ih
    intro i j r
    simpa only [ta] using pass r

theorem weights (h : Rows H A B I) (τ : Order k) :
    weight H A B τ = if Fits H A B I τ then 1 else 0 := by
  unfold weight
  split
  next ht =>
    rw [Set.ncard_eq_one]
    refine ⟨paths A B I τ,?_⟩
    ext G
    constructor
    · exact fun hg => determined h hg.1 hg.2
    · rintro rfl
      exact ⟨paths_le ht,paths_layout h τ⟩
  next ht =>
    rw [Set.ncard_eq_zero (Set.toFinite _)]
    apply Set.eq_empty_of_forall_notMem
    rintro G ⟨hle,hg⟩
    exact ht (fun j => ⟨hle (forced_ai h hle hg j),hle (forced_bi h hle hg j)⟩)

/-- Column zero is one. Each remaining column requires the matching
edge to the short row as well as the indicated edge to the long row. -/
noncomputable def matrix (H : SimpleGraph (Fin n)) (A : Labels k → Fin n) (B I : Fin k → Fin n) :
    Matrix (Labels k) (Labels k) ℤ :=
  Matrix.of fun i => Fin.cases 1 (fun j => if H.Adj (A i) (I j) ∧ H.Adj (B j) (I j) then 1 else 0)

lemma term (H : SimpleGraph (Fin n)) (A : Labels k → Fin n) (B I : Fin k → Fin n) (τ : Order k) :
    ∏ i, matrix H A B I (τ i) i = if Fits H A B I τ then 1 else 0 := by
  rw [Fin.prod_univ_succ]
  simp only [matrix,Matrix.of_apply,Fin.cases_zero,Fin.cases_succ,one_mul]
  split
  next h => exact Finset.prod_eq_one (fun i _ => if_pos (h i))
  next h =>
    unfold Fits at h
    rw [not_forall] at h
    obtain ⟨i,hi⟩ := h
    exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)

theorem index_det (h : Rows H A B I) :
    index H A B = (matrix H A B I).det := by
  unfold index
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro τ _
  rw [term,weights h τ]
  unfold ε
  split <;> simp

theorem row_det (hk : 0 < k) (h : Rows H A B I) :
    alt H A B = (matrix H A B I).det * ((-1:ℤ)^k * k.factorial) := by
  rw [alternating_formula hk h.toPorts,index_det h]

#print axioms paths_layout
#print axioms weights
#print axioms row_det
end OMA.S_half_connected_spanning_subgraphs.Matching
