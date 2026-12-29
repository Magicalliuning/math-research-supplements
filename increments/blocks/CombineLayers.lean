import Scan
import OddCore

/-!
A conditional proof of the c ≤ n branch of Denewade 2.27 via a
prescribed-sums theorem for a set, with the premise made explicit.
Liuning Peng with OpenAI Codex. See Layers for the original sources.
-/
open Finset
namespace PositiveBlocks

theorem rows_append (S T : List ℕ) : rows (S++T) = rows S + rows T := by
  induction S with
  | nil => simp [rows]
  | cons l S ih => simp [rows,ih,add_assoc]

theorem rows_copies (l j : ℕ) : rows (List.replicate j l) = j • row l := by
  induction j with
  | zero => simp [rows]
  | succ j ih => rw [List.replicate_succ,rows,ih,succ_nsmul,add_comm]

lemma next_band (k : ℕ) (y : ℕ → ℕ) (hy : Down (k+1) y) :
    band (k+1) y = band k (fun v => y v - y (k+1)) + y (k+1) • row (k+1) := by
  have dist (a b : ℕ) : a • (∑ i ∈ range b, ({i+1} : Bag)) =
      ∑ i ∈ range b, a • ({i+1} : Bag) := by
    induction b with
    | zero => simp
    | succ b ih => rw [sum_range_succ,sum_range_succ (fun i => a • ({i+1} : Bag)),nsmul_add,ih]
  unfold band row
  rw [sum_range_succ,sum_range_succ (fun i => ({i+1} : Bag)),nsmul_add,dist,
    ← add_assoc,Multiset.nsmul_singleton]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have le := hy (i+1) (k+1) (by omega) (by have := mem_range.mp hi; omega) le_rfl
  rw [Multiset.nsmul_singleton,← Multiset.replicate_add,Nat.sub_add_cancel le]

theorem layers (k : ℕ) (y : ℕ → ℕ) (hy : Down k y) :
    ∃ ls : List ℕ, rows ls = band k y ∧ ls.Pairwise (· ≤ ·) ∧
      ∀ j ∈ ls, 1 ≤ j ∧ j ≤ k := by
  induction k generalizing y with
  | zero => exact ⟨[],by simp [band,rows],by simp,by simp⟩
  | succ k ih =>
    have down : Down k (fun v => y v - y (k+1)) :=
      fun i j pi ij jk => Nat.sub_le_sub_right (hy i j pi ij (by omega)) _
    obtain ⟨ls,e,ord,h⟩ := ih _ down
    let tail := List.replicate (y (k+1)) (k+1)
    have top (v) (hv : v ∈ tail) : v = k+1 := (List.mem_replicate.mp hv).2
    refine ⟨ls++tail,?_,?_,?_⟩
    · rw [rows_append,e,rows_copies,next_band k y hy]
    · rw [List.pairwise_append]
      refine ⟨ord,?_,?_⟩
      · have rep (a : ℕ) : (List.replicate a (k+1)).Pairwise (· ≤ ·) := by
          induction a with
          | zero => simp
          | succ a ih =>
            rw [List.replicate_succ,List.pairwise_cons]
            exact ⟨fun i hi => by have := (List.mem_replicate.mp hi).2; omega,ih⟩
        exact rep _
      · intro i hi j hj
        rw [top j hj]; exact le_trans (h i hi).2 (by omega)
    · intro i hi
      rcases List.mem_append.mp hi with hi|hi
      · exact ⟨(h i hi).1,(h i hi).2.trans (by omega)⟩
      · rw [top i hi]; omega

theorem odd_layers (h : OneLayer) (d : ℕ) : Core (2*d+1) := by
  intro k hk y hy dv
  obtain ⟨ls,e,sort,le⟩ := layers k y hy
  rw [← e] at dv ⊢
  have b : ∀ j ∈ ls, 1 ≤ j ∧ 2*j < 2*d+1 := by
    intro j hj
    have := le j hj
    omega
  have s := scan h (by omega : 0 < 2*d+1) ls 0 0 0 0 sort b
    (.inl ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩) (Front.one _ _) (by simpa using dv)
  simpa using s

theorem long_rows_of_one_layer (h : OneLayer) : LongRows :=
  long_iff_odd.mpr (odd_layers h)

end PositiveBlocks
