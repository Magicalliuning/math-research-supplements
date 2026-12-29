import PositiveRise
open Set
noncomputable section
namespace V13.Orbit

variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}

omit [Fintype ι] in
theorem spread (b : box v r) {M : ℝ} {u : E}
    (low : ∀ i, -3*M ≤ inner ℝ u (spoke v i) ∧ inner ℝ u (spoke v i) ≤ M) :
    ‖u‖^2 ≤ 48*M^2 := by
  have bound (k) : ‖u k‖^2 ≤ (4*M)^2 := by
    obtain ⟨i,eq⟩ := b.2.1 k
    have sub : u k = inner ℝ u (spoke v i) - inner ℝ u (spoke v r) := by
      rw [← inner_sub_right,spoke,spoke,sub_sub_sub_cancel_right,b.1,sub_zero,eq]
      change _ = inner ℝ u (EuclideanSpace.single k 1)
      rw [EuclideanSpace.inner_single_right];simp
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [Real.norm_eq_abs,sub]
    exact abs_le.mpr ⟨by linarith only [(low i).1,(low r).2],
      by linarith only [(low i).2,(low r).1]⟩
  rw [EuclideanSpace.norm_sq_eq]
  refine le_trans (Finset.sum_le_sum (fun j _ => bound j)) ?_
  simp; linarith

theorem rankBound (b : box v r) (tree : rooted r p)
    (u : E) {ε : ℝ} (nn : 0 ≤ ε) (le : ∀ i, i ≠ r → loss v p u i ≤ ε) :
    ‖u‖^2 ≤ 96*((Fintype.card ι - 1 : ℕ):ℝ)*ε := by
  rcases le_total (inner ℝ u (spoke v r)) 0 with n|n
  · obtain ⟨_,_,q,all⟩ := projectedRange (fullBox b) tree n nn le
    linarith only [spread b all,q]
  have sign : inner ℝ (-u) (spoke v r) ≤ 0 := by rw [inner_neg_left];exact neg_nonpos.mpr n
  have rev (i) (ne : i ≠ r) : loss v p (-u) i ≤ ε := by
    simpa [loss,inner_neg_left] using le i ne
  obtain ⟨_,_,q,all⟩ := projectedRange (fullBox b) tree sign nn rev
  have aux := spread b all
  rw [norm_neg] at aux
  linarith only [aux,q]

theorem margin (b : box v r) (tree : rooted r p) {u : E} (nz : u ≠ 0) :
    ∃ i, i ≠ r ∧ ‖u‖^2 ≤ 96*((Fintype.card ι - 1 : ℕ):ℝ)*loss v p u i := by
  classical
  have some : ∃ i, i ≠ r ∧ 0 < loss v p u i := by
    by_contra! bad
    have h := rankBound b tree u le_rfl bad
    rw [mul_zero] at h
    exact (sq_pos_of_pos (norm_pos_iff.mpr nz)).not_ge h
  obtain ⟨j,n,pos⟩ := some
  obtain ⟨i,hi,up⟩ := Finset.exists_max_image (Finset.univ.erase r) (loss v p u)
    ⟨j,Finset.mem_erase.mpr ⟨n,Finset.mem_univ _⟩⟩
  have all (k) (ne : k ≠ r) := up k (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
  exact ⟨i,(Finset.mem_erase.mp hi).1,rankBound b tree u (pos.le.trans (all j n)) all⟩

theorem margin13 {v : Fin 13 → E} {r : Fin 13} {p : Fin 13 → Fin 13}
    (b : box v r) (tree : rooted r p) {u : E} (unit : ‖u‖=1) :
    ∃ i, i ≠ r ∧ 1/1152 ≤ loss v p u i := by
  obtain ⟨i,n,hi⟩ := margin b tree (u:=u) (norm_ne_zero_iff.mp (by rw [unit];norm_num))
  rw [unit,Fintype.card_fin] at hi
  norm_num at hi
  exact ⟨i,n,by linarith⟩

end V13.Orbit
