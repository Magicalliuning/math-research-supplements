import DetBound

open Matrix
noncomputable section
namespace V13.Orbit

variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}

def preserves (v : ι → E) (r : ι) (p : ι → ι) (L : End3) :=
  ∀ i, i ≠ r → 0 ≤ score v p L i

omit [Fintype ι] in
theorem traceBound (g : stress v r p) (A : Sq) (ok : preserves v r p (action A)) :
    (∑ j, ‖rowVec A j‖^2)*‖spoke v r‖^2 ≤ 3*‖action A (spoke v r)‖^2 := by
  obtain ⟨s,q,_,mem,eq⟩ := g
  have sum : ∑ j, contrast (spoke v r) (rowVec A j) ≤ 0 := by
    simp only [eq]
    rw [Finset.sum_comm]
    apply Finset.sum_nonpos
    intro i hi
    rw [← Finset.mul_sum]
    apply mul_nonpos_of_nonneg_of_nonpos (mem i hi).2
    unfold loss
    rw [rowExpansion,show v i-v (p i) = -(v (p i)-v i) by abel,map_neg,inner_neg_right]
    exact neg_nonpos.mpr (ok i (mem i hi).1.1)
  have energy : (∑ j, (inner ℝ (rowVec A j) (spoke v r))^2) =
      ‖action A (spoke v r)‖^2 := by
    simp only [sq]
    simpa only [real_inner_self_eq_norm_sq,← sq] using rowExpansion A (spoke v r) (spoke v r)
  unfold contrast at sum
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,energy] at sum
  exact sub_nonpos.mp sum

theorem certifies (h : Shape v) (w : works v r p) (g : stress v r p) :
    maximal v r p := by
  intro L ok
  let A : Sq := Matrix.toEuclideanLin.symm L.toLinearMap
  have same : action A = L := by
    unfold action A
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have comp : preserves v r p (action A) := by rw [same];exact ok.2
  have b := traceBound g A comp
  have nz : 0 < ‖spoke v r‖^2 :=
    sq_pos_of_pos (norm_sub_pos_iff.mpr (rootNe h.body (mono_of_works h w)))
  rw [same] at b
  have bound : ∑ j, ‖rowVec A j‖^2 ≤ 3 := by
    apply (mul_le_mul_iff_left₀ nz).mp
    exact b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ok.1 r) 2)
      (by norm_num))
  rw [← same,action,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLpLin]
  exact determinantBound A bound

theorem maximal_iff (h : Shape v) (w : works v r p) :
    maximal v r p ↔ stress v r p := ⟨five h w,certifies h w⟩

end V13.Orbit
#check V13.Orbit.traceBound
#check V13.Orbit.maximal_iff
#print axioms V13.Orbit.traceBound
#print axioms V13.Orbit.determinantBound
#print axioms V13.Orbit.certifies
#print axioms V13.Orbit.maximal_iff
