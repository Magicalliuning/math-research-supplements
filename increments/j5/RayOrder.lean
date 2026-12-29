import Mixture
/-! Eigenvalue monotonicity via one vector annihilating eight undesired
components. No differentiability of the matrix absolute value is used. -/
noncomputable section
open Matrix Module
open scoped MatrixOrder ComplexOrder
namespace Qutrit.Joint
open U117

def reject (V U : Frame) (k : Fin 9) :
    Ket →ₗ[ℂ] ({i : Fin 9 // i ≠ k} → ℂ) where
  toFun z i := if i.val < k then overlap (V.col i.val) z else overlap (U.col i.val) z
  map_add' x y := by
    funext i; simp [overlap,dotProduct_add]; split <;> rfl
  map_smul' r x := by
    funext i; simp [overlap,dotProduct_smul]

theorem middle_vector (V U : Frame) (k : Fin 9) :
    ∃ z : Ket, z ≠ 0 ∧ (∀ i < k, overlap (V.col i) z = 0) ∧
      (∀ i, k < i → overlap (U.col i) z = 0) := by
  have hd : finrank ℂ ({i : Fin 9 // i ≠ k} → ℂ) < finrank ℂ Ket := by
    rw [finrank_pi,finrank_pi]
    have h : Fintype.card {i : Fin 9 // i ≠ k} = 8 := by
      rw [Fintype.card_subtype_compl (fun i => i = k)]
      simp
    rw [h]
    norm_num [Ix]
  obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=reject V U k) hd)
  change reject V U k z = 0 at hz
  refine ⟨z,hne,fun i hi => ?_,fun i hi => ?_⟩
  · have h := congrFun hz ⟨i,hi.ne⟩
    simpa [reject,hi] using h
  · have h := congrFun hz ⟨i,hi.ne'⟩
    simpa [reject,not_lt.mpr hi.le] using h

theorem orbit_energy (V : Frame) (w : Spec) (z : Ket) :
    energy (orbit V w) z = ∑ i, w i * Complex.normSq (overlap (V.col i) z) := by
  rw [← spectral_price]
  change _ = (orbit V w * outer z).trace.re
  rw [outer,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  rfl

theorem overlap_sum {V : Frame} (hv : Unitary V) (z : Ket) :
    (∑ i, Complex.normSq (overlap (V.col i) z)) = sqLen z := by
  have he : orbit V 1 = 1 := by simp [expansion,full_frame hv]
  have hh := orbit_energy V 1 z
  rw [he,energy,one_mulVec,sqLen_dot,Complex.ofReal_re] at hh
  simpa using hh.symm

theorem lower_energy {V : Frame} (hv : Unitary V) {w : Spec} (ho : Monotone w)
    {z : Ket} {k : Fin 9} (h : ∀ i < k, overlap (V.col i) z = 0) :
    w k * sqLen z ≤ energy (orbit V w) z := by
  rw [← overlap_sum hv,Finset.mul_sum,orbit_energy]
  apply Finset.sum_le_sum
  intro i _
  rcases lt_or_ge i k with hi|hi
  · simp [h i hi]
  exact mul_le_mul_of_nonneg_right (ho hi) (Complex.normSq_nonneg _)

theorem upper_energy {U : Frame} (hu : Unitary U) {u : Spec} (ho : Monotone u)
    {z : Ket} {k : Fin 9} (h : ∀ i, k < i → overlap (U.col i) z = 0) :
    energy (orbit U u) z ≤ u k * sqLen z := by
  rw [← overlap_sum hu,Finset.mul_sum,orbit_energy]
  apply Finset.sum_le_sum
  intro i _
  rcases le_or_gt i k with hi|hi
  · exact mul_le_mul_of_nonneg_right (ho hi) (Complex.normSq_nonneg _)
  simp [h i hi]

theorem order_roots {V U : Frame} {w u : Spec} (hv : Unitary V) (hw : Monotone w)
    (hu : Unitary U) (ho : Monotone u)
    (hp : (orbit U u - orbit V w).PosSemidef) (k : Fin 9) : w k ≤ u k := by
  obtain ⟨z,hz,h1,h2⟩ := middle_vector V U k
  have he := energy_nonneg hp z
  rw [energy_sub] at he
  have hl : 0 < sqLen z := pow_pos (norm_pos_iff.mpr (fun e => hz (congrArg
    (fun t : EuclideanSpace ℂ Ix => t.ofLp) e))) _
  exact le_of_mul_le_mul_right
    ((lower_energy hv hw h1).trans ((sub_nonneg.mp he).trans (upper_energy hu ho h2))) hl

#print axioms middle_vector
#print axioms order_roots
end Qutrit.Joint
