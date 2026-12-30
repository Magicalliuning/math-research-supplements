import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Detecting the sign of a symmetric form nonnegative on a coordinate hyperplane. -/
noncomputable section
namespace Clone2.Hankel
open Matrix Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem self_pos {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

/-- No symmetry is required here. -/
theorem accretive {A : Matrix ι ι ℝ} (ha : ∀ v, 0 ≤ v ⬝ᵥ (A *ᵥ v)) :
    0 ≤ A.det := by
  let B := fun t : ℝ => (1-t) • A + t • (1 : Matrix ι ι ℝ)
  have hB : Continuous B :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  by_contra! hn
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hB.matrix_det.continuousOn
    (show (0:ℝ) ∈ Icc (B 0).det (B 1).det by simpa [B] using hn.le)
  have hp : 0 < t := lt_of_le_of_ne ht.1 (by
    intro h; subst t; simp [B,hn.ne] at he)
  obtain ⟨v,hv,hz⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr he
  have h := congrArg (fun x => v ⬝ᵥ x) hz
  simp only [B,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul,dotProduct_zero] at h
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (ha v))
    (mul_pos hp (self_pos hv))).ne' h

theorem strict_accretive {A : Matrix ι ι ℝ} (ha : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v)) :
    0 < A.det := by
  have h := accretive (A:=A) (fun v => by
    by_cases h : v = 0
    · simp [h]
    · exact (ha v h).le)
  apply lt_of_le_of_ne h
  intro hz
  obtain ⟨v,hv,he⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hz.symm
  have hp := ha v hv
  simp [he] at hp

def flipAt (i : ι) (u : ι → ℝ) : Matrix ι ι ℝ :=
  1 + replicateCol Unit ((-2:ℝ) • u) * replicateRow Unit (Pi.single i (1:ℝ))

theorem flip_det {i : ι} {u : ι → ℝ} (hu : u i = 1) : (flipAt i u).det = -1 := by
  unfold flipAt
  rw [det_one_add_replicateCol_mul_replicateRow,single_dotProduct]
  norm_num [hu]

theorem flip_apply (i : ι) (u v : ι → ℝ) :
    flipAt i u *ᵥ v = v - (2*v i) • u := by
  rw [flipAt,add_mulVec,one_mulVec,←mulVec_mulVec]
  have h : replicateRow Unit (Pi.single i (1:ℝ)) *ᵥ v = fun _ => v i := by
    ext j
    change Pi.single i (1:ℝ) ⬝ᵥ v = v i
    rw [single_dotProduct,one_mul]
  rw [h]
  ext j
  simp [mulVec,dotProduct,replicateCol]
  ring

theorem flip_form {A : Matrix ι ι ℝ} (ha : ∀ u v, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u))
    (i : ι) (u v : ι → ℝ) :
    v ⬝ᵥ ((A * flipAt i u) *ᵥ v) =
      (v-v i • u) ⬝ᵥ (A *ᵥ (v-v i • u)) - (v i)^2 * (u ⬝ᵥ (A *ᵥ u)) := by
  rw [←mulVec_mulVec,flip_apply]
  simp only [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul]
  rw [ha u v]
  ring

theorem det_nonpos {A : Matrix ι ι ℝ} (ha : ∀ u v, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u))
    {i : ι} (h0 : ∀ v : ι → ℝ, v i = 0 → 0 ≤ v ⬝ᵥ (A *ᵥ v))
    {u : ι → ℝ} (hu : u i = 1) (hq : u ⬝ᵥ (A *ᵥ u) ≤ 0) : A.det ≤ 0 := by
  have h : 0 ≤ (A * flipAt i u).det := by
    apply accretive
    intro v
    rw [flip_form ha]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hq).trans
      (h0 _ (by simp [hu])))
  rw [det_mul,flip_det hu] at h
  linarith

theorem det_neg {A : Matrix ι ι ℝ} (ha : ∀ u v, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u))
    {i : ι} (h0 : ∀ v : ι → ℝ, v i = 0 → v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v))
    {u : ι → ℝ} (hu : u i = 1) (hq : u ⬝ᵥ (A *ᵥ u) < 0) : A.det < 0 := by
  have h : 0 < (A * flipAt i u).det := by
    apply strict_accretive
    intro v hv
    rw [flip_form ha]
    by_cases he : v i = 0
    · simpa [he] using h0 v he hv
    · have hp : 0 ≤ (v-v i • u) ⬝ᵥ (A *ᵥ (v-v i • u)) := by
        by_cases hz : v-v i • u = 0
        · simp [hz]
        exact (h0 _ (by simp [hu]) hz).le
      exact sub_pos.mpr ((mul_neg_of_pos_of_neg (sq_pos_of_ne_zero he) hq).trans_le hp)
  rw [det_mul,flip_det hu] at h
  linarith

end Clone2.Hankel
