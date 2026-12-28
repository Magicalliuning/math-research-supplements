import Public
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace Paired
open Module Finset Submodule
open scoped RealInnerProductSpace
variable {I : Type} [Fintype I]
variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem extract_coeff (X : I → V) (f : I → V →ₗ[ℝ] ℝ)
    (off : ∀ i j, i ≠ j → f i (X j) = 0) (b : I → ℝ) (i : I)
    (e : f i (∑ j, b j • X j) = 0) (d : f i (X i) ≠ 0) : b i = 0 := by
  rw [map_sum, sum_eq_single i] at e
  · rw [map_smul, smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_right d
  · intro j _ ji; rw [map_smul,off i j (Ne.symm ji),smul_zero]
  · simp

theorem lifted_bound [FiniteDimensional ℝ V] (X : I → V) (f : I → V →ₗ[ℝ] ℝ)
    (a : I → ℝ) (off : ∀ i j, i ≠ j → f i (X j) = a i + a j)
    (unique : ∀ i j, f i (X i) = 2*a i → f j (X j) = 2*a j → i = j) :
    Fintype.card I ≤ finrank ℝ V + 2 := by
  let Y : I → V × ℝ × ℝ := fun i => (X i,1,a i)
  let L (i : I) : V × ℝ × ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun w => f i w.1 - a i * w.2.1 - w.2.2
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring }
  have p (i j) (ij : i ≠ j) : L i (Y j) = 0 := by
    change f i (X j) - a i * 1 - a j = 0
    rw [off _ _ ij]; ring
  have li : LinearIndependent ℝ Y := by
    apply Fintype.linearIndependent_iff.mpr
    intro b eq i
    have h (j) (d : f j (X j) ≠ 2*a j) : b j = 0 :=
      extract_coeff Y L p b j (by rw [eq,map_zero]) (by
        change f j (X j) - a j * 1 - a j ≠ 0; exact fun e => d (by linarith))
    by_cases z : f i (X i) = 2*a i
    · have s := congrArg (fun w : V × ℝ × ℝ => w.2.1) eq
      simp only [Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,Y,smul_eq_mul,
        mul_one,Prod.snd_zero,Prod.fst_zero] at s
      rwa [sum_eq_single i (fun j _ ji => h j (fun u => ji (unique _ _ u z))) (by simp)] at s
    exact h i z
  simpa [finrank_prod,finrank_self] using li.fintype_card_le_finrank

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def dist2 (x : I → E) : Tab I := fun i j => ‖x i - x j‖ ^ 2
omit [Fintype I] [InnerProductSpace ℝ E] in
theorem distGood (x : I → E) : Good (dist2 x) := by
  constructor
  · intro i j; rw [dist2,dist2,norm_sub_rev]
  · simp [dist2]

omit [Fintype I] [InnerProductSpace ℝ E] in
theorem distPos {x : I → E} (inj : Function.Injective x) {i j : I} (ij : i ≠ j) :
    0 < dist2 x i j := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (inj.ne ij)))

variable [FiniteDimensional ℝ E]
/-- Distinct additive squared distances require dimension at least N-2,
including when one coefficient vanishes. -/
theorem nonadditive {x : I → E} (inj : Function.Injective x)
    (n : finrank ℝ E + 2 < Fintype.card I) : ¬ AddTable (dist2 x) := by
  rintro ⟨z,p⟩
  apply n.not_ge
  refine lifted_bound x (fun i => innerₗ E (x i)) (fun i => (‖x i‖^2 - z i)/2) ?_ ?_
  · intro i j ij
    have h := p i j ij
    rw [dist2,norm_sub_sq_real] at h
    change ⟪x i,x j⟫ = _
    linarith
  · intro i j q r
    change ⟪x i,x i⟫ = _ at q
    change ⟪x j,x j⟫ = _ at r
    rw [real_inner_self_eq_norm_sq] at q r
    by_contra ij
    linarith [p i j ij,distPos inj ij]

def pairTest (v : E × E) (t : ℝ) : E × E →ₗ[ℝ] ℝ :=
  { toFun := fun w => ⟪v.1,w.1⟫ + t * ⟪v.2,w.2⟫
    map_add' := by intros; simp [inner_add_right]; ring
    map_smul' := by intros; simp [inner_smul_right]; ring }

theorem pair_bound (x y : I → E) (t : ℝ) (z : I → ℝ)
    (p : ∀ i j, i ≠ j → dist2 x i j + t * dist2 y i j = z i + z j)
    (u : ∀ i j, z i = 0 → z j = 0 → i = j) :
    Fintype.card I ≤ 2 * finrank ℝ E + 2 := by
  rw [two_mul,← finrank_prod]
  refine lifted_bound (fun i => (x i,y i)) (fun i => pairTest (x i,y i) t)
    (fun i => (‖x i‖^2 + t*‖y i‖^2 - z i)/2) ?_ ?_
  · intro i j ij
    have h := p i j ij
    rw [dist2,dist2,norm_sub_sq_real,norm_sub_sq_real] at h
    change ⟪x i,x j⟫ + t * ⟪y i,y j⟫ = _
    linarith
  · intro i j q r
    change ⟪x i,x i⟫ + t * ⟪y i,y i⟫ = _ at q
    change ⟪x j,x j⟫ + t * ⟪y j,y j⟫ = _ at r
    simp only [real_inner_self_eq_norm_sq] at q r
    apply u <;> linarith
end Paired
