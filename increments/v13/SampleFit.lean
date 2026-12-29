import Actual
import Window
open Set
noncomputable section
namespace V13.Tube.Actual
open V13.Tet V13.Gram V13.Orbit
set_option maxHeartbeats 900000

def correction : ℝ := 343973744692078 / 13053969672161688

theorem center : centroid (hull pts) = (-(100000:ℝ)-correction) • axis 0 := by
  have h := centroidEq
  have pos : (D:ℝ) ≠ 0 := by norm_num [D]
  have e : M.vec = (D:ℝ) • ((-(100000:ℝ)-correction) • axis 0) := by
    ext i;fin_cases i <;> norm_num [P.vec,M,D,pt,axis,correction,Pi.single_apply]
  exact smul_right_injective _ pos (h.symm.trans e)

theorem rows (i : Labels) : pts i = Gram.lin axis (sample i) - (100000:ℝ) • axis 0 := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [pts,labels,vertices,P.vec,pt,Gram.lin,axis,sample,Fin.sum_univ_succ,Pi.single_apply,Fin.ext_iff]

theorem close (L : E ≃ₗ[ℝ] E) : fits (L ∘ pts) sample (L ∘ axis) 1 := by
  intro i
  have eq : Orbit.spoke (L ∘ pts) i - Gram.lin (L ∘ axis) (sample i) =
      correction • L (axis 0) := by
    rw [mapSpoke shape,spoke,center,rows]
    simp only [Gram.lin,map_sub,map_smul,map_sum,Function.comp_apply]
    module
  rw [eq,norm_smul,Real.norm_eq_abs,Nat.cast_one,one_mul]
  have h : |correction| ≤ 1 := by norm_num [correction]
  apply (mul_le_of_le_one_left (norm_nonneg _) h).trans
  apply le_of_sq_le_sq _ (sizeNN _)
  rw [sizeSq]
  exact Finset.single_le_sum (f:=fun i => ‖(L ∘ axis) i‖^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ 0)

theorem orbit (L : E ≃ₗ[ℝ] E) (k : Labels) : ¬works (L ∘ pts) 0 (parent k) := by
  have nz : ∃ i, (L ∘ axis) i ≠ 0 := by
    refine ⟨0,fun e => ?_⟩
    have q : axis 0 = 0 := L.injective (e.trans (map_zero L).symm)
    have no := congrArg (fun x : E => x 0) q
    norm_num [axis,Pi.single_apply] at no
  apply allCuts (linearShape shape L) nz
  intro i
  exact (close L i).trans (mul_le_mul_of_nonneg_right (by unfold radius;split <;> norm_num) (sizeNN _))

theorem certificates (k : Labels) : Orbit.excludes pts 0 (parent k) := by
  have d : ∀ k i, i ≠ (0:Labels) → parent k i ≠ i := by decide +kernel
  exact (six_iff shape (d k)).mp (fun L => orbit L k)

end V13.Tube.Actual
#check V13.Tube.Actual.orbit
#check V13.Tube.Actual.certificates
#print axioms V13.Tube.Actual.shape
#print axioms V13.Tube.Actual.center
#print axioms V13.Tube.Actual.close
#print axioms V13.Tube.Actual.orbit
#print axioms V13.Tube.Actual.certificates
