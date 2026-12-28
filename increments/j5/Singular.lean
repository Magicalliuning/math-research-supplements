import Eight
import Design

/-! A finite decomposition for the whole capped simplex 8 max x ≤ ∑ x,
including the singular two-qutrit Hildebrand boundary. The spectrum can have
arbitrarily many distinct levels up to nine. -/
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace Qutrit

theorem column_mass {U : Frame} (hu : Unitary U) (k : Fin 9) :
    mass (U.col k) = 1 := by
  have he := congrArg (fun A : Matrix (Fin 9) (Fin 9) ℂ => A k k) hu.1
  simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq,
    Fintype.sum_prod_type_right, Complex.star_def] at he
  simpa [mass, col_apply, mul_comm] using he

theorem column_complement {U : Frame} (hu : Unitary U) (k : Fin 9) :
    Sep (1 - outer (U.col k)) := by
  simpa only [column_mass hu, one_smul] using pure_complement (U.col k)

theorem full_frame {U : Frame} (hu : Unitary U) :
    (∑ k, outer (U.col k)) = (1 : Op) := by
  apply Eq.trans _ hu.2
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, outer, vecMulVec_apply, col_apply]

theorem expansion (U : Frame) (x : Spec) :
    orbit U x = ∑ k, x k • outer (U.col k) := by
  ext i j
  unfold orbit
  rw [Matrix.mul_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal]
  simp [outer, Matrix.vecMulVec_apply, col_apply, Complex.real_smul]
  ring

theorem capped {x : Spec} (ho : Antitone x) (hb : 8 * x 0 ≤ ∑ k, x k) : ASep x := by
  let r := (∑ k, x k) / 8
  have hsum : (∑ k, (r - x k)) = r := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    unfold r
    ring
  have hn (k : Fin 9) : 0 ≤ r - x k := by
    have hk := ho (Fin.zero_le k)
    unfold r
    linarith
  intro U hu
  have h : Sep (∑ k, (r - x k) • (1 - outer (U.col k))) :=
    Sep.sum _ fun k => Sep.scale (hn k) (column_complement hu k)
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum] at h
  simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, full_frame hu, sub_sub_cancel] at h
  rwa [expansion]

theorem flat_cap {x : Spec} (hx : Feasible x) (he : x 0 = x 7) :
    8 * x 0 ≤ ∑ k, x k := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change 8 * x 0 ≤ x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + (x 7 + x 8)))))))
  linarith [hx.2.1 8, hx.1 (show (1 : Fin 9) ≤ 7 by decide),
    hx.1 (show (2 : Fin 9) ≤ 7 by decide), hx.1 (show (3 : Fin 9) ≤ 7 by decide),
    hx.1 (show (4 : Fin 9) ≤ 7 by decide), hx.1 (show (5 : Fin 9) ≤ 7 by decide),
    hx.1 (show (6 : Fin 9) ≤ 7 by decide)]

theorem singular {x : Spec} (hx : Feasible x) (hz : x 8 = 0) : ASep x :=
  capped hx.1 (flat_cap hx (flat_of_zero hx hz))

def Residual (x : Spec) : Prop :=
  Eight x ∧ Corner x ∧ Rigid x ∧ 0 < x 8 ∧ x 7 < x 0 ∧
    (∑ k, x k) < 8 * x 0 ∧
    (5 ≤ ties x ∨ (3 ≤ ties x ∧ x 5 ≠ x 6 ∧ Active (H x 5 6) ∧ Active (H x 6 5)))

theorem residual_iff : Problem ↔ OnFace Residual := by
  refine ⟨fun h x hx _ => homogeneous.mp h x hx, fun h => eight_exact.mpr ?_⟩
  rintro x hx ⟨he,hc,hr⟩
  rcases le_or_gt (8 * x 0) (∑ k, x k) with hcap|hcap
  · exact capped hx.1 hcap
  have hs : x 7 < x 0 :=
    (hx.1 (by decide : (0 : Fin 9) ≤ 7)).lt_of_ne fun e => hcap.not_ge (flat_cap hx e.symm)
  exact h x hx ⟨he,hc,hr,bottom_pos hx hs,hs,hcap,rank_budget hx hs hr⟩

#print axioms capped
#print axioms singular
#print axioms residual_iff
end Qutrit
