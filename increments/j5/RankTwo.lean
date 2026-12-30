import Examples
import BaseZ2

/-! This module reuses the earlier BaseZ2 proof of the sharp rank-two
endpoint. Earlier endpoint work includes Kuprel and Romain Kocupyr.
All other two-level modules are independent of this import. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Real
namespace Qutrit

theorem kron_sep {A B : LocalOp} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    Sep (A ⊗ₖ B) := by
  obtain ⟨C,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  have he : A ⊗ₖ B = ∑ i, place (Cᴴ.col i) B := by
    rw [hc,star_eq_conjTranspose]
    ext i j
    simp [kroneckerMap_apply, Matrix.sum_apply,place, Matrix.mul_apply,
      col_apply,Finset.sum_mul]
  rw [he]
  exact Sep.sum _ fun i => sep_place _ hb

theorem sep_of_old {M : Op} (hs : Zeta2.Sep M) : Sep M := by
  induction hs with
  | product ha hb => exact kron_sep ha hb
  | add _ _ ha hb => exact Sep.add ha hb
  | scale hr _ ha => exact Sep.scale hr ha

theorem rank_two_frame {V : Frame} (hv : Unitary V) (i j : Fin 9) (h : i ≠ j) :
    Sep (1 + √2 • (outer (V.col i) + outer (V.col j))) := by
  apply sep_of_old
  apply Zeta2.unpack_sep Zeta2.ppt_of_two_three
  change Zeta2.RowCertificate (Zeta2.rayOp (V.col i) (V.col j))
  apply Zeta2.construct_two
  · change overlap (V.col i) (V.col i) = 1
    rw [overlap_matrix,hv.1,one_apply_eq]
  · change overlap (V.col j) (V.col j) = 1
    rw [overlap_matrix,hv.1,one_apply_eq]
  · change overlap (V.col i) (V.col j) = 0
    rw [overlap_matrix,hv.1,one_apply_ne h]

theorem pair_floor {V : Frame} (hv : Unitary V) {w : Spec} (hb : Block V w)
    (i j : Fin 9) (h : i ≠ j) :
    0 ≤ total w + √2 * (w i + w j) := by
  have hh := (rank_two_frame hv i j h).evaluate ((block_iff V w).mp hb)
  have hp (k : Fin 9) : pairing (orbit V w) (outer (V.col k)) = w k :=
    congrFun (exact_prices hv w) k
  have ht : pairing (orbit V w) 1 = total w := by
    change tr (orbit V w * 1) = _
    rw [Matrix.mul_one,trace_orbit hv]; rfl
  rwa [map_add,map_smul,map_add,hp,hp,ht,smul_eq_mul] at hh

theorem two_sep : ASep twoLevel := by
  apply (spectral_iff two_feasible).mpr
  intro V w hv _ hw hb
  have hf := pair_floor hv hb 0 1 (by decide)
  change total w = 1 at hw
  rw [hw] at hf
  have he : price twoLevel w = 3*total w + 4*(w 0 + w 1) := by
    norm_num [price,total,twoLevel,Fin.sum_univ_succ]
    ring!
  change 0 ≤ price twoLevel w
  rw [he,hw]
  have hr : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hl : √2 * 2 ≤ 3 := by nlinarith
  have hk := mul_nonneg (Real.sqrt_nonneg 2) hf
  rw [mul_add,← mul_assoc,hr] at hk
  linarith

theorem actual_vs_relaxed : Feasible twoLevel ∧ ASep twoLevel ∧ ¬ WeakPass twoLevel :=
  ⟨two_feasible,two_sep,two_limit.2.2.2.2⟩

#print axioms rank_two_frame
#print axioms pair_floor
#print axioms actual_vs_relaxed
end Qutrit

namespace Qutrit
open scoped Real

def doubleClip (x : Spec) (s t : ℝ) : Spec :=
  fun i => clipped x s i - t * (1 + √2 * headVec 1 i)

theorem price_double (x w : Spec) (s t : ℝ) :
    price (doubleClip x s t) w = price x w - s * (total w + 2 * w 0) -
      t * (total w + √2 * (w 0 + w 1)) := by
  rw [← price_clipped]
  norm_num [price,total,doubleClip,headVec,Fin.sum_univ_succ]
  ring!

theorem double_sep {x : Spec} (hx : Feasible x) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hS : 0 < total (doubleClip x s t)) (hE : excess (doubleClip x s t) ≤ 0) : ASep x := by
  apply (spectral_iff hx).mpr
  intro V w hv _ hw hb
  have h := ball_price hS (sub_nonpos.mp hE) hw (unit_purity hv hw hb)
  rw [price_double] at h
  change 0 ≤ price x w
  linarith [mul_nonneg hs (price_lower hv hb 0),
    mul_nonneg ht (pair_floor hv hb 0 1 (by decide))]

#print axioms double_sep
end Qutrit
