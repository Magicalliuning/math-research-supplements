import SandwichDual

/-! Complementarity for one common lifted pair and one separable
intermediate operator. The conclusion is a matrix identity. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius
namespace Qutrit.Joint
open Wick

theorem positive_trace {A B : Op} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ tr (A*B) ∧ (tr (A*B) = 0 → A*B = 0) := by
  obtain ⟨C,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  obtain ⟨D,hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  rw [star_eq_conjTranspose] at hc hd
  have he : tr (A*B) = ‖C*Dᴴ‖^2 := by
    change (A*B).trace.re = _
    rw [hc,hd,Matrix.mul_assoc,trace_mul_comm Cᴴ]
    have h : C*(Dᴴ*D)*Cᴴ = (C*Dᴴ)*(C*Dᴴ)ᴴ := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [h,U117.gram_trace,Complex.ofReal_re]
  rw [he]
  refine ⟨sq_nonneg _,fun hz => ?_⟩
  have hm := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  rw [hc,hd,Matrix.mul_assoc,← Matrix.mul_assoc C Dᴴ,hm,Matrix.zero_mul,Matrix.mul_zero]

theorem sep_positive {W A : Op} (hw : BlockPositive W) (ha : Sep A) :
    0 ≤ tr (W*A) := by
  apply Sep.evaluate (F:=pairing W) _ ha
  intro a b
  change 0 ≤ (W*outer (productVec a b)).trace.re
  rw [outer,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact hw.2 a b

theorem complement_identity (s : ℝ) (W Y R A : Op) :
    (Y-(1-s) • W)*(R-A) + (Y-W)*(A-(1-s) • R) = s • (Y*R-W*A) := by
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem complement_bounds {s : ℝ} {W Y R A : Op} (h : Lift s W Y) (ha : Sep A)
    (h1 : (R-A).PosSemidef) (h2 : (A-(1-s) • R).PosSemidef) (hs : 0 < s) :
    0 ≤ tr (W*A) ∧ tr (W*A) ≤ tr (Y*R) ∧
      (tr (Y*R) = 0 → Y*R = W*A ∧ tr (W*A) = 0) := by
  obtain ⟨hp,hp0⟩ := positive_trace h.2.2.2 h1
  obtain ⟨hn,hn0⟩ := positive_trace h.2.2.1 h2
  have he := congrArg tr (complement_identity s W Y R A)
  rw [map_add,map_smul,map_sub,smul_eq_mul] at he
  have hl := sep_positive h.1 ha
  have hle : tr (W*A) ≤ tr (Y*R) := sub_nonneg.mp
    (nonneg_of_mul_nonneg_right (he ▸ add_nonneg hp hn) hs)
  refine ⟨hl,hle,fun hz => ?_⟩
  have hw : tr (W*A) = 0 := le_antisymm (hle.trans_eq hz) hl
  rw [hz,hw,sub_self,mul_zero] at he
  have he' := complement_identity s W Y R A
  rw [hp0 (by linarith),hn0 (by linarith),add_zero] at he'
  exact ⟨sub_eq_zero.mp ((smul_eq_zero.mp he'.symm).resolve_left hs.ne'),hw⟩

theorem between_iff {s : ℝ} (hs : 0 < s) {R : Op} (hr : R.IsHermitian) :
    Between R s ↔ ∀ W Y, Lift s W Y → 0 ≤ pairing Y R := by
  refine ⟨?_,between_of_lift hr hs.le⟩
  rintro ⟨A,ha,h1,h2⟩ W Y hl
  have he := complement_bounds hl ha h1 h2 hs
  exact he.1.trans he.2.1

theorem sandwich_iff {s : ℝ} (hs : 0 < s) (ht : s ≤ 1) :
    Universal s ↔ ∀ x : Spec, Feasible x → ∀ V : Frame, Unitary V → Between (orbit V x) s := by
  refine ⟨fun h _ hx _ hv => h.between hs.le ht hx hv,fun h => (lift_iff ht).mpr ?_⟩
  intro W Y hl x hx V hv
  exact (between_iff hs (orbit_herm ..)).mp (h _ hx _ hv) W Y hl

#print axioms complement_bounds
#print axioms sandwich_iff
end Qutrit.Joint
