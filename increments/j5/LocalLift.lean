import MatrixCut
/-! Lifted inequalities survive arbitrary local filters. A contact
therefore minimizes each full real quadratic obtained from such filters. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace Qutrit.Joint
open Wick

def Preserves (A : Op) : Prop :=
  ∀ a b : C, ∃ c d : C, A *ᵥ ket a b = ket c d

theorem congr_herm {W : Op} (h : W.IsHermitian) (A : Op) :
    (Aᴴ * W * A).IsHermitian := by
  rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    h.eq,Matrix.mul_assoc]

theorem congr_block {W A : Op} (hw : BlockPositive W) (ha : Preserves A) :
    BlockPositive (Aᴴ * W * A) := by
  refine ⟨congr_herm hw.1 A,fun a b => ?_⟩
  obtain ⟨c,d,he⟩ := ha a b
  have h : star (ket a b) ⬝ᵥ ((Aᴴ * W * A) *ᵥ ket a b) =
      star (A *ᵥ ket a b) ⬝ᵥ (W *ᵥ (A *ᵥ ket a b)) := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,star_mulVec]
  rw [h,he]
  exact hw.2 c d

theorem Lift.congr {s : ℝ} {W Y A : Op} (h : Lift s W Y) (ha : Preserves A) :
    Lift s (Aᴴ * W * A) (Aᴴ * Y * A) := by
  refine ⟨congr_block h.1 ha,congr_herm h.2.1 _,?_,?_⟩
  · simpa only [Matrix.mul_sub,Matrix.sub_mul] using h.2.2.1.conjTranspose_mul_mul_same A
  · simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] using
      h.2.2.2.conjTranspose_mul_mul_same A

theorem first_coeff {Y R : Op} (hy : Y.IsHermitian) (hr : R.IsHermitian) (K : Op) :
    tr (Kᴴ * Y * R) = tr (K * (R*Y)) ∧ tr (Y * K * R) = tr (K * (R*Y)) := by
  change (Kᴴ * Y * R).trace.re = (K * (R*Y)).trace.re ∧
    (Y*K*R).trace.re = (K * (R*Y)).trace.re
  constructor
  · have he : (Kᴴ*Y*R)ᴴ = R*Y*K := by
      rw [conjTranspose_mul,conjTranspose_mul,hy.eq,hr.eq,conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [trace_mul_comm K,← he,trace_conjTranspose]; rfl
  · rw [Matrix.mul_assoc Y,trace_mul_comm Y,Matrix.mul_assoc]

theorem expand_filter {Y R : Op} (hy : Y.IsHermitian) (hr : R.IsHermitian)
    (K : Op) (t : ℝ) :
    tr ((1 + t • K)ᴴ * Y * (1 + t • K) * R) =
      tr (Y*R) + 2*t*tr (K*(R*Y)) + t^2*tr (Kᴴ*Y*K*R) := by
  simp only [conjTranspose_add,conjTranspose_one,conjTranspose_smul,star_trivial,
    Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,map_add,map_smul,smul_eq_mul,(first_coeff hy hr K).1,
    (first_coeff hy hr K).2]
  ring

theorem minimum_zero {b c : ℝ} (h : ∀ t : ℝ, 0 ≤ 2*t*b + t^2*c) : b = 0 := by
  have hp : 0 < |c| + 1 := by positivity
  have he := h (-b/(|c|+1))
  field_simp at he
  by_contra hn
  have hpos : 0 < (2*(|c|+1)-c)*b^2 :=
    mul_pos (by linarith [le_abs_self c,abs_nonneg c]) (sq_pos_of_ne_zero hn)
  linarith

theorem variation {s : ℝ} (hs : Universal s) (ht : s ≤ 1)
    {W Y : Op} (h : Lift s W Y)
    {x : Spec} (hx : Feasible x) {V : Frame} (hv : Unitary V)
    (hz : pairing Y (orbit V x) = 0)
    (K : Op) (hk : ∀ t : ℝ, Preserves (1 + t • K)) :
    tr (K * (orbit V x * Y)) = 0 := by
  apply minimum_zero (c:=tr (Kᴴ*Y*K*orbit V x))
  intro t
  have he := hs.support_lift ht (h.congr (hk t)) _ hx V hv
  change 0 ≤ tr ((1 + t • K)ᴴ * Y * (1 + t • K) * orbit V x) at he
  change tr (Y * orbit V x) = 0 at hz
  rwa [expand_filter h.2.1 (orbit_herm ..),hz,zero_add] at he

#print axioms Lift.congr
#print axioms variation
end Qutrit.Joint
