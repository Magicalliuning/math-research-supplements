import ZeroSum

/-! Trace inequality on every exposed separable face. The statement
applies to arbitrary finite sums of product projectors with nonnegative
weights, including zero weights. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder ComplexConjugate Kronecker
namespace Qutrit.ZeroTest
open U117
variable {I J : Type} [Fintype I] [Fintype J]

def mix {L : Type} [Fintype L] (p : L → ℝ) (a : L → I → ℂ) (b : L → J → ℂ) : Bi I J :=
  ∑ i, p i • mark (ket (a i) (b i))

theorem mix_eval {L : Type} [Fintype L] (W : Bi I J) (p : L → ℝ)
    (a : L → I → ℂ) (b : L → J → ℂ) :
    (W * mix p a b).trace.re = ∑ i, p i * energy W (ket (a i) (b i)) := by
  change dualEval W _ = _
  simp only [mix,map_sum,map_smul,smul_eq_mul,eval_mark]

theorem face_inequality {L : Type} [Fintype L] {W : Bi I J} (hw : BlockPositive W)
    {p : L → ℝ} {a : L → I → ℂ} {b : L → J → ℂ} (hp : ∀ i, 0 ≤ p i)
    (hz : (W * mix p a b).trace.re = 0) :
    0 ≤ (residue W * mix p a b).trace.re := by
  rw [mix_eval] at hz ⊢
  apply Finset.sum_nonneg
  intro i _
  rcases (hp i).eq_or_lt with he|he
  · rw [← he,zero_mul]
  have ht (j : L) : 0 ≤ p j * energy W (ket (a j) (b j)) :=
    mul_nonneg (hp j) (hw.2 _ _)
  have hl : p i * energy W (ket (a i) (b i)) ≤ 0 :=
    (Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)).trans_eq hz
  exact mul_nonneg he.le (zero_bound hw ((mul_eq_zero.mp (hl.antisymm (ht i))).resolve_left he.ne'))

#check face_inequality
#print axioms face_inequality
end Qutrit.ZeroTest

namespace Qutrit.Joint
open U117 Wick

theorem exposure_bound {V : Frame} {w x : Spec} {s : ℝ} {A : Op}
    (h : Exposure V w x s A) : 0 ≤ tr (ZeroTest.residue (orbit V w) * A) := by
  have hp := full_trace h.sep h.full
  obtain ⟨n,p,a,b,_,hn,_,he,_,_⟩ := h.products
  change (tr A)⁻¹ • A = ZeroTest.mix p a b at he
  have hh : ((orbit V w) * ZeroTest.mix p a b).trace.re = 0 := by
    change tr (_ * _) = _
    rw [← he,Matrix.mul_smul,map_smul,h.exposed,smul_zero]
  have hw : ZeroTest.BlockPositive (orbit V w) := orbit_positive h.witness.2.2.2
  have hz := ZeroTest.face_inequality hw (fun i => (hn i).1) hh
  change 0 ≤ tr (ZeroTest.residue (orbit V w) * ZeroTest.mix p a b) at hz
  rw [← he,Matrix.mul_smul,map_smul,smul_eq_mul] at hz
  exact nonneg_of_mul_nonneg_right hz (inv_pos.mpr hp)

theorem tr_spectral {V : Frame} {w x : Spec} {s : ℝ} {A : Op}
    (h : Exposure V w x s A) :
    tr (orbit V w * orbit V w * A) = ∑ i, x i * cut s w i * w i := by
  rw [Matrix.mul_assoc,h.fixed,orbit_prod h.witness.1,trace_orbit h.witness.1]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply]; ring

set_option maxHeartbeats 600000 in
theorem coupled {V : Frame} {w x : Spec} {s : ℝ} {A : Op} (h : Exposure V w x s A) :
    let W := orbit V w
    let S := revA W
    (∑ i, x i * cut s w i * w i) + tr ((S*S)*revA A) ≤
      tr ((marginalA W ⊗ₖ marginalB W)*A) := by
  let W := orbit V w
  have hr : ZeroTest.right W = marginalB W := by
    ext i j
    simp [ZeroTest.right,marginalB,Wick.sub,Matrix.sum_apply]
  have hl : ZeroTest.left W = marginalA W := rfl
  have he := exposure_bound h
  change 0 ≤ tr (ZeroTest.residue W * A) at he
  rw [ZeroTest.residue,hl,hr,Matrix.sub_mul,Matrix.sub_mul,map_sub,map_sub] at he
  have ht : tr (revA (revA W * revA W) * A) = tr ((revA W * revA W)*revA A) :=
    Schmidt.pt_adjoint _ _
  change _ + tr ((revA W * revA W)*revA A) ≤ tr ((marginalA W ⊗ₖ marginalB W)*A)
  rw [← ht,← tr_spectral h]
  change 0 ≤ tr ((marginalA W ⊗ₖ marginalB W)*A) - tr (W*W*A) -
    tr (revA (revA W * revA W) * A) at he
  change tr (W*W*A) + _ ≤ _
  linarith only [he]

#check coupled
#print axioms exposure_bound
#print axioms coupled
end Qutrit.Joint
