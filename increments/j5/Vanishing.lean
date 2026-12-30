import LocalLift
/-! Vanishing on the two subsystem factors. The two products use one
state and one adjusted witness in one common frame. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
namespace Qutrit.Joint
open Wick

def actA (K : Small) : Op :=
  Matrix.of fun i j => if i.2 = j.2 then K i.1 j.1 else 0

def actB (K : Small) : Op :=
  Matrix.of fun i j => if i.1 = j.1 then K i.2 j.2 else 0

theorem on_first (K : Small) (a b : C) :
    actA K *ᵥ ket a b = ket (K *ᵥ a) b := by
  funext ⟨i,j⟩
  simp [actA,ket,mulVec,dotProduct,Fintype.sum_prod_type,ite_mul,
    Finset.sum_mul,mul_assoc]

theorem on_second (K : Small) (a b : C) :
    actB K *ᵥ ket a b = ket a (K *ᵥ b) := by
  funext ⟨i,j⟩
  simp [actB,ket,mulVec,dotProduct,Fintype.sum_prod_type_right,ite_mul,
    Finset.mul_sum,mul_left_comm]

theorem preserve_first (K : Small) (t : ℝ) : Preserves (1 + t • actA K) := by
  intro a b
  refine ⟨a + t • (K *ᵥ a),b,?_⟩
  rw [add_mulVec,one_mulVec,smul_mulVec,on_first]
  funext i
  simp [ket,Complex.real_smul,add_mul,mul_assoc]

theorem preserve_second (K : Small) (t : ℝ) : Preserves (1 + t • actB K) := by
  intro a b
  refine ⟨a,b + t • (K *ᵥ b),?_⟩
  rw [add_mulVec,one_mulVec,smul_mulVec,on_second]
  funext i
  simp [ket,Complex.real_smul,mul_add,mul_left_comm]

theorem first_trace (K : Small) (A : Op) : (actA K * A).trace = (K * marginalA A).trace := by
  simp [actA,marginalA,Wick.sub,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,
    ite_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem second_trace (K : Small) (A : Op) : (actB K * A).trace = (K * marginalB A).trace := by
  rw [← switch_a A,← first_trace,← switch_tr (actB K * A),← switch_mul]
  have he : switch (actB K) = actA K := rfl
  rw [he]

theorem trace_separates {A : Small} (h : ∀ K : Small, (K*A).trace.re = 0) : A = 0 := by
  ext i j
  have hh := h (Matrix.single j i (conj (A i j)))
  rw [trace_single_mul,smul_eq_mul,mul_comm,Complex.mul_conj,Complex.ofReal_re] at hh
  exact Complex.normSq_eq_zero.mp hh

theorem vanishing {s : ℝ} (hs : Universal s) (ht : s ≤ 1)
    {W Y : Op} (h : Lift s W Y)
    {x : Spec} (hx : Feasible x) {V : Frame} (hv : Unitary V)
    (hz : pairing Y (orbit V x) = 0) :
    marginalA (orbit V x * Y) = 0 ∧ marginalB (orbit V x * Y) = 0 := by
  constructor
  · apply trace_separates
    intro K
    rw [← first_trace]
    exact variation hs ht h hx hv hz _ (preserve_first K)
  · apply trace_separates
    intro K
    rw [← second_trace]
    exact variation hs ht h hx hv hz _ (preserve_second K)

#print axioms vanishing
end Qutrit.Joint
