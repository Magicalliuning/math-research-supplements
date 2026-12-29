import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! An elementary route to the common-zero theorem for three traceless
Hermitian matrices of size three. For the theorem see Damm and Faßbender,
arXiv:1910.08813, Proposition 13(a). The odd determinant is used twice,
first over the complex numbers and then over the reals. -/
noncomputable section
open Matrix Set
open scoped Matrix.Norms.Elementwise ComplexConjugate
namespace Qutrit.Neutral
abbrev M (K : Type) := Matrix (Fin 3) (Fin 3) K
abbrev Vec (K : Type) := Fin 3 → K
variable {K : Type} [RCLike K]

def NullTrace (A : M K) : Prop := A.IsHermitian ∧ A.trace = 0
def Isometry (U : M K) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1
def value (A : M K) (v : Vec K) : ℝ := RCLike.re (star v ⬝ᵥ (A *ᵥ v))

theorem transform_value (A U : M K) (v : Vec K) :
    value (Uᴴ * A * U) v = value A (U *ᵥ v) := by
  rw [value,value,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,star_mulVec]

theorem Isometry.nonzero {U : M K} (hu : Isometry U) {z : Vec K} (hz : z ≠ 0) :
    U *ᵥ z ≠ 0 := by
  intro h
  apply hz
  have he := congrArg (fun x => Uᴴ *ᵥ x) h
  simpa only [mulVec_mulVec,hu.1,one_mulVec,mulVec_zero] using he

theorem NullTrace.rotate {U A : M K} (h : NullTrace A) (hu : Isometry U) :
    NullTrace (Uᴴ * A * U) := by
  constructor
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h.1.eq,
      Matrix.mul_assoc]
  · rw [trace_mul_cycle,hu.2,Matrix.one_mul,h.2]

theorem NullTrace.combine {A B : M K} (ha : NullTrace A) (hb : NullTrace B) (r s : ℝ) :
    NullTrace (r • A + s • B) := by
  exact ⟨(ha.1.smul (by rfl)).add (hb.1.smul (by rfl)),
    by rw [trace_add,trace_smul,trace_smul,ha.2,hb.2,smul_zero,smul_zero,add_zero]⟩

theorem combine_value (A B : M K) (r s : ℝ) (z : Vec K) :
    value (r • A+s • B) z = r*value A z + s*value B z := by
  simp only [value,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,map_add,RCLike.smul_re]

theorem cross_zero {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h : f a * f b ≤ 0) : ∃ t ∈ Icc a b, f t = 0 := by
  rcases le_total (f a) (f b) with he|he
  · apply intermediate_value_Icc hab hf.continuousOn
    exact ⟨by_contra fun hn => h.not_gt (mul_pos (not_le.mp hn) ((not_le.mp hn).trans_le he)),
      by_contra fun hn => h.not_gt (mul_pos_of_neg_of_neg (he.trans_lt (not_le.mp hn)) (not_le.mp hn))⟩
  · apply intermediate_value_Icc' hab hf.continuousOn
    exact ⟨by_contra fun hn => h.not_gt (mul_pos ((not_le.mp hn).trans_le he) (not_le.mp hn)),
      by_contra fun hn => h.not_gt (mul_pos_of_neg_of_neg (not_le.mp hn) (he.trans_lt (not_le.mp hn)))⟩

theorem det_real_zero {A : M K} (h : A.IsHermitian) (hz : RCLike.re A.det = 0) :
    A.det = 0 := by
  have he : conj A.det = A.det := by
    change star A.det = _
    rw [← det_conjTranspose,h.eq]
  rw [← RCLike.conj_eq_iff_re.mp he,hz,RCLike.ofReal_zero]

theorem singular_pair {A B : M K} (ha : NullTrace A) (hb : NullTrace B) :
    ∃ S D : M K, NullTrace S ∧ S.det = 0 ∧ NullTrace D ∧
      ∀ z, value S z = 0 → value D z = 0 → value A z = 0 ∧ value B z = 0 := by
  let f := fun t : ℝ => RCLike.re (t • A + (1-t^2) • B).det
  have hc : Continuous f := by
    unfold f
    apply RCLike.continuous_re.comp
    exact Continuous.matrix_det (by fun_prop)
  have he : f (-1)*f 1 ≤ 0 := by
    have h1 : f 1 = RCLike.re A.det := by simp [f]
    have h2 : f (-1) = -RCLike.re A.det := by
      simp [f,det_neg,show (-1 : K)^3 = -1 by ring]
    rw [h1,h2,neg_mul]
    exact neg_nonpos.mpr (mul_self_nonneg _)
  obtain ⟨t,_,ht⟩ := cross_zero hc (by norm_num) he
  have hs := ha.combine hb t (1-t^2)
  have hd := det_real_zero hs.1 ht
  by_cases ht0 : t = 0
  · exact ⟨_,A,hs,hd,ha,fun z hz h => ⟨h,by simpa [ht0] using hz⟩⟩
  refine ⟨_,B,hs,hd,hb,fun z hz h => ⟨?_,h⟩⟩
  rw [combine_value,h,mul_zero,add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left ht0

theorem singular_axes {A : M K} (ha : NullTrace A) (hd : A.det = 0) :
    ∃ (U : M K) (d : K), Isometry U ∧ Uᴴ*A*U = diagonal ![d,-d,0] := by
  let V : M K := ha.1.eigenvectorUnitary
  let r : Vec K := RCLike.ofReal ∘ ha.1.eigenvalues
  have hv : Isometry V :=
    ⟨ha.1.eigenvectorUnitary.property.1,ha.1.eigenvectorUnitary.property.2⟩
  have he : Vᴴ*A*V = diagonal r := by
    simpa only [Unitary.conjStarAlgAut_star_apply,star_eq_conjTranspose] using!
      ha.1.conjStarAlgAut_star_eigenvectorUnitary
  have hprod : (∏ i, r i) = 0 := by
    rw [← det_diagonal,← he,det_mul,det_mul,hd,mul_zero,zero_mul]
  obtain ⟨k,_,hk⟩ := Finset.prod_eq_zero_iff.mp hprod
  let e := Equiv.swap (2 : Fin 3) k
  let U := V.submatrix id e
  have hu : Isometry U := by
    constructor
    · change Vᴴ.submatrix e id * V.submatrix id e = 1
      rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,hv.1,submatrix_one_equiv]
    · change V.submatrix id e * Vᴴ.submatrix e id = 1
      rw [submatrix_mul_equiv,hv.2,submatrix_id_id]
  have hh : Uᴴ*A*U = diagonal (r ∘ e) := by
    change Vᴴ.submatrix e id * A * V.submatrix id e = _
    conv_lhs => lhs; rhs; rw [← submatrix_id_id A]
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
        ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,he,submatrix_diagonal_equiv]
  have hz : (r ∘ e) 2 = 0 := by simp [e,hk]
  have ht := (ha.rotate hu).2
  rw [hh,trace_diagonal,Fin.sum_univ_three,hz,add_zero] at ht
  refine ⟨U,(r ∘ e) 0,hu,?_⟩
  rw [hh]
  apply congrArg diagonal
  funext i
  fin_cases i
  · rfl
  · exact eq_neg_of_add_eq_zero_right ht
  · exact hz

#print axioms singular_pair
#print axioms singular_axes
end Qutrit.Neutral
