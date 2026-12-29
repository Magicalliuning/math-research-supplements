import BaseZ2
import Orthogonal
import Marginal

/-! Sorted Schmidt coefficients, including zero coefficients.
The columns of the left matrix are in decreasing weight order. -/
noncomputable section
open Matrix WithLp
open scoped MatrixOrder ComplexOrder InnerProductSpace ComplexConjugate Real
namespace Qutrit.Schmidt

def iso (f : Tri → LocalVec) : Prop :=
  ∀ i j, ip (f i) (f j) = if i = j then 1 else 0

theorem normalized_rows (b : Tri → LocalVec) (ho : OrthRows b) :
    ∃ f : Tri → LocalVec, iso f ∧ ∀ i, b i = √(weight (b i)) • f i := by
  let s := {i : Tri | b i ≠ 0}
  let z (i : Tri) := (√(weight (b i)))⁻¹ • b i
  let x := fun i => (toLp 2 (z i) : EuclideanSpace ℂ Tri)
  have hw (i : Tri) (h : i ∈ s) : 0 < weight (b i) := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (show b i ≠ 0 from h)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr hj) _⟩
  have horth : Orthonormal ℂ (s.domRestrict x) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    change ip (z i) (z j) = _
    by_cases he : i = j
    · subst j
      rw [if_pos rfl]
      exact (Zeta2.unit_normalize (hw i i.property) (ip_weight (b i))).1
    · have hi : i.val ≠ j.val := fun h => he (Subtype.ext h)
      have hh := ho i j hi
      unfold ip at *
      rw [if_neg he]
      simp only [z,star_smul,smul_dotProduct,dotProduct_smul,hh,smul_zero]
  obtain ⟨B,hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (EuclideanSpace ℂ Tri) = Fintype.card Tri)
  refine ⟨fun i => (B i).ofLp,?_,?_⟩
  · intro i j
    have hh := orthonormal_iff_ite.mp B.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at hh
    exact hh
  · intro i
    by_cases hi : b i = 0
    · simp [hi,weight]
    change b i = √(weight (b i)) • (B i).ofLp
    rw [hB i hi]
    change b i = √(weight (b i)) • ((√(weight (b i)))⁻¹ • b i)
    exact (smul_inv_smul₀ (Real.sqrt_pos.mpr (hw i hi)).ne' _).symm

theorem decomposition (v : Ket) (hv : star v ⬝ᵥ v = 1) :
    ∃ (a b : Tri → LocalVec) (s : Tri → ℝ), iso a ∧ iso b ∧ Antitone s ∧
      (∀ i, 0 ≤ s i) ∧ (∑ i, s i ^ 2) = 1 ∧
      v = ∑ i, s i • productVec (a i) (b i) := by
  let X := Zeta2.squareRows v
  have hx := posSemidef_self_mul_conjTranspose X
  obtain ⟨U,d,hU⟩ := Wick.axes_exist hx
  let B := U*X
  have hb : B*Bᴴ = U117.diagR d := by
    unfold B
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U X]
    exact hU.diag
  have he (i j : Tri) : ip (B.row i) (B.row j) = U117.diagR d j i := by
    rw [← hb]
    simp [ip,dotProduct,Matrix.mul_apply,mul_comm]
  have ho : OrthRows B.row := fun i j hij => by
    rw [he,U117.diagR,diagonal_apply_ne _ (Ne.symm hij)]
  have hd (i : Tri) : weight (B.row i) = d i := by
    have hh := he i i
    rw [ip_weight,U117.diagR,diagonal_apply_eq] at hh
    exact Complex.ofReal_injective hh
  obtain ⟨b,hb',hz⟩ := normalized_rows B.row ho
  have htr : (X*Xᴴ).trace.re = 1 := by
    have h : mass v = 1 := by rw [← hv,dotProduct_comm,dotProduct,Fintype.sum_prod_type_right]; rfl
    have h1 : (X*Xᴴ).trace = mass v := by
      simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,mass]
      exact Finset.sum_comm
    rw [h1,h,Complex.one_re]
  refine ⟨Uᴴ.col,b,fun i => √(d i),?_,hb',fun _ _ hij => Real.sqrt_le_sqrt (hU.sorted hij),
    fun _ => Real.sqrt_nonneg _,?_,?_⟩
  · intro i j
    change ((Uᴴ)ᴴ*Uᴴ) i j = _
    rw [conjTranspose_conjTranspose,hU.right,one_apply]
  · simp_rw [Real.sq_sqrt (hU.nn _)]
    rw [Fin.sum_univ_three,← hU.trace,htr]
  · have h : Uᴴ*B = X := by unfold B; rw [← Matrix.mul_assoc,hU.left,one_mul]
    funext ⟨i,j⟩
    have ht : v (i,j) = ∑ k, Uᴴ i k * B.row k j := by
      change X i j = _
      conv_lhs => rw [← h,Matrix.mul_apply]
      rfl
    rw [ht,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [hz,hd]
    change Uᴴ i k * (√(d k) • b k j) = √(d k) • (Uᴴ i k * b k j)
    exact mul_smul_comm _ _ _

#print axioms decomposition
end Qutrit.Schmidt
