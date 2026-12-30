import Assemble

/-! Rotate the first two rows to the metric in WeakSplit, sort them, and
recover the original basis. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real ComplexConjugate
namespace Qutrit.U117

abbrev TopVec := Fin 2 × Idx → ℂ
abbrev Rot := Matrix (Fin 2) (Fin 2) ℂ

def applyBob (D : SqM Idx) (y : TopVec) : TopVec :=
  fun p => (D *ᵥ Zeta2.slice y p.1) p.2

theorem commute_top (D : SqM Idx) (U : Rot) (y : TopVec) (i : Fin 2) :
    D *ᵥ Zeta2.slice (Zeta2.move U y) i =
      Zeta2.slice (Zeta2.move U (applyBob D y)) i := by
  rw [Zeta2.move_slice,Zeta2.move_slice,mulVec_add,mulVec_smul,mulVec_smul]
  rfl

theorem plain_rotate (x : TopVec) :
    ∃ U : Rot, Uᴴ*U = 1 ∧
    star (Zeta2.slice (Zeta2.move U x) 0) ⬝ᵥ Zeta2.slice (Zeta2.move U x) 1 = 0 := by
  obtain ⟨U, u, v, _, _, hu, hu', hs, _, _, huv, _⟩ := Zeta2.two_rows x
  let y : TopVec := fun p => if p.1 = 0 then u p.2 else v p.2
  have hy : x = Zeta2.move U y := by
    funext ⟨i,j⟩
    rw [Zeta2.move_apply, Fin.sum_univ_two]
    exact hs i j
  refine ⟨Uᴴ, by rw [conjTranspose_conjTranspose, hu'], ?_⟩
  rw [hy, Zeta2.move_back hu]
  exact huv

theorem metric_sorted (M : SqM Idx) (hm : M.PosSemidef) (x : TopVec) :
    ∃ U : Rot, Uᴴ*U = 1 ∧
      sqLen (Zeta2.slice (Zeta2.move U x) 1) ≤ sqLen (Zeta2.slice (Zeta2.move U x) 0) ∧
      star (Zeta2.slice (Zeta2.move U x) 0) ⬝ᵥ
        (M *ᵥ Zeta2.slice (Zeta2.move U x) 1) = 0 := by
  obtain ⟨D,hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  obtain ⟨U,hU,huv⟩ := plain_rotate (applyBob D x)
  have ho : star (Zeta2.slice (Zeta2.move U x) 0) ⬝ᵥ
      (M *ᵥ Zeta2.slice (Zeta2.move U x) 1) = 0 := by
    rw [hd,star_eq_conjTranspose,← mulVec_mulVec,adjoint_inner,
      conjTranspose_conjTranspose,commute_top,commute_top,huv]
  rcases le_total (sqLen (Zeta2.slice (Zeta2.move U x) 1))
    (sqLen (Zeta2.slice (Zeta2.move U x) 0)) with h|h
  · exact ⟨U,hU,h,ho⟩
  let P := Zeta2.interchange
  have h0 : Zeta2.slice (Zeta2.move (P*U) x) 0 = Zeta2.slice (Zeta2.move U x) 1 := by
    rw [← Zeta2.move_comp,Zeta2.move_slice P]
    simp [P,Zeta2.interchange]
  have h1 : Zeta2.slice (Zeta2.move (P*U) x) 1 = Zeta2.slice (Zeta2.move U x) 0 := by
    rw [← Zeta2.move_comp,Zeta2.move_slice P]
    simp [P,Zeta2.interchange]
  refine ⟨P*U,?_,by rwa [h0,h1],?_⟩
  · unfold P
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Zeta2.interchangeᴴ,
      Zeta2.interchange_iso,one_mul,hU]
  · rw [h0,h1,star_dotProduct,star_mulVec,hm.1.eq,← dotProduct_mulVec,ho,star_zero]

theorem weak_normalize (w : Small) :
    ∃ r : ℝ, ∃ z : Small, 0 ≤ r ∧ sqLen z = 1 ∧ w = √r • z := by
  rcases (sqLen_nn w).eq_or_lt with h|h
  · have hz : w = 0 := congrArg (fun p : EuclideanSpace ℂ Idx => p.ofLp)
      (norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm))
    exact ⟨0,![1,0,0],le_rfl,by norm_num [sqLen_sum,Fin.sum_univ_succ],by simp [hz]⟩
  obtain ⟨h1,he⟩ := Zeta2.unit_normalize h (sqLen_dot w)
  rw [sqLen_dot] at h1
  exact ⟨_,_,h.le,by exact_mod_cast h1,he.symm⟩

def rightGram (x y : Vector) : SqM (Fin 2) :=
  !![star x ⬝ᵥ x,star x ⬝ᵥ y;star y ⬝ᵥ x,star y ⬝ᵥ y]

def measure (x y : Vector) : ℝ := ‖mark x+mark y‖^2

theorem measure_eq (x y : Vector) : measure x y = ‖rightGram x y‖^2 := by
  let B : Twin (Idx × Idx) := of fun i j => if j = 0 then x i else y i
  have he : B*Bᴴ = mark x+mark y := by
    ext i j
    simp [Matrix.mul_apply,Fin.sum_univ_two,B,mark,vecMulVec_apply]
  have hf : Bᴴ*B = rightGram x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [measure,← he,← hf]
  apply Complex.ofReal_injective
  rw [← gram_trace,← gram_trace,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,trace_mul_cycle]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm B]; simp only [Matrix.mul_assoc]

theorem measure_move {U : SqM Idx} (hu : Uᴴ*U=1) (x y : Vector) :
    measure (Zeta2.move U x) (Zeta2.move U y) = measure x y := by
  rw [measure_eq,measure_eq]
  simp only [rightGram,Zeta2.move_dot hu]

theorem dot_rows (x y : Vector) :
    star x ⬝ᵥ y = star (row x 0) ⬝ᵥ row y 0 +
      star (row x 1) ⬝ᵥ row y 1 + star (row x 2) ⬝ᵥ row y 2 := by
  simp only [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,Pi.star_apply,add_assoc]
  rfl

theorem prepared_gram {x y : Vector} {r : ℝ} {z : Small}
    (hx : row x 2 = 0) (hy : row y 2 = √r • z) (hr : 0 ≤ r) (hz : sqLen z = 1) :
    rightGram x y = perturbGram (rowPair x y 0) (rowPair x y 1) r := by
  have he : star (row y 2) ⬝ᵥ row y 2 = (r : ℂ) := by
    rw [hy,star_smul,star_trivial,smul_dotProduct,dotProduct_smul,sqLen_dot,hz,smul_smul,
      Real.mul_self_sqrt hr,Complex.ofReal_one,Complex.real_smul,mul_one]
  have h (i j : Fin 2) (k : Idx) :
      ((rowPair x y k)ᴴ * rowPair x y k) i j =
      star ((rowPair x y k).col i) ⬝ᵥ ((rowPair x y k).col j) := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rightGram,perturbGram,h,col0,col1,dot_rows,he,hx]

end Qutrit.U117

namespace Qutrit.U117
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real
theorem recover_state {U : SqM Idx} (hu : Uᴴ*U=1) (x y : Vector)
    (h : Zeta2.Sep (state (Zeta2.move U x) (Zeta2.move U y))) : Zeta2.Sep (state x y) := by
  have hh := Zeta2.sep_map Uᴴ h
  have he : Uᴴ * (Uᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose,hu]
  change Zeta2.Sep (Zeta2.rowMap Uᴴ
    (1+(Zeta2.ket (Zeta2.move U x) + Zeta2.ket (Zeta2.move U y)))) at hh
  rw [Zeta2.rowMap_add,Zeta2.rowMap_add,Zeta2.rowMap_unit he,Zeta2.rowMap_ket,
    Zeta2.rowMap_ket,Zeta2.move_back hu,Zeta2.move_back hu] at hh
  exact hh

theorem upper_transform (U : Rot) (x : Vector) :
    Zeta2.move (Zeta2.extendPair U) x =
    Zeta2.joinRows (Zeta2.move U (Zeta2.upperRows x)) (row x 2) := by
  conv_lhs => rw [← Zeta2.join_upper x]
  exact Zeta2.move_join _ _ _

theorem row_zero_sep {x y : Vector} (hx : row x 2 = 0) (hm : measure x y ≤ 4) :
    Zeta2.Sep (state x y) := by
  obtain ⟨r,z,hr,hz,ht⟩ := weak_normalize (row y 2)
  obtain ⟨U,hU,hs,ho⟩ := metric_sorted _ (metric_psd hr hz) (Zeta2.upperRows y)
  apply recover_state (Zeta2.extend_iso hU)
  have hx' : row (Zeta2.move (Zeta2.extendPair U) x) 2 = 0 := by
    rw [upper_transform]; exact hx
  have hy' : row (Zeta2.move (Zeta2.extendPair U) y) 2 = √r • z := by
    rw [upper_transform]; exact ht
  apply prepared_sep hx' hy'
  refine ⟨hr,hz,?_,?_,?_⟩
  · rw [upper_transform U y]; exact hs
  · rw [← prepared_gram hx' hy' hr hz,← measure_eq,measure_move (Zeta2.extend_iso hU)]
    exact hm
  · rw [upper_transform U y]; exact ho

#print axioms row_zero_sep
end Qutrit.U117
