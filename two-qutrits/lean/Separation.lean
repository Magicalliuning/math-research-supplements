import Hull
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

abbrev Lf := Op →ₗ[ℝ] ℝ
abbrev Col := I3 → ℂ
def realtr : Lf := Complex.reLm.comp (Matrix.traceLinearMap Idx ℝ ℂ)
def functional (f : Op →L[ℝ] ℝ) (a : ℝ) : Lf := f.toLinearMap - a • realtr

theorem sep_functional {A : Op} (hp : 0 < A.trace.re) (hn : ¬ Sep A) :
    ∃ f : Lf, f A < 0 ∧ ∀ x y : Col, star x ⬝ᵥ x=1 → star y ⬝ᵥ y=1 →
      0 < f (ket x ⊗ₖ ket y) := by
  let : LocallyConvexSpace ℝ Op := NormedSpace.toLocallyConvexSpace
  have hA : A.trace.re⁻¹ • A ∉ convexHull ℝ products := by
    intro h
    have hs := Sep.scale hp.le (show Sep _ from sep_hull h)
    rw [smul_inv_smul₀ hp.ne'] at hs
    exact hn hs
  obtain ⟨f,a,hf,ha⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ products)
    (compact_hull products_compact).isClosed hA
  refine ⟨functional f a, ?_, ?_⟩
  · rw [map_smul,smul_eq_mul,inv_mul_lt_iff₀ hp] at hf
    change f A - a * A.trace.re < 0
    linarith
  · intro x y hx hy
    have h := ha _ (product_mem hx hy)
    change 0 < f _ - a * (ket x ⊗ₖ ket y).trace.re
    have e (u : Col) (hu : star u ⬝ᵥ u=1) : (ket u).trace = 1 := by
      rw [ket,Matrix.trace_vecMulVec,dotProduct_comm,hu]
    rw [Matrix.trace_kronecker,e x hx,e y hy,one_mul,Complex.one_re,mul_one]
    exact sub_pos.mpr h

def represent (f : Lf) : Op := Matrix.of fun i j =>
  (((f (single j i 1)):ℂ) - (f (single j i Complex.I):ℂ) * Complex.I)
def herm (f : Lf) : Op := (1/2:ℝ) • (represent f + (represent f)ᴴ)
theorem herm_h (f : Lf) : (herm f).IsHermitian := by
  unfold IsHermitian herm
  simp [add_comm]
theorem split_entry (i j : Idx) (z : ℂ) :
    single i j z = z.re • single i j 1 + z.im • single i j Complex.I := by
  ext a b
  by_cases hi : i=a ∧ j=b
  · simp [hi,Complex.real_smul,Complex.re_add_im]
  · simp [hi]
theorem singles (A : Op) : (∑ i, ∑ j, single j i (A j i)) = A := by
  ext i j
  simp [Matrix.sum_apply,single_apply,ite_and]
theorem rep_trace (f : Lf) (A : Op) : ((represent f)*A).trace.re = f A := by
  have h := congrArg f (singles A)
  rw [← h]
  simp only [represent,Matrix.trace,diag_apply,Matrix.mul_apply,of_apply,
    Complex.re_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [split_entry j i (A j i),map_add,map_smul,map_smul]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem herm_trace (f : Lf) (A : Op) (hh : A.IsHermitian) :
    (herm f * A).trace.re = f A := by
  have h : ((represent f)ᴴ * A).trace = star ((represent f * A).trace) := by
    rw [← Matrix.trace_conjTranspose,conjTranspose_mul,hh.eq,trace_mul_comm]
  rw [herm,Matrix.smul_mul,tr_real_scale,Matrix.add_mul,Matrix.trace_add,h,Complex.add_re]
  simp only [Complex.star_def,Complex.conj_re,rep_trace]
  ring

theorem realtrace (A : Op) (h : A.IsHermitian) : A.trace = (A.trace.re : ℂ) := by
  have e : star A.trace = A.trace := by rw [← Matrix.trace_conjTranspose,h.eq]
  apply Complex.ext
  · simp
  · have t := congrArg Complex.im e
    simp only [Complex.star_def,Complex.conj_im] at t
    simp only [Complex.ofReal_im]
    linarith
theorem basis_prod (p : Idx) :
    ket (Pi.single p.1 1) ⊗ₖ ket (Pi.single p.2 1) = single p p 1 := by
  rcases p with ⟨r,s⟩
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [ket,vecMulVec,Pi.single_apply,single_apply,eq_comm]
  split_ifs <;> simp_all <;> grind
theorem trace_functional_pos (f : Lf)
    (hf : ∀ x y : Col, star x ⬝ᵥ x=1 → star y ⬝ᵥ y=1 →
      0 < f (ket x ⊗ₖ ket y)) : 0 < (herm f).trace.re := by
  rw [← Matrix.mul_one (herm f),herm_trace f 1 isHermitian_one]
  have hone : (1:Op) = ∑ p, single p p 1 := by
    ext i j
    simp [Matrix.sum_apply,single_apply,ite_and,Matrix.one_apply]
  rw [hone,map_sum]
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro p _
  rw [← basis_prod]
  exact hf _ _ (by simp) (by simp)
end
end Wave.Witness
#print axioms Wave.Witness.sep_functional
#print axioms Wave.Witness.herm_trace

