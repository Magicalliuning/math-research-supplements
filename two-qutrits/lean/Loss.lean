import Gram
import Quartic
open Matrix Zeta2
open scoped ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Witness
noncomputable section

open Wave.Cube

theorem lin_left (x : Col) (P : I3 → Mat) (A : Mat) :
    frob (lin x P) A = ∑ i, x i * frob (P i) A := by
  simp only [lin,frob,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul]
theorem lin_right (x : Col) (P : I3 → Mat) (A : Mat) :
    frob A (lin x P) = ∑ i, star (x i) * frob A (P i) := by
  simp only [lin,frob,conjTranspose_sum,conjTranspose_smul,Matrix.mul_sum,Matrix.mul_smul,
    trace_sum,trace_smul,smul_eq_mul]
theorem lin_frob (x : Col) (P Q : I3 → Mat) :
    frob (lin x P) (lin x Q) = obs (Matrix.of fun i j => frob (P i) (Q j)) x := by
  rw [lin_left]
  simp only [lin_right,obs,dotProduct,Matrix.mulVec,of_apply,Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·)
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
theorem rearr_measure (W : Op) (x y : Col) :
    obs (measure (rearr W) y) x = norm2 (squeeze W (star x) y) := by
  rw [squeeze_lin]
  change _ = frob _ _
  rw [lin_frob]
  simp only [layer,lin_frob]
  rfl
theorem obs_t (A : Mat) (y : Col) :
    obs Aᵀ y = obs A (star y) := by
  simp only [obs,star_star,Matrix.mulVec_transpose,dotProduct_mulVec]
  rw [dotProduct_comm]

theorem obs_kron (A B : Mat) (x y : Col) :
    obs (measure (A ⊗ₖ B) y) x = obs A x * obs B y := by
  have e : measure (A ⊗ₖ B) y = obs B y • A := by
    ext i j
    simp only [measure,of_apply,obs,sliceA,dotProduct,Matrix.mulVec,kronecker_apply,
      Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e,obs,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,mul_comm]
  rfl

theorem obs_sub (A B : Mat) (x : Col) :
    obs (A-B) x = obs A x - obs B x := by
  rw [obs,Matrix.sub_mulVec,dotProduct_sub]; rfl
theorem obs_measure_sub (D E : Op) (x y : Col) :
    obs (measure (D-E) y) x = obs (measure D y) x - obs (measure E y) x := by
  rw [measure_eq,measure_eq,measure_eq,Matrix.sub_mulVec,dotProduct_sub]
theorem htr {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ} (h : A.IsHermitian) :
    A.trace = (A.trace.re:ℂ) := by
  have e : star A.trace = A.trace := by rw [← trace_conjTranspose,h.eq]
  apply Complex.ext
  · simp
  · have t := congrArg Complex.im e
    simp only [Complex.star_def,Complex.conj_im] at t
    rw [Complex.ofReal_im]
    linarith
theorem obs_wt {W : Op} (hw : W.IsHermitian) (x : Col) :
    obs (marg W) x = (wt W (star x):ℂ) := by
  have h : (squeeze W (star x) (star x)).IsHermitian := squeeze_h hw _ _
  rw [wt,← htr h,tr_squeeze,star_star]; rfl
theorem loss_obs {W : Op} (hw : W.IsHermitian) (x y : Col) :
    obs (measure (loss W) y) x =
    ((wt W (star x) * wt W y - e2 (squeeze W (star x) y) : ℝ) : ℂ) := by
  rw [loss,obs_measure_sub,obs_kron,obs_t,obs_wt hw,obs_wt hw,star_star,rearr_measure,
    Complex.ofReal_sub,Complex.ofReal_mul,norm_re]
  rfl
theorem loss_bp {W : Op} (hw : BP W) : BP (loss W) := by
  refine ⟨loss_h hw.1,fun x y => ?_⟩
  have h := loss_obs hw.1 (star x) (star y)
  have e : star (tensorCol x y) = tensorCol (star x) (star y) := by
    ext p
    simp [tensorCol]
  rw [measure_eq,star_star,star_star,← e] at h
  rw [h,Complex.ofReal_re]
  exact sub_nonneg.mpr (frob_bound hw _ _)

theorem lhs4_re (W : Op) (x y : Col) :
    (lhs4 W x y).re = e2 (squeeze W (star x) y)^2 - e4 (squeeze W (star x) y) := by
  let C := squeeze W (star x) y
  change (norm2 C * norm2 C - (C*Cᴴ*C*Cᴴ).trace).re = e2 C^2 - e4 C
  rw [norm_re C,← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re,
    Matrix.mul_assoc (C*Cᴴ) C Cᴴ,sq]
  rfl
theorem avg_ineq {W : Op} (hw : BP W) :
    2 * (avg2 (lhs4 W)).re ≤
      (avg2 (fun x y => obs (measure (loss W) y) x * obs (measure (loss W) y) x)).re := by
  have e : 2 * (avg2 (lhs4 W)).re = (avg2 (fun x y => lhs4 W x y * 2)).re := by
    simp only [avg2,av_mul,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,mul_zero,sub_zero,
      mul_comm (2:ℝ)]
  rw [e]
  apply av_mono
  intro y
  apply av_mono
  intro x
  dsimp only
  rw [loss_obs hw.1,← Complex.ofReal_mul,Complex.ofReal_re,← sq,Complex.mul_re,lhs4_re]
  simpa [mul_comm] using minors_bound hw (star x) y

end
end Wave.Witness

#print axioms Wave.Witness.avg_ineq
#print axioms Wave.Witness.loss_bp
