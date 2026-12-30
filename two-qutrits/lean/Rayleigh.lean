import Rays
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom
noncomputable section

def rv (A : Op) (x : Vec) : ℝ := (star x ⬝ᵥ A *ᵥ x).re
def normV (x : Vec) : ℝ := (star x ⬝ᵥ x).re
def pointG (Y : Op) (d l h : ℝ) (x : Vec) :=
   d*(l+h)*rv Y x - d^2*rv (Y*Y) x - l*h*normV x
def ipR (a b : Shape) := ∑ i, a i * b i

theorem ipR_diag (a b : Shape) :
    star (diagv a) ⬝ᵥ diagv b = (ipR a b:ℂ) := by
  simp [ipR,dotProduct,diagv,Fintype.sum_prod_type,apply_ite star]
theorem norm_diag (a : Shape) : normV (diagv a) = ipR a a := by
  rw [normV,ipR_diag,Complex.ofReal_re]
theorem norm_coords {U : Op} (hu : ortho U) (v : Vec) :
    normV v = ∑ i, ‖(Uᴴ *ᵥ v) i‖ ^ 2 := by
  have he : model U (fun _ => 1) = 1 := by
    simp [model,diagonal_one,hu.2]
  have e := form_model (U:=U) (fun _ => 1) v
  simpa only [he,one_mulVec,one_mul,normV] using e

theorem spectrum_floor {Y : Op} {L : ℝ} (hs : Spectrum Y L) {d l h : ℝ}
    (hd : 0 < d) (hl : 0 ≤ l) (hh : d*L ≤ h) (x : Vec) :
    0 ≤ pointG Y d l h x + (l+d/2)*(h+d/2)*normV x := by
  obtain ⟨U,s,hu,he,hb⟩ := hs
  have h0 (i : Idx) :
      0 ≤ d*(l+h)*s i - d^2*(s i*s i) - l*h + (l+d/2)*(h+d/2) := by
    have hp : 0 ≤ s i + 1/2 := by linarith only [(hb i).1]
    have hq : 0 ≤ l+d/2+h-d*s i := by
      linarith only [hl,hd,hh,mul_le_mul_of_nonneg_left (hb i).2 hd.le]
    linarith only [mul_nonneg (mul_nonneg hd.le hp) hq]
  simp only [pointG,rv,he,model_mul hu,form_model,norm_coords hu,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  linarith only [mul_nonneg (h0 i) (sq_nonneg ‖(Uᴴ *ᵥ x) i‖)]

theorem eig_two {Y : Op} {L : ℝ} {v : Vec} (h : Y *ᵥ v = (L:ℂ) • v) :
    (Y*Y) *ᵥ v = ((L^2:ℝ):ℂ) • v := by
  rw [← mulVec_mulVec,h,Matrix.mulVec_smul,h,smul_smul,Complex.ofReal_pow,sq]
theorem eig_form {Y : Op} {L : ℝ} {v : Vec} (h : Y *ᵥ v = (L:ℂ) • v) :
    rv Y v = L * normV v := by
  rw [rv,h,dotProduct_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
     Complex.ofReal_im,zero_mul,sub_zero]; rfl
theorem eig_zero {Y : Op} {L d l : ℝ} {v : Vec} (h : Y *ᵥ v = (L:ℂ) • v)
    (hd : d*L=l) : pointG Y d l l v = 0 := by
  rw [pointG,eig_form h,eig_form (eig_two h),← hd]
  ring

end
end Wave.Edge

#print axioms Wave.Edge.spectrum_floor
