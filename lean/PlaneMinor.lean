import CertAlgebra
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def mix (C : Mat) (x y : Col) := star x ⬝ᵥ C *ᵥ y
def flatPos (C : Mat) (z : Col) : Prop :=
  C.IsHermitian ∧ ∀ y : Col, star y ⬝ᵥ z = 0 → 0 ≤ (mix C y y).re
def twoCols (x y : Col) : Matrix I3 (Fin 2) ℂ := Matrix.of fun i j => if j=0 then x i else y i
theorem two_zero {x y z : Col} (hx : star x ⬝ᵥ z = 0) (hy : star y ⬝ᵥ z = 0)
    (p : Fin 2 → ℂ) : star (twoCols x y *ᵥ p) ⬝ᵥ z = 0 := by
  rw [Matrix.star_mulVec,← dotProduct_mulVec]
  have he : (twoCols x y)ᴴ *ᵥ z = 0 := by
    funext j
    fin_cases j
    · exact hx
    · exact hy
  rw [he,dotProduct_zero]
theorem two_psd {C : Mat} {x y z : Col} (hc : flatPos C z) (hx : star x ⬝ᵥ z = 0)
    (hy : star y ⬝ᵥ z = 0) :
    ((twoCols x y)ᴴ*C*twoCols x y).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hc.1.eq,
      Matrix.mul_assoc]
  · intro p
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← Matrix.star_mulVec]
    rw [Complex.nonneg_iff]
    exact ⟨hc.2 _ (two_zero hx hy p),by rw [← trace_form]; exact trace_real hc.1 (ket_pos _).isHermitian⟩

theorem two_lower {C : Mat} {x y z : Col} (hc : flatPos C z)
    (hx : star x ⬝ᵥ z = 0) (hy : star y ⬝ᵥ z = 0) :
    0 ≤ (mix C x x * mix C y y - mix C x y * mix C y x).re := by
  have h := (Complex.nonneg_iff.mp (two_psd hc hx hy).det_nonneg).1
  rw [det_fin_two] at h
  have he (i j : Fin 2) :
      ((twoCols x y)ᴴ*C*twoCols x y) i j =
        mix C (if i=0 then x else y) (if j=0 then x else y) := by
    rw [Matrix.mul_assoc]
    simp only [twoCols,Matrix.mul_apply,of_apply,conjTranspose_apply,mix,Matrix.mulVec,
      dotProduct,Pi.star_apply]
    split <;> split <;> rfl
  simpa only [he,if_true,if_neg (show (1:Fin 2)≠0 by decide)] using h

def axisZ (a : Shape) (x : Col) : Col := fun i => (a i:ℂ)*x i
theorem squeeze_plane {X : Op} {a : Shape} (hx : X.IsHermitian) (h : onPlane X a) (x : Col) :
    flatPos (squeeze X x x) (axisZ a x) := by
  refine ⟨squeeze_h hx _ _,?_⟩
  intro y hy
  rw [mix,squeeze,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← Matrix.star_mulVec,port_tensor]
  exact h _ _ hy

end
end Wave.SOS

#print axioms Wave.SOS.two_lower
#print axioms Wave.SOS.squeeze_plane
