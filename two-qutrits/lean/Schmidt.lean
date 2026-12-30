import SpectralMatrix
open Matrix
open scoped ComplexOrder Real Kronecker
namespace Wave
noncomputable section

def matOf (x : Vec) : Mat := Matrix.of fun i j => x (i,j)
def supp (s : I3 → ℝ) (i : I3) : ℂ := if s i = 0 then 0 else 1

theorem zero_of_gram {B : Mat} {i : I3} (h : (B * Bᴴ) i i = 0) : ∀ j, B i j = 0 := by
  have hs : (fun j => B i j) ⬝ᵥ star (fun j => B i j) = 0 := h
  rw [dotProduct_comm] at hs
  have hz := dotProduct_star_self_eq_zero.mp hs
  exact fun j => congrFun hz j

theorem rows_normalize (B : Mat) (s : I3 → ℝ)
    (h : B*Bᴴ = diagonal (fun i => (s i : ℂ)^2)) :
    ∃ V : Mat, Vᴴ * V = diagonal (supp s) ∧ V * diagonal (supp s) = V ∧
      ∀ i a, B i a = s i * V a i := by
  let V := Matrix.of fun a i => (s i : ℂ)⁻¹ * B i a
  have vac (i a : I3) (hi : s i = 0) : B i a = 0 := by
    apply zero_of_gram
    rw [h,diagonal_apply_eq,hi]
    simp
  refine ⟨V,?_,?_,?_⟩
  · ext i j
    have e : (Vᴴ * V) i j = (s i : ℂ)⁻¹ * (s j : ℂ)⁻¹ * (B * Bᴴ) j i := by
      simp only [Matrix.mul_apply,V,Matrix.conjTranspose_apply,of_apply,star_mul',
        star_inv₀,Complex.star_def,Complex.conj_ofReal,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [e,h,diagonal_apply,diagonal_apply]
    by_cases hij : i = j
    · subst j
      by_cases hi : s i = 0
      · simp [hi,supp]
      · have hh : (s i : ℂ) ≠ 0 := by simpa using hi
        simp only [if_true,supp,if_neg hi]
        field_simp
    · simp [hij,Ne.symm hij]
  · ext a i
    rw [Matrix.mul_diagonal]
    by_cases hi : s i = 0 <;> simp [V,supp,hi]
  · intro i a
    by_cases hi : s i = 0
    · simp [hi,vac i a hi]
    · have hh : (s i : ℂ) ≠ 0 := by simpa using hi
      simp only [V,of_apply,← mul_assoc,mul_inv_cancel₀ hh,one_mul]

theorem schmidt (x : Vec) :
    ∃ (U V : Mat) (s : I3 → ℝ),
    Uᴴ * U = 1 ∧ Vᴴ * V = diagonal (supp s) ∧ V * diagonal (supp s) = V ∧
    (∀ i, 0 ≤ s i) ∧ (star x ⬝ᵥ x).re = ∑ i, s i ^ 2 ∧
    ∀ i a, x (i,a) = ∑ j, U i j * (s j : ℂ) * V a j := by
  let A := matOf x
  have hp := posSemidef_self_mul_conjTranspose A
  let D := hp.isHermitian
  let s : I3 → ℝ := fun i => √(D.eigenvalues i)
  let U : Mat := D.eigenvectorUnitary
  let B := Uᴴ * A
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self D.eigenvectorUnitary
  have uh : U * Uᴴ = 1 := Unitary.coe_mul_star_self D.eigenvectorUnitary
  have hd (i : I3) : s i ^ 2 = D.eigenvalues i := Real.sq_sqrt (hp.eigenvalues_nonneg i)
  have de : A * Aᴴ = U * diagonal (fun i => (D.eigenvalues i : ℂ)) * Uᴴ := D.spectral_theorem
  have hb : B * Bᴴ = diagonal (fun i => (s i : ℂ)^2) := by
    unfold B
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ A Aᴴ,
        de,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul,Matrix.mul_assoc,hu,mul_one]
    simp only [← Complex.ofReal_pow,hd]
  obtain ⟨V,hv,hv',entry⟩ := rows_normalize B s hb
  refine ⟨U,V,s,hu,hv,hv',fun i => Real.sqrt_nonneg _,?_,?_⟩
  · have e : star x ⬝ᵥ x = (A * Aᴴ).trace := by
      rw [dotProduct_comm]
      simp only [dotProduct,Fintype.sum_prod_type,Pi.star_apply, Matrix.trace,diag_apply,
        mul_apply,conjTranspose_apply,A,matOf,of_apply]
    rw [e,D.trace_eq_sum_eigenvalues]
    simp only [Complex.re_sum,hd]
    rfl
  · intro i a
    have e : A = U * B := by rw [show B=Uᴴ*A from rfl, ← Matrix.mul_assoc,uh,one_mul]
    change A i a = _
    rw [e,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [entry, mul_assoc]

def carrier (U V : Mat) : Op := (Uᴴ)ᵀ ⊗ₖ V

theorem carrier_iso {U V : Mat} {s : I3 → ℝ} (hu : Uᴴ*U=1)
    (hv : Vᴴ*V=diagonal (supp s)) (hvd : V*diagonal (supp s)=V) :
    let L := carrier U V
    (Lᴴ*L)*(Lᴴ*L)=Lᴴ*L ∧ L*(Lᴴ*L)=L := by
  have h : ((Uᴴ)ᵀ)ᴴ * (Uᴴ)ᵀ = 1 := by
    rw [← show (Uᴴᴴ)ᵀ = ((Uᴴ)ᵀ)ᴴ from rfl,conjTranspose_conjTranspose,
        ← Matrix.transpose_mul, hu,transpose_one]
  have d : diagonal (supp s) * diagonal (supp s) = diagonal (supp s) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : s i = 0 <;> simp [supp,hi]
  dsimp only [carrier]
  rw [conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h,hv,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,d,hvd,mul_one,mul_one]
  exact ⟨rfl,rfl⟩
end
end Wave
#print axioms Wave.schmidt
#print axioms Wave.carrier_iso

