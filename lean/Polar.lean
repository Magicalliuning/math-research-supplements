import Schmidt
open Matrix
open scoped ComplexOrder
namespace Wave.Witness
noncomputable section
def contract (K : Mat) := (1-K*Kᴴ).PosSemidef ∧ (1-Kᴴ*K).PosSemidef
def e2 (A : Mat) : ℝ := (A*Aᴴ).trace.re
def e4 (A : Mat) : ℝ := ((A*Aᴴ)*(A*Aᴴ)).trace.re

theorem polar (A : Mat) : ∃ (K : Mat) (s : I3 → ℝ),
    contract K ∧ (∀ i, 0 ≤ s i) ∧ (A*K).trace.re = ∑ i, s i ∧
      e2 A = ∑ i, (s i)^2 ∧ e4 A = ∑ i, (s i)^4 := by
  let hp := posSemidef_self_mul_conjTranspose A
  let h := hp.isHermitian
  let U : Mat := h.eigenvectorUnitary
  let s := fun i => √(h.eigenvalues i)
  let R : Mat := diagonal (supp s)
  let t := fun i => (s i : ℂ)
  let D := diagonal (fun i => t i ^ 2)
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have uh : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hr (i : I3) : s i ^ 2 = h.eigenvalues i := Real.sq_sqrt (hp.eigenvalues_nonneg i)
  have he : A * Aᴴ = U * D * Uᴴ := by
    simp only [D,t,← Complex.ofReal_pow,hr]
    exact h.spectral_theorem
  have hb : (Uᴴ*A) * (Uᴴ*A)ᴴ = D := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ A Aᴴ,
       he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul,Matrix.mul_assoc,hu,mul_one]
  obtain ⟨V,hv,hv',hv''⟩ := rows_normalize (Uᴴ*A) s hb
  let F := Vᵀ
  have ff : F * Fᴴ = R := by
    rw [show Fᴴ=(Vᴴ)ᵀ from rfl,show F=Vᵀ from rfl,← Matrix.transpose_mul,hv,diagonal_transpose]
  have rf : R * F = F := by
    have e := congrArg Matrix.transpose hv'
    rwa [Matrix.transpose_mul,diagonal_transpose] at e
  have df : Uᴴ * A = diagonal t * F := by
    ext i j
    rw [diagonal_mul]
    exact hv'' _ _
  have dR : diagonal t * R = diagonal t := by
    rw [show R=diagonal (supp s) from rfl,diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hs : s i = 0 <;> simp [t,supp,hs]
  let K := Fᴴ * Uᴴ
  have kq : Kᴴ*K*Kᴴ = Kᴴ := by
    simp only [K,conjTranspose_mul,conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,
      hu,mul_one,Matrix.mul_assoc U F Fᴴ,ff,Matrix.mul_assoc,rf]
  have pk : (K*Kᴴ)*(K*Kᴴ) = K*Kᴴ := by rw [Matrix.mul_assoc,← Matrix.mul_assoc Kᴴ,kq]
  have kp : (Kᴴ*K)*(Kᴴ*K) = Kᴴ*K := by rw [← Matrix.mul_assoc,kq]
  refine ⟨K,s,⟨project_pos (isHermitian_one.sub (posSemidef_self_mul_conjTranspose K).isHermitian)
       (compl_idem pk),project_pos (isHermitian_one.sub (posSemidef_conjTranspose_mul_self K).isHermitian)
       (compl_idem kp)⟩,fun i => Real.sqrt_nonneg _,?_,?_,?_⟩
  · unfold K
    rw [trace_mul_cycle',← Matrix.mul_assoc,df,Matrix.mul_assoc,ff,dR,trace_diagonal,Complex.re_sum]
    simp [t]
  · rw [e2,he,trace_mul_cycle,hu,one_mul,show D=diagonal (fun i => t i ^ 2) from rfl,
      trace_diagonal,Complex.re_sum]
    simp only [t,← Complex.ofReal_pow,Complex.ofReal_re]
  · rw [e4,he,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,hu,mul_one,
      trace_mul_cycle,← Matrix.mul_assoc,hu,one_mul]
    simp only [D,diagonal_mul_diagonal,trace_diagonal,t,Complex.re_sum,← Complex.ofReal_pow,
      ← Complex.ofReal_mul,Complex.ofReal_re]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem singular_est {A : Mat} {r : ℝ}
    (hr : ∀ K : Mat, contract K → (A*K).trace.re ^ 2 ≤ r) :
    e2 A ≤ r ∧ 2 * (e2 A ^ 2 - e4 A) ≤ (r - e2 A)^2 := by
  obtain ⟨K,s,hk,hs,hn,he,he'⟩ := polar A
  have h := hr K hk
  rw [hn,Fin.sum_univ_three] at h
  rw [he,he',Fin.sum_univ_three,Fin.sum_univ_three]
  have x := hs 0
  have y := hs 1
  have z := hs 2
  have a := mul_nonneg x y
  have b := mul_nonneg x z
  have c := mul_nonneg y z
  refine ⟨by nlinarith,?_⟩
  apply le_trans _ (pow_le_pow_left₀
    (show 0 ≤ 2*(s 0*s 1 + s 0*s 2 + s 1*s 2) by linarith)
    (by linarith only [h]) 2)
  nlinarith only [mul_nonneg a b,mul_nonneg a c,mul_nonneg b c]
end
end Wave.Witness
#print axioms Wave.Witness.singular_est

