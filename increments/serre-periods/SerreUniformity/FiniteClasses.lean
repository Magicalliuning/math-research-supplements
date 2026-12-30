import SerreUniformity.CMReduction

/-!
# Finitely many modular values at fixed negative discriminant

No primitivity hypothesis is needed, so a degree-prime neighbour can
be inserted without first computing its content.
-/

open UpperHalfPlane Modular
open scoped MatrixGroups
namespace SerreUniformity

theorem moved_equation {τ : ℍ} {a b c D : ℤ} (ha : 0 < a) (hD : D < 0)
    (hd : b ^ 2 - 4 * a * c = D)
    (hq : (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + c = 0) (g : SL(2, ℤ)) :
    ∃ A B C : ℤ, 0 < A ∧ B ^ 2 - 4 * A * C = D ∧
      (A : ℂ) * (↑(g • τ) : ℂ) ^ 2 + (B : ℂ) * (↑(g • τ) : ℂ) + C = 0 := by
  let w := g • τ
  let j := g⁻¹
  let u := j 0 0
  let v := j 0 1
  let r := j 1 0
  let s := j 1 1
  let A := a * u ^ 2 + b * u * r + c * r ^ 2
  let B := 2 * a * u * v + b * (u * s + v * r) + 2 * c * r * s
  let C := a * v ^ 2 + b * v * s + c * s ^ 2
  have hdet : u * s - v * r = 1 := by
    simpa only [Matrix.det_fin_two] using j.det_coe
  have hdisc : B ^ 2 - 4 * A * C = D := by
    calc
      _ = (u * s - v * r) ^ 2 * (b ^ 2 - 4 * a * c) := by unfold A B C; ring
      _ = D := by rw [hdet, hd]; ring
  have hA : 0 < A := by
    have he : 4 * a * A = (2 * a * u + b * r) ^ 2 + (-D) * r ^ 2 := by
      unfold A
      linear_combination -r ^ 2 * hd
    have hpos : 0 < -D := neg_pos.mpr hD
    have hn : 0 ≤ 4 * a * A := by rw [he]; positivity
    have hne : A ≠ 0 := by
      intro e
      rw [e] at hdisc
      nlinarith [sq_nonneg B]
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hn (by positivity)) hne.symm
  refine ⟨A, B, C, hA, hdisc, ?_⟩
  have hw : j • w = τ := by simp [j, w]
  have den : (r : ℂ) * (w : ℂ) + s ≠ 0 := by
    simpa [ModularGroup.denom_apply, r, s] using denom_ne_zero j w
  have val : ((u : ℂ) * (w : ℂ) + v) = (τ : ℂ) * ((r : ℂ) * w + s) := by
    apply (div_eq_iff den).mp
    have hww : (↑(j • w) : ℂ) = τ := congrArg UpperHalfPlane.coe hw
    rw [coe_specialLinearGroup_apply] at hww
    simpa [u, v, r, s] using hww
  change (A : ℂ) * (w : ℂ) ^ 2 + (B : ℂ) * (w : ℂ) + C = 0
  calc
    _ = (a : ℂ) * ((u : ℂ) * w + v) ^ 2 +
        (b : ℂ) * ((u : ℂ) * w + v) * ((r : ℂ) * w + s) +
        (c : ℂ) * ((r : ℂ) * w + s) ^ 2 := by unfold A B C; push_cast; ring
    _ = 0 := by
      rw [val]
      linear_combination ((r : ℂ) * w + s) ^ 2 * hq

theorem unique_quadratic_point {a b c c' : ℤ} (ha : 0 < a)
    (hd : b ^ 2 - 4 * a * c = b ^ 2 - 4 * a * c') {τ z : ℍ}
    (hτ : (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + c = 0)
    (hz : (a : ℂ) * (z : ℂ) ^ 2 + (b : ℂ) * (z : ℂ) + c' = 0) : τ = z := by
  have he : c = c' := mul_left_cancel₀ (by positivity : 4 * a ≠ 0) (by linarith)
  subst c'
  have hh : ((τ : ℂ) - z) * ((a : ℂ) * ((τ : ℂ) + z) + b) = 0 := by
    linear_combination hτ - hz
  apply UpperHalfPlane.ext
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp hh).resolve_right
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
    Complex.zero_im, zero_mul, add_zero, coe_im] at him
  exact (mul_pos (by exact_mod_cast ha : (0 : ℝ) < a) (add_pos τ.im_pos z.im_pos)).ne' him

theorem finite_values_of_discriminant (D : ℤ) (hD : D < 0) :
    ∃ S : Finset ℂ, ∀ (τ : ℍ) (a b c : ℤ), 0 < a → b ^ 2 - 4 * a * c = D →
      (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + c = 0 → jInvariant τ ∈ S := by
  classical
  let W (a b : ℤ) (z : ℍ) := ∃ c : ℤ, b ^ 2 - 4 * a * c = D ∧
    (a : ℂ) * (z : ℂ) ^ 2 + (b : ℂ) * (z : ℂ) + c = 0
  let f (q : ℤ × ℤ) : ℂ :=
    if h : ∃ z, W q.1 q.2 z then jInvariant h.choose else 0
  refine ⟨((Finset.Icc 1 (-D)) ×ˢ (Finset.Icc D (-D))).image f, ?_⟩
  intro τ a b c ha hd hq
  obtain ⟨g, hf⟩ := ModularGroup.exists_smul_mem_fd τ
  obtain ⟨A, B, C, hA, hdisc, he⟩ := moved_equation ha hD hd hq g
  obtain ⟨hb, hc⟩ := reduced_coefficients hf hA he
  have hBA := (sq_le_sq₀ (abs_nonneg B) hA.le).mpr hb
  rw [sq_abs] at hBA
  have hbound : A ≤ -D := by nlinarith [mul_le_mul_of_nonneg_left hc hA.le]
  have bb := abs_le.mp hb
  refine Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, hbound⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
  have ex : ∃ z, W A B z := ⟨g • τ, C, hdisc, he⟩
  change (if h : ∃ z, W A B z then jInvariant h.choose else 0) = jInvariant τ
  rw [dite_eq_left ex]
  obtain ⟨c', hd', he'⟩ := ex.choose_spec
  rw [unique_quadratic_point hA (hd'.trans hdisc.symm) he' he, jInvariant_smul]

#print axioms finite_values_of_discriminant
end SerreUniformity
