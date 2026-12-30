import Lib.Modular.Invariant

/-!
# From monic nonsquare quadratics to arbitrary imaginary quadratic points

A translation of a scaled CM point has nonsquare norm. Thus integrality
at every CM point follows from the nonsquare diagonal of the modular
polynomial together with integrality along the single branch z ↦ z/a.
-/

open UpperHalfPlane Modular
namespace SerreUniformity

/-- Find a translate whose norm, multiplied by four, is strictly between
consecutive squares. No hypothesis on the content is necessary. -/
theorem nonsquare_translate (b c : ℤ) (hd : b ^ 2 - 4 * c < 0) :
    ∃ (k : ℤ) (N : ℕ), 0 < N ∧ ¬ IsSquare N ∧
      (N : ℤ) = k ^ 2 + b * k + c := by
  let D := 4 * c - b ^ 2
  let k := |b| + D + 1
  let m := 2 * k + b
  let n := k ^ 2 + b * k + c
  have hD : 0 < D := by unfold D; omega
  have hDm : D < m := by
    unfold m k
    linarith [neg_le_abs b, abs_nonneg b]
  have h4 : 4 * n = m ^ 2 + D := by unfold n m D; ring
  have hn : 0 < n := by nlinarith [sq_nonneg m]
  have hn' : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.le
  refine ⟨k, n.toNat, by omega, ?_, hn'⟩
  rintro ⟨u, hu⟩
  have he : n = (u : ℤ) * u := by rw [← hn', hu, Nat.cast_mul]
  have hs : (2 * (u : ℤ)) ^ 2 = m ^ 2 + D := by rw [← h4, he]; ring
  rcases le_or_gt (2 * (u : ℤ)) m with h | h
  · nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 2 * (u : ℤ)) (by omega : 0 ≤ m) |>.mpr h]
  · have h' : m + 1 ≤ 2 * (u : ℤ) := by omega
    nlinarith [sq_le_sq₀ (by omega : 0 ≤ m + 1) (by positivity : 0 ≤ 2 * (u : ℤ)) |>.mpr h']

theorem monic_integrality_of_nonsquare
    (diagonal : ∀ (z : ℍ) (t : ℤ) (N : ℕ), 0 < N → ¬ IsSquare N →
      (z : ℂ) ^ 2 - t * (z : ℂ) + N = 0 → IsIntegral ℤ (jInvariant z))
    (τ : ℍ) (b c : ℤ) (hd : b ^ 2 - 4 * c < 0)
    (hq : (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + c = 0) :
    IsIntegral ℤ (jInvariant τ) := by
  obtain ⟨k, N, hp, hs, hN⟩ := nonsquare_translate b c hd
  let g := ModularGroup.T ^ (-k)
  rw [← jInvariant_smul g τ]
  apply diagonal _ (-(2 * k + b)) N hp hs
  have hn : (N : ℂ) = (k : ℂ) ^ 2 + (b : ℂ) * k + c := by exact_mod_cast hN
  rw [hn, show (↑(g • τ) : ℂ) = τ + ((-k : ℤ) : ℂ) from ModularGroup.coe_T_zpow_smul_eq τ]
  push_cast
  linear_combination hq

theorem integral_at_quadratic
    (diagonal : ∀ (z : ℍ) (t : ℤ) (N : ℕ), 0 < N → ¬ IsSquare N →
      (z : ℂ) ^ 2 - t * (z : ℂ) + N = 0 → IsIntegral ℤ (jInvariant z))
    (descend : ∀ (z : ℍ) (n : ℕ), 0 < n → IsIntegral ℤ (jInvariant z) →
      IsIntegral ℤ (jInvariant (ofComplex ((z : ℂ) / n))))
    (τ : ℍ) (a b c : ℤ) (ha : 0 < a)
    (hq : (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + c = 0)
    (hd : b ^ 2 - 4 * a * c < 0) : IsIntegral ℤ (jInvariant τ) := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  let z : ℍ := ⟨(a : ℂ) * τ, by simpa [Complex.mul_im] using mul_pos haR τ.im_pos⟩
  have hz : IsIntegral ℤ (jInvariant z) := by
    apply monic_integrality_of_nonsquare diagonal z b (a * c) (by rw [← mul_assoc]; exact hd)
    change ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0
    push_cast
    linear_combination (a : ℂ) * hq
  have he : (z : ℂ) / (a.toNat : ℂ) = τ := by
    have hc : (a.toNat : ℂ) = (a : ℂ) := by exact_mod_cast Int.toNat_of_nonneg ha.le
    rw [hc]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast ha.ne')
  have h := descend z a.toNat (by omega) hz
  rw [he, ofComplex_apply] at h
  exact h

#print axioms integral_at_quadratic
end SerreUniformity

open Polynomial
open scoped Polynomial.Bivariate
namespace SerreUniformity

/-- Only one branch of the modular equation, and its diagonal leading
coefficient, are needed. The two-variable polynomial is monic in Y. -/
def DivisionEquations : Prop :=
  ∀ n : ℕ, 0 < n → ∃ P : ℤ[X][Y], P.Monic ∧
    (¬ IsSquare n → IsUnit (P.eval (X : ℤ[X])).leadingCoeff) ∧
    ∀ z : ℍ, P.eval₂ (aeval (jInvariant z)).toRingHom
      (jInvariant (ofComplex ((z : ℂ) / n))) = 0

theorem integral_specialization {x y : ℂ} (hx : IsIntegral ℤ x)
    (P : ℤ[X][Y]) (hm : P.Monic) (hr : P.eval₂ (aeval x).toRingHom y = 0) :
    IsIntegral ℤ y := by
  let A := integralClosure ℤ ℂ
  let u : A := ⟨x, hx⟩
  have h : IsIntegral A y := by
    refine ⟨P.map (aeval u).toRingHom, hm.map _, ?_⟩
    rw [eval₂_map]
    have he : (algebraMap A ℂ).comp (aeval u : ℤ[X] →ₐ[ℤ] A).toRingHom = (aeval x).toRingHom := by
      ext <;> simp [u, A]
    rw [he]
    exact hr
  exact isIntegral_trans y h

theorem integral_self {x : ℂ} (P : ℤ[X][Y]) (hu : IsUnit (P.eval (X : ℤ[X])).leadingCoeff)
    (hr : P.eval₂ (aeval x).toRingHom x = 0) : IsIntegral ℤ x := by
  have h : aeval x (P.eval (X : ℤ[X])) = 0 := by
    change (aeval x).toRingHom (P.eval (X : ℤ[X])) = 0
    rw [← eval₂_at_apply, show (aeval x).toRingHom X = x by simp]
    exact hr
  obtain ⟨u, he⟩ := hu
  refine ⟨C (↑u⁻¹ : ℤ) * P.eval X, monic_C_mul_of_mul_leadingCoeff_eq_one ?_, ?_⟩
  · rw [← he]; simp
  · rw [← aeval_def, map_mul, h, mul_zero]

theorem integral_of_division_equations (h : DivisionEquations)
    (τ : ℍ) (a b c : ℤ) (ha : 0 < a)
    (hq : (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + c = 0)
    (hd : b ^ 2 - 4 * a * c < 0) : IsIntegral ℤ (jInvariant τ) := by
  refine integral_at_quadratic ?_ ?_ τ a b c ha hq hd
  · intro z t N hN hns hz
    obtain ⟨P, _, hu, hr⟩ := h N hN
    have he : ofComplex ((z : ℂ) / N) =
        ModularGroup.S • (ModularGroup.T ^ (-t) • z) := by
      apply UpperHalfPlane.ext
      rw [modular_S_smul]
      change (ofComplex ((z : ℂ) / N) : ℂ) =
        (-((ModularGroup.T ^ (-t) • z : ℍ) : ℂ))⁻¹
      rw [ModularGroup.coe_T_zpow_smul_eq]
      have hpos : 0 < ((z : ℂ) / N).im := by
        rw [Complex.div_natCast_im]
        exact div_pos z.im_pos (by exact_mod_cast hN)
      rw [ofComplex_apply_of_im_pos hpos]
      apply eq_inv_of_mul_eq_one_left
      have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [div_mul_eq_mul_div, div_eq_iff hN', one_mul]
      push_cast
      linear_combination -hz
    apply integral_self P (hu hns)
    have hs := hr z
    rwa [he, jInvariant_smul, jInvariant_smul] at hs
  · intro z n hn hz
    obtain ⟨P, hm, _, hr⟩ := h n hn
    exact integral_specialization hz P hm (hr z)

theorem integer_of_rational_quadratic (h : DivisionEquations)
    (τ : ℍ) (a b c : ℤ) (ha : 0 < a)
    (hq : (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + c = 0)
    (hd : b ^ 2 - 4 * a * c < 0) (q : ℚ) (hj : jInvariant τ = (q : ℂ)) :
    ∃ m : ℤ, (m : ℚ) = q := by
  have hint := integral_of_division_equations h τ a b c ha hq hd
  rw [hj] at hint
  have hq' : IsIntegral ℤ q := isIntegral_ratCast_iff.mp hint
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq'
  exact ⟨m, hm⟩

#print axioms integer_of_rational_quadratic
end SerreUniformity
