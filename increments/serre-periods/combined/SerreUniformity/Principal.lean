import SerreUniformity.CMReduction
import SerreUniformity.IntegralTable

/-!
# Rational singular moduli from two arithmetic inputs

An integral value at a reduced primitive form with one of the thirteen
discriminants is on the rational CM list. This implication uses the two
elliptic fixed points and eleven rounded real Fourier parameters.
-/

open UpperHalfPlane Modular ModularForm Real
open ModularGroup (S T)
open Function.Periodic (qParam)

namespace SerreUniformity

theorem at_i : jInvariant UpperHalfPlane.I = 1728 := by
  have hS : S • UpperHalfPlane.I = UpperHalfPlane.I := ModularGroup.stabilizer_I.mpr (by simp)
  have h := levelOne_smul E₆ S UpperHalfPlane.I
  rw [hS, ModularGroup.denom_S, coe_I] at h
  have hi : Complex.I ^ (6 : ℤ) = -1 := by
    rw [show (6 : ℤ) = ((2 * 3 : ℕ) : ℤ) by decide, zpow_natCast, pow_mul, Complex.I_sq]
    norm_num
  rw [hi] at h
  have hz : E₆ UpperHalfPlane.I = 0 := by linear_combination h / 2
  have rel := (weierstrassCurve UpperHalfPlane.I).c_relation
  rw [weierstrassCurve_Δ, weierstrassCurve_c₄, weierstrassCurve_c₆, hz, zero_pow (by decide),
    sub_zero] at rel
  rw [jInvariant, div_eq_iff (discriminant_ne_zero _)]
  exact rel.symm

theorem at_rho : jInvariant ρ = 0 := by
  have hf : (S * T) • ρ = ρ := ModularGroup.stabilizer_ρ.mpr (by simp)
  have h := levelOne_smul E₄ (S * T) ρ
  let g := S * T
  have den : denom g ρ = (ρ : ℂ) + 1 := by
    rw [ModularGroup.denom_apply, show g 1 0 = 1 by unfold g; decide +kernel,
      show g 1 1 = 1 by unfold g; decide +kernel]
    simp
  rw [hf] at h
  change E₄ ρ = denom g ρ ^ (4 : ℤ) * E₄ ρ at h
  rw [den] at h
  have hn : ((ρ : ℂ) + 1) ^ (4 : ℤ) ≠ 1 := by
    have p : ((ρ : ℂ) + 1) ^ 3 = -1 := by linear_combination ((ρ : ℂ) + 2) * ρ_sq
    rw [show (4 : ℤ) = ((3 + 1 : ℕ) : ℤ) by decide, zpow_natCast, pow_succ, p]
    intro he
    have him := congrArg Complex.im he
    simp only [neg_one_mul, Complex.neg_im, Complex.add_im, Complex.one_im, add_zero,
      neg_eq_zero] at him
    exact ρ.im_pos.ne' him
  have hz : E₄ ρ = 0 := by
    exact (mul_eq_zero.mp (show (((ρ : ℂ) + 1) ^ (4 : ℤ) - 1) * E₄ ρ = 0 by
      linear_combination -h)).resolve_left (sub_ne_zero.mpr hn)
  simp [jInvariant, hz]

theorem monic_coordinates {τ : ℍ} {b c : ℤ} {d : ℕ}
    (hq : (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0)
    (hd : b ^ 2 - 4 * c = -(d : ℤ)) :
    2 * τ.re = -(b : ℝ) ∧ 2 * τ.im = √(d : ℝ) := by
  have hre := congrArg Complex.re hq
  have him := congrArg Complex.im hq
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, sq, Complex.zero_re, Complex.zero_im,
    zero_mul, sub_zero, add_zero, coe_re, coe_im] at hre him
  have hk : (2 * τ.re + (b : ℝ)) * τ.im = 0 := by linarith
  have he := (mul_eq_zero.mp hk).resolve_right τ.im_pos.ne'
  have hd' : (b : ℝ) ^ 2 - 4 * c = -(d : ℝ) := by exact_mod_cast hd
  have hv : (2 * τ.im) ^ 2 = (d : ℝ) := by
    linear_combination -4 * hre + (b + 2 * τ.re) * he - hd'
  refine ⟨by linarith, ?_⟩
  rw [← hv, Real.sqrt_sq (by exact mul_nonneg (by norm_num) τ.im_pos.le)]

theorem monic_q {τ : ℍ} {b c : ℤ} {d : ℕ}
    (hb : |b| ≤ 1) (hd : b ^ 2 - 4 * c = -(d : ℤ))
    (hre : 2 * τ.re = -(b : ℝ)) (him : 2 * τ.im = √(d : ℝ)) :
    qParam 1 τ = signedQ d := by
  have eq : 2 * (τ : ℂ) = -(b : ℂ) + Complex.I * (√(d : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hre, him]
  have arg : 2 * (π : ℂ) * Complex.I * (τ : ℂ) =
      -(b : ℂ) * (π * Complex.I) + ((-(π * √(d : ℝ)) : ℝ) : ℂ) := by
    push_cast
    linear_combination (π * Complex.I) * eq + (π * (√(d : ℝ) : ℂ)) * Complex.I_mul_I
  simp only [qParam, Complex.ofReal_one, div_one, arg, Complex.exp_add, signedQ,
    Complex.ofReal_mul, Complex.ofReal_exp]
  congr 1
  have : b = -1 ∨ b = 0 ∨ b = 1 := by have := abs_le.mp hb; omega
  rcases this with rfl | rfl | rfl
  · have ho : d % 2 ≠ 0 := by norm_num at hd; omega
    simp [ho, Complex.exp_pi_mul_I]
  · have he : d % 2 = 0 := by norm_num at hd; omega
    simp [he]
  · have ho : d % 2 ≠ 0 := by norm_num at hd; omega
    simp [ho, Complex.exp_neg, Complex.exp_pi_mul_I]

theorem principal_list {τ : ℍ} {b c : ℤ} (hb : |b| ≤ 1)
    (hq : (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0)
    (hmem : b ^ 2 - 4 * c ∈ cmDiscriminants)
    {m : ℤ} (hm : jInvariant τ = (m : ℂ)) :
    (m : ℚ) ∈ cmJInvariants := by
  let d := (-(b ^ 2 - 4 * c)).toNat
  have hd : b ^ 2 - 4 * c = -(d : ℤ) ∧
      d ∈ ([3, 4, 7, 8, 11, 12, 16, 19, 27, 28, 43, 67, 163] : List ℕ) := by
    simp only [cmDiscriminants, Finset.mem_insert, Finset.mem_singleton] at hmem
    dsimp [d]
    rcases hmem with h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
  obtain ⟨hD, hl⟩ := hd
  obtain ⟨hr, hi⟩ := monic_coordinates hq hD
  rw [List.mem_cons, List.mem_cons] at hl
  rcases hl with h3 | h4 | hl
  · rw [h3] at hi hD
    have hw : b = -1 ∨ b = 1 := by
      have := abs_le.mp hb
      by_cases h : b = 0
      · rw [h] at hD; norm_num at hD; omega
      omega
    have hj : jInvariant τ = 0 := by
      rcases hw with rfl | rfl
      · have he : τ = T • ρ := by
          apply UpperHalfPlane.ext
          apply Complex.ext
          · rw [coe_re, coe_re, ModularGroup.re_T_smul]
            norm_num [ρ] at hr ⊢
            linarith
          · rw [coe_im, coe_im, ModularGroup.im_T_smul]
            norm_num [ρ] at hi ⊢
            linarith
        rw [he, jInvariant_smul, at_rho]
      · have he : τ = ρ := by
          apply UpperHalfPlane.ext
          apply Complex.ext
          · rw [coe_re, coe_re]
            norm_num [ρ] at hr ⊢
            linarith
          · rw [coe_im, coe_im]
            norm_num [ρ] at hi ⊢
            linarith
        rw [he, at_rho]
    have hzero : m = 0 := by exact_mod_cast hm.symm.trans hj
    rw [hzero]
    decide
  · rw [h4] at hi hD
    have hw : b = 0 := by
      have := abs_le.mp hb
      have hc : b = -1 ∨ b = 0 ∨ b = 1 := by omega
      rcases hc with rfl | rfl | rfl <;> norm_num at hD ⊢ <;> omega
    have he : τ = UpperHalfPlane.I := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · rw [coe_re, coe_I, Complex.I_re]
        rw [hw] at hr
        norm_num at hr
        linarith
      · rw [coe_im, coe_I, Complex.I_im]
        have h4' : √(4 : ℝ) = 2 := by norm_num
        norm_num [h4'] at hi
        linarith
    rw [he, at_i] at hm
    have hm' : m = 1728 := by exact_mod_cast hm.symm
    rw [hm']
    decide
  · have ht := integer_value_table hl (monic_q hb hD hr hi) hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- All thirteen discriminants at once, for an arbitrary reduced primitive equation. -/
theorem reduced_integral_value {τ : ℍ} {a b c : ℤ} (ha : 0 < a) (hb : |b| ≤ a) (hc : a ≤ c)
    (hp : Int.gcd a (Int.gcd b c) = 1)
    (hq : (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0)
    (hmem : b ^ 2 - 4 * a * c ∈ cmDiscriminants)
    {m : ℤ} (hm : jInvariant τ = (m : ℂ)) :
    (m : ℚ) ∈ cmJInvariants := by
  have hp' : Int.gcd a (Int.gcd |b| c) = 1 := by
    rcases le_total 0 b with h | h
    · rwa [abs_of_nonneg h]
    · simpa [Int.gcd, abs_of_nonpos h] using hp
  have ha1 : a = 1 := reduced_form_a_eq_one_of_mem_cmDiscriminants
    (b := |b|) hmem ha hc (by simpa using hb) (fun _ => abs_nonneg b)
    (by rw [sq_abs]) hp'
  subst a
  simp only [Int.cast_one, one_mul] at hq
  rw [mul_one] at hmem
  exact principal_list hb hq hmem hm

#print axioms reduced_integral_value
end SerreUniformity

namespace SerreUniformity

/-- The two remaining arithmetic implications can be verified independently.
The discriminant hypothesis concerns orders, including nonmaximal ones. -/
theorem classify_of_arithmetic
    (integral : ∀ (τ : ℍ) (a b c : ℤ), 0 < a →
      (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 →
      ∀ q : ℚ, jInvariant τ = (q : ℂ) → ∃ m : ℤ, (m : ℚ) = q)
    (disc : ∀ (τ : ℍ) (a b c : ℤ), 0 < a → |b| ≤ a → a ≤ c →
      Int.gcd a (Int.gcd b c) = 1 →
      (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 →
      b ^ 2 - 4 * a * c < 0 →
      ∀ m : ℤ, jInvariant τ = (m : ℂ) → b ^ 2 - 4 * a * c ∈ cmDiscriminants) :
    RationalSingularModuli := by
  intro τ a b c ha hb hc hp hq hd q hj
  obtain ⟨m, rfl⟩ := integral τ a b c ha hq q hj
  rw [Rat.cast_intCast] at hj
  exact reduced_integral_value ha hb hc hp hq (disc τ a b c ha hb hc hp hq hd m hj) hj

#print axioms classify_of_arithmetic
end SerreUniformity
