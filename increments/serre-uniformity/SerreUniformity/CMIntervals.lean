import SerreUniformity.FixedPoint

/-!
# Eleven certified real approximations for the rational CM table

The target is a rational function of the signed exponential parameter.
Relating it to the modular j-function also requires a separate truncation estimate.
-/

open Real Finset
namespace SerreUniformity

#print axioms pi_scaled_bounds
#print axioms hornerLo_le_taylor
#print axioms taylor_le_hornerHi
#print axioms sqStepLo_le
#print axioms le_sqStepHi

/-- Enclose exp(π√d) by evaluating exp at 1/4096 of the argument,
then performing twelve outward-rounded squarings. -/
theorem cm_exp_bounds {d sqLo sqHi : ℕ}
    (hsqLo : sqLo * sqLo ≤ d * certScale * certScale)
    (hsqHi : d * certScale * certScale ≤ sqHi * sqHi)
    (hyHi_le : 2 * ((piHi24 * sqHi + certScale * 4096 - 1) / (certScale * 4096)) ≤ certScale) :
    let S := certScale
    let yLo := (piLo24 * sqLo) / (S * 4096)
    let yHi := (piHi24 * sqHi + S * 4096 - 1) / (S * 4096)
    let X := Real.exp (π * √(d : ℝ))
    (sqStepLo S 12 (hornerLo S yLo) : ℝ) / S ≤ X ∧
      X ≤ (sqStepHi S 12 (hornerHi S yHi) : ℝ) / S := by
  intro S yLo yHi X
  have hS : 0 < S := by unfold S certScale; positivity
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set e0Lo := hornerLo S yLo
  set e0Hi := hornerHi S yHi
  set exLo := sqStepLo S 12 e0Lo
  set exHi := sqStepHi S 12 e0Hi
  -- 1. `√d ∈ [sqLo / S, sqHi / S]`.
  have hsqrt_lo : (sqLo : ℝ) / S ≤ √(d : ℝ) := by
    rw [div_le_iff₀ hSR, ← Real.sqrt_sq hSR.le, ← Real.sqrt_mul (by positivity)]
    refine (Real.le_sqrt (by positivity) (by positivity)).2 ?_
    have : ((sqLo * sqLo : ℕ) : ℝ) ≤ ((d * S * S : ℕ) : ℝ) := by exact_mod_cast hsqLo
    push_cast at this; nlinarith
  have hsqrt_hi : √(d : ℝ) ≤ (sqHi : ℝ) / S := by
    rw [le_div_iff₀ hSR, ← Real.sqrt_sq hSR.le, ← Real.sqrt_mul (by positivity)]
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have : ((d * S * S : ℕ) : ℝ) ≤ ((sqHi * sqHi : ℕ) : ℝ) := by exact_mod_cast hsqHi
    push_cast at this; nlinarith
  -- 2. `y = π √d / 4096 ∈ [yLo / S, yHi / S]`.
  set y : ℝ := π * √(d : ℝ) / 4096
  have hpi := pi_scaled_bounds
  have hy_lo : (yLo : ℝ) / S ≤ y := by
    have hfl := div_floor_le_real (a := piLo24 * sqLo) (b := S * 4096) (by positivity)
    have h1 : (yLo : ℝ) / S ≤ ((piLo24 : ℝ) / S) * ((sqLo : ℝ) / S) / 4096 := by
      have hdiv := div_le_div_of_nonneg_right hfl hSR.le
      push_cast at hdiv
      calc (yLo : ℝ) / S ≤ ((piLo24 : ℝ) * (sqLo : ℝ) / ((S : ℝ) * 4096)) / (S : ℝ) := hdiv
        _ = ((piLo24 : ℝ) / S) * ((sqLo : ℝ) / S) / 4096 := by ring
    have h2 : ((piLo24 : ℝ) / S) * ((sqLo : ℝ) / S) ≤ π * √(d : ℝ) :=
      mul_le_mul hpi.1 hsqrt_lo (by positivity) Real.pi_pos.le
    dsimp [y]; linarith
  have hy_hi : y ≤ (yHi : ℝ) / S := by
    have hce := real_le_div_ceil (a := piHi24 * sqHi) (b := S * 4096) (by positivity)
    have h1 : ((piHi24 : ℝ) / S) * ((sqHi : ℝ) / S) / 4096 ≤ (yHi : ℝ) / S := by
      have hdiv := div_le_div_of_nonneg_right hce hSR.le
      push_cast at hdiv
      calc ((piHi24 : ℝ) / S) * ((sqHi : ℝ) / S) / 4096
          = ((piHi24 : ℝ) * (sqHi : ℝ) / ((S : ℝ) * 4096)) / (S : ℝ) := by ring
        _ ≤ (yHi : ℝ) / S := hdiv
    have h2 : π * √(d : ℝ) ≤ ((piHi24 : ℝ) / S) * ((sqHi : ℝ) / S) :=
      mul_le_mul hpi.2 hsqrt_hi (Real.sqrt_nonneg _) (by positivity)
    dsimp [y]; linarith
  have hyHi_half : (yHi : ℝ) / S ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hSR (by norm_num)]
    have : ((2 * yHi : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hyHi_le
    push_cast at this; linarith
  -- 3. `exp y ∈ [e0Lo / S, e0Hi / S]` and `X = exp (π √d) ∈ [exLo / S, exHi / S]`.
  have he0_lo : (e0Lo : ℝ) / S ≤ Real.exp y := by
    have h1 := hornerLo_le_taylor (y := yLo) hS
    have h2 := (exp_taylor10_bounds (y := (yLo : ℝ) / S) (by positivity) (by exact hy_lo.trans (hy_hi.trans hyHi_half))).1
    exact h1.trans (h2.trans (Real.exp_le_exp.2 hy_lo))
  have he0_hi : Real.exp y ≤ (e0Hi : ℝ) / S := by
    have h1 := (exp_taylor10_bounds (y := (yHi : ℝ) / S) (by positivity) hyHi_half).2
    have h2 := taylor_le_hornerHi (y := yHi) hS
    exact (Real.exp_le_exp.2 hy_hi).trans (h1.trans h2)
  have hX_pow : Real.exp y ^ (2 ^ 12) = X := by
    rw [← Real.exp_nat_mul]; dsimp [y, X]; congr 1; norm_num; ring
  have hX_lo : (exLo : ℝ) / S ≤ X := hX_pow ▸ sqStepLo_le hS 12 (Real.exp y) e0Lo he0_lo
  have hX_hi : X ≤ (exHi : ℝ) / S := hX_pow ▸ le_sqStepHi hS 12 (Real.exp y) e0Hi (Real.exp_pos _).le he0_hi
  exact ⟨hX_lo, hX_hi⟩

/-- A reciprocal enclosure using only positive divisors. -/
theorem reciprocal_bounds {S exLo exHi : ℕ} {X : ℝ} (hS : 0 < S)
    (hexLo_big : 4000 * S ≤ exLo)
    (hX_lo : (exLo : ℝ) / S ≤ X) (hX_hi : X ≤ (exHi : ℝ) / S) :
    0 < X⁻¹ ∧ X⁻¹ ≤ 1 / 4000 ∧
      (((S * S) / exHi : ℕ) : ℝ) / S ≤ X⁻¹ ∧
      X⁻¹ ≤ (((S * S + exLo - 1) / exLo : ℕ) : ℝ) / S := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hexLo_pos : 0 < exLo := lt_of_lt_of_le (by positivity : 0 < 4000 * S) hexLo_big
  have hexLoR : (0 : ℝ) < (exLo : ℝ) := by exact_mod_cast hexLo_pos
  have hX : 0 < X := (div_pos hexLoR hSR).trans_le hX_lo
  have hexHiR := (div_pos_iff_of_pos_right hSR).mp (hX.trans_le hX_hi)
  have hexHi_pos : 0 < exHi := by exact_mod_cast hexHiR
  let u := X⁻¹
  let uLo := S * S / exHi
  let uHi := (S * S + exLo - 1) / exLo
  have hu_inv : u = X⁻¹ := rfl
  have hu_le_4000 : u ≤ 1 / 4000 := by
    rw [hu_inv, inv_eq_one_div, div_le_div_iff₀ hX (by norm_num), one_mul, one_mul]
    have h1 : (4000 : ℝ) ≤ (exLo : ℝ) / S := by
      rw [le_div_iff₀ hSR]
      have : ((4000 * S : ℕ) : ℝ) ≤ (exLo : ℝ) := by exact_mod_cast hexLo_big
      push_cast at this; linarith
    exact h1.trans hX_lo
  have hu_lo : (uLo : ℝ) / S ≤ u := by
    have hfl := div_floor_le_real (a := S * S) (b := exHi) hexHi_pos
    have h1 : (uLo : ℝ) / S ≤ (S : ℝ) / (exHi : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hfl hSR.le
      push_cast at hdiv
      calc (uLo : ℝ) / S ≤ ((S : ℝ) * (S : ℝ) / (exHi : ℝ)) / (S : ℝ) := hdiv
        _ = (S : ℝ) / (exHi : ℝ) := by field_simp [hSR.ne']
    have h2 : (S : ℝ) / (exHi : ℝ) ≤ u := by
      rw [hu_inv, inv_eq_one_div, div_le_div_iff₀ hexHiR hX, one_mul]
      have := (le_div_iff₀ hSR).1 hX_hi
      linarith
    exact h1.trans h2
  have hu_hi : u ≤ (uHi : ℝ) / S := by
    have hce := real_le_div_ceil (a := S * S) (b := exLo) hexLo_pos
    have h1 : (S : ℝ) / (exLo : ℝ) ≤ (uHi : ℝ) / S := by
      have hdiv := div_le_div_of_nonneg_right hce hSR.le
      push_cast at hdiv
      calc (S : ℝ) / (exLo : ℝ) = ((S : ℝ) * (S : ℝ) / (exLo : ℝ)) / (S : ℝ) := by field_simp [hSR.ne']
        _ ≤ (uHi : ℝ) / S := hdiv
    have h2 : u ≤ (S : ℝ) / (exLo : ℝ) := by
      rw [hu_inv, inv_eq_one_div, div_le_div_iff₀ hX hexLoR, one_mul]
      have := (div_le_iff₀ hSR).1 hX_lo
      linarith
    exact h2.trans h1
  exact ⟨inv_pos.mpr hX, hu_le_4000, hu_lo, hu_hi⟩

/-- Enclose both signed polynomials, including every truncated subtraction. -/
theorem cm_factor_bounds {S uLo uHi : ℕ} {u : ℝ}
    (hS : 0 < S) (hu_pos : 0 < u)
    (hu_lo : (uLo : ℝ) / S ≤ u) (hu_hi : u ≤ (uHi : ℝ) / S)
    (hu240 : 240 * uHi < S)
    (hub_pos : uHi + (uHi * uHi + S - 1) / S < S)
    (isEven : Bool) :
  let r : ℝ := (if isEven then 1 else -1) * u
  let A := 1 + 240 * r + 2160 * r ^ 2
  let B := 1 - r - r ^ 2
  let aLo := if isEven then S + 240 * uLo + (2160 * uLo * uLo) / S
             else S - 240 * uHi + (2160 * uLo * uLo) / S
  let aHi := if isEven then S + 240 * uHi + (2160 * uHi * uHi + S - 1) / S
             else S - 240 * uLo + (2160 * uHi * uHi + S - 1) / S
  let bLo := if isEven then S - uHi - (uHi * uHi + S - 1) / S
             else S + uLo - (uHi * uHi + S - 1) / S
  let bHi := if isEven then S - uLo - (uLo * uLo) / S
             else S + uHi - (uLo * uLo) / S
  (aLo : ℝ) / S ≤ A ∧ A ≤ (aHi : ℝ) / S ∧ (bLo : ℝ) / S ≤ B ∧ B ≤ (bHi : ℝ) / S := by
  intro r A B aLo aHi bLo bHi
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have huLo_le_uHi : uLo ≤ uHi := by
    have hle : (uLo : ℝ) / S ≤ (uHi : ℝ) / S := hu_lo.trans hu_hi
    have : (uLo : ℝ) ≤ (uHi : ℝ) := (div_le_div_iff_of_pos_right hSR).1 hle
    exact_mod_cast this
  have hAB : (aLo : ℝ) / S ≤ A ∧ A ≤ (aHi : ℝ) / S ∧ (bLo : ℝ) / S ≤ B ∧ B ≤ (bHi : ℝ) / S := by
    have hfl_2160 := div_floor_le_real (a := 2160 * uLo * uLo) hS
    have hce_2160 := real_le_div_ceil (a := 2160 * uHi * uHi) hS
    have hu2_lo : ((uLo * uLo / S : ℕ) : ℝ) / S ≤ u ^ 2 := by
      rw [sq]; exact mulLo_le hS hu_lo hu_lo
    have hu2_hi : u ^ 2 ≤ (((uHi * uHi + S - 1) / S : ℕ) : ℝ) / S := by
      rw [sq]; exact le_mulHi hS hu_pos.le hu_hi hu_pos.le hu_hi
    have h2160_lo : ((2160 * uLo * uLo / S : ℕ) : ℝ) / S ≤ 2160 * u ^ 2 := by
      have h1 : ((2160 * uLo * uLo / S : ℕ) : ℝ) / S ≤ 2160 * ((uLo : ℝ) / S) ^ 2 := by
        have hdiv := div_le_div_of_nonneg_right hfl_2160 hSR.le
        push_cast at hdiv
        calc ((2160 * uLo * uLo / S : ℕ) : ℝ) / S
            ≤ (2160 * (uLo : ℝ) * (uLo : ℝ) / (S : ℝ)) / (S : ℝ) := hdiv
          _ = 2160 * ((uLo : ℝ) / S) ^ 2 := by ring
      exact h1.trans (by gcongr)
    have h2160_hi : 2160 * u ^ 2 ≤ (((2160 * uHi * uHi + S - 1) / S : ℕ) : ℝ) / S := by
      have h1 : 2160 * ((uHi : ℝ) / S) ^ 2 ≤ (((2160 * uHi * uHi + S - 1) / S : ℕ) : ℝ) / S := by
        have hdiv := div_le_div_of_nonneg_right hce_2160 hSR.le
        push_cast at hdiv
        calc 2160 * ((uHi : ℝ) / S) ^ 2
            = (2160 * (uHi : ℝ) * (uHi : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
          _ ≤ (((2160 * uHi * uHi + S - 1) / S : ℕ) : ℝ) / S := hdiv
      exact (by gcongr : 2160 * u ^ 2 ≤ 2160 * ((uHi : ℝ) / S) ^ 2).trans h1
    cases isEven
    · -- Odd `D`: `r = -u`.
      have hr_eq : r = -u := by simp [r]
      have hA_eq : A = 1 - 240 * u + 2160 * u ^ 2 := by dsimp [A]; rw [hr_eq]; ring
      have hB_eq : B = 1 + u - u ^ 2 := by dsimp [B]; rw [hr_eq]; ring
      have hsub_aLo : 240 * uHi ≤ S := by omega
      have hsub_aHi : 240 * uLo ≤ S := by omega
      have hsub_bLo : (uHi * uHi + S - 1) / S ≤ S + uLo := by omega
      have hsub_bHi : (uLo * uLo) / S ≤ S + uHi := by
        have : (uLo * uLo) / S ≤ (uHi * uHi + S - 1) / S := by
          apply Nat.div_le_div_right
          have := Nat.mul_le_mul huLo_le_uHi huLo_le_uHi
          omega
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [aLo]
        rw [Nat.cast_add, Nat.cast_sub hsub_aLo, Nat.cast_mul, Nat.cast_ofNat, add_div, sub_div,
          div_self hSR.ne', mul_div_assoc, hA_eq]; linarith only [hu_lo, hu_hi, hu2_lo, hu2_hi, h2160_lo, h2160_hi]
      · dsimp [aHi]
        rw [Nat.cast_add, Nat.cast_sub hsub_aHi, Nat.cast_mul, Nat.cast_ofNat, add_div, sub_div,
          div_self hSR.ne', mul_div_assoc, hA_eq]; linarith only [hu_lo, hu_hi, hu2_lo, hu2_hi, h2160_lo, h2160_hi]
      · dsimp [bLo]
        rw [Nat.cast_sub hsub_bLo, Nat.cast_add, sub_div, add_div, div_self hSR.ne', hB_eq]; linarith only [hu_lo, hu_hi, hu2_lo, hu2_hi, h2160_lo, h2160_hi]
      · dsimp [bHi]
        rw [Nat.cast_sub hsub_bHi, Nat.cast_add, sub_div, add_div, div_self hSR.ne', hB_eq]; linarith only [hu_lo, hu_hi, hu2_lo, hu2_hi, h2160_lo, h2160_hi]
    · -- Even `D`: `r = u`.
      have hr_eq : r = u := by simp [r]
      have hA_eq : A = 1 + 240 * u + 2160 * u ^ 2 := by dsimp [A]; rw [hr_eq]
      have hB_eq : B = 1 - u - u ^ 2 := by dsimp [B]; rw [hr_eq]
      have hsub_bLo1 : uHi ≤ S := by omega
      have hsub_bLo2 : (uHi * uHi + S - 1) / S ≤ S - uHi := by omega
      have hsub_bHi1 : uLo ≤ S := by omega
      have hsub_bHi2 : (uLo * uLo) / S ≤ S - uLo := by
        have : (uLo * uLo) / S ≤ (uHi * uHi + S - 1) / S := by
          apply Nat.div_le_div_right
          have := Nat.mul_le_mul huLo_le_uHi huLo_le_uHi
          omega
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [aLo]
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, add_div,
          div_self hSR.ne', mul_div_assoc, hA_eq]; linarith only [hu_lo, hu_hi, hu2_lo, hu2_hi, h2160_lo, h2160_hi]
      · dsimp [aHi]
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div, add_div,
          div_self hSR.ne', mul_div_assoc, hA_eq]; linarith only [hu_lo, hu_hi, hu2_lo, hu2_hi, h2160_lo, h2160_hi]
      · dsimp [bLo]
        rw [Nat.cast_sub hsub_bLo2, Nat.cast_sub hsub_bLo1, sub_div, sub_div, div_self hSR.ne', hB_eq]; linarith only [hu_lo, hu_hi, hu2_lo, hu2_hi, h2160_lo, h2160_hi]
      · dsimp [bHi]
        rw [Nat.cast_sub hsub_bHi2, Nat.cast_sub hsub_bHi1, sub_div, sub_div, div_self hSR.ne', hB_eq]; linarith only [hu_lo, hu_hi, hu2_lo, hu2_hi, h2160_lo, h2160_hi]
  exact hAB

/-- Outward-rounded powers of the two factors. -/
theorem cm_power_bounds {S aLo aHi bLo bHi : ℕ} {A B : ℝ}
    (hS : 0 < S)
    (hAB : (aLo : ℝ) / S ≤ A ∧ A ≤ (aHi : ℝ) / S ∧
      (bLo : ℝ) / S ≤ B ∧ B ≤ (bHi : ℝ) / S) :
  let a3Lo := mulLo S (mulLo S aLo aLo) aLo
  let a3Hi := mulHi S (mulHi S aHi aHi) aHi
  let b24Lo := sqStepLo S 3 (mulLo S (mulLo S bLo bLo) bLo)
  let b24Hi := sqStepHi S 3 (mulHi S (mulHi S bHi bHi) bHi)
  (a3Lo : ℝ) / S ≤ A ^ 3 ∧ A ^ 3 ≤ (a3Hi : ℝ) / S ∧
    (b24Lo : ℝ) / S ≤ B ^ 24 ∧ B ^ 24 ≤ (b24Hi : ℝ) / S := by
  intro a3Lo a3Hi b24Lo b24Hi
  have hA_nonneg : 0 ≤ A := le_trans (by positivity) hAB.1
  have hB_nonneg : 0 ≤ B := le_trans (by positivity) hAB.2.2.1
  have hA3_lo : (a3Lo : ℝ) / S ≤ A ^ 3 := by
    rw [show A ^ 3 = (A * A) * A by ring]
    exact mulLo_le hS (mulLo_le hS hAB.1 hAB.1) hAB.1
  have hA3_hi : A ^ 3 ≤ (a3Hi : ℝ) / S := by
    rw [show A ^ 3 = (A * A) * A by ring]
    exact le_mulHi hS (mul_nonneg hA_nonneg hA_nonneg) (le_mulHi hS hA_nonneg hAB.2.1 hA_nonneg hAB.2.1) hA_nonneg hAB.2.1
  have hB3_lo : (mulLo S (mulLo S bLo bLo) bLo : ℝ) / S ≤ B ^ 3 := by
    rw [show B ^ 3 = (B * B) * B by ring]
    exact mulLo_le hS (mulLo_le hS hAB.2.2.1 hAB.2.2.1) hAB.2.2.1
  have hB3_hi : B ^ 3 ≤ (mulHi S (mulHi S bHi bHi) bHi : ℝ) / S := by
    rw [show B ^ 3 = (B * B) * B by ring]
    exact le_mulHi hS (mul_nonneg hB_nonneg hB_nonneg)
      (le_mulHi hS hB_nonneg hAB.2.2.2 hB_nonneg hAB.2.2.2) hB_nonneg hAB.2.2.2
  have hB24_lo : (b24Lo : ℝ) / S ≤ B ^ 24 := by
    rw [show B ^ 24 = (B ^ 3) ^ (2 ^ 3) by ring]
    exact sqStepLo_le hS 3 (B ^ 3) _ hB3_lo
  have hB24_hi : B ^ 24 ≤ (b24Hi : ℝ) / S := by
    rw [show B ^ 24 = (B ^ 3) ^ (2 ^ 3) by ring]
    exact le_sqStepHi hS 3 (B ^ 3) _ (pow_nonneg hB_nonneg 3) hB3_hi
  exact ⟨hA3_lo, hA3_hi, hB24_lo, hB24_hi⟩

/-- Convert the integer cross-products in the verifier to bounds on the quotient. -/
theorem cm_quotient_bounds {S exLo exHi a3Lo a3Hi b24Lo b24Hi Jabs : ℕ} {X A B : ℝ}
    (hS : 0 < S) (hX : 0 < X)
    (hX_lo : (exLo : ℝ) / S ≤ X) (hX_hi : X ≤ (exHi : ℝ) / S)
    (hpow : (a3Lo : ℝ) / S ≤ A ^ 3 ∧ A ^ 3 ≤ (a3Hi : ℝ) / S ∧
      (b24Lo : ℝ) / S ≤ B ^ 24 ∧ B ^ 24 ≤ (b24Hi : ℝ) / S)
    (hb24Lo_pos : 0 < b24Lo) (hJ4 : 4 ≤ 10 * Jabs)
    (hlo_ok : (10 * Jabs - 4) * S * b24Hi ≤ 10 * exLo * a3Lo)
    (hhi_ok : 10 * exHi * a3Hi ≤ (10 * Jabs + 4) * S * b24Lo) :
    |X * A ^ 3 / B ^ 24 - (Jabs : ℝ)| ≤ 4 / 10 := by
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨hA3_lo, hA3_hi, hB24_lo, hB24_hi⟩ := hpow
  have hA3_nonneg := le_trans (by positivity : (0 : ℝ) ≤ (a3Lo : ℝ) / S) hA3_lo
  have hb24Lo_posR : (0 : ℝ) < (b24Lo : ℝ) := by exact_mod_cast hb24Lo_pos
  have hB24_pos : 0 < B ^ 24 := lt_of_lt_of_le (div_pos hb24Lo_posR hSR) hB24_lo
  have hb24Hi_posR : (0 : ℝ) < (b24Hi : ℝ) := by
    have := lt_of_lt_of_le hB24_pos hB24_hi
    have := (div_pos_iff_of_pos_right hSR).1 this
    exact this
  have hXA3_lo : ((exLo : ℝ) / S) * ((a3Lo : ℝ) / S) ≤ X * A ^ 3 :=
    mul_le_mul hX_lo hA3_lo (by positivity) hX.le
  have hXA3_hi : X * A ^ 3 ≤ ((exHi : ℝ) / S) * ((a3Hi : ℝ) / S) :=
    mul_le_mul hX_hi hA3_hi hA3_nonneg (by positivity)
  have hlo_real : (Jabs : ℝ) - 4 / 10 ≤ X * A ^ 3 / B ^ 24 := by
    have h1 : (((10 * Jabs - 4) * S * b24Hi : ℕ) : ℝ) ≤ ((10 * exLo * a3Lo : ℕ) : ℝ) := by
      exact_mod_cast hlo_ok
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hJ4, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h1
    have h2 : (Jabs : ℝ) - 4 / 10 ≤ (((exLo : ℝ) / S) * ((a3Lo : ℝ) / S)) / ((b24Hi : ℝ) / S) := by
      rw [le_div_iff₀ (div_pos hb24Hi_posR hSR)]
      field_simp [hSR.ne']
      linarith only [h1]
    exact h2.trans (div_le_div₀ (by positivity) hXA3_lo hB24_pos hB24_hi)
  have hhi_real : X * A ^ 3 / B ^ 24 ≤ (Jabs : ℝ) + 4 / 10 := by
    have h1 : ((10 * exHi * a3Hi : ℕ) : ℝ) ≤ (((10 * Jabs + 4) * S * b24Lo : ℕ) : ℝ) := by
      exact_mod_cast hhi_ok
    push_cast at h1
    have h2 : (((exHi : ℝ) / S) * ((a3Hi : ℝ) / S)) / ((b24Lo : ℝ) / S) ≤ (Jabs : ℝ) + 4 / 10 := by
      rw [div_le_iff₀ (div_pos hb24Lo_posR hSR)]
      field_simp [hSR.ne']
      linarith only [h1]
    exact (div_le_div₀ (by positivity) hXA3_hi (div_pos hb24Lo_posR hSR) hB24_lo).trans h2
  rw [abs_le]
  constructor <;> linarith only [hlo_real, hhi_real]

/-- Pure-`Nat` certificate checker for one analytic CM discriminant `d = |D|`. -/
def checkCMCert (d : ℕ) (isEven : Bool) (Jabs sqLo sqHi : ℕ) : Bool :=
  let S := certScale
  let yLo := (piLo24 * sqLo) / (S * 4096)
  let yHi := (piHi24 * sqHi + S * 4096 - 1) / (S * 4096)
  let e0Lo := hornerLo S yLo
  let e0Hi := hornerHi S yHi
  let exLo := sqStepLo S 12 e0Lo
  let exHi := sqStepHi S 12 e0Hi
  let uLo := (S * S) / exHi
  let uHi := (S * S + exLo - 1) / exLo
  let aLo := if isEven then S + 240 * uLo + (2160 * uLo * uLo) / S
             else S - 240 * uHi + (2160 * uLo * uLo) / S
  let aHi := if isEven then S + 240 * uHi + (2160 * uHi * uHi + S - 1) / S
             else S - 240 * uLo + (2160 * uHi * uHi + S - 1) / S
  let bLo := if isEven then S - uHi - (uHi * uHi + S - 1) / S
             else S + uLo - (uHi * uHi + S - 1) / S
  let bHi := if isEven then S - uLo - (uLo * uLo) / S
             else S + uHi - (uLo * uLo) / S
  let a3Lo := mulLo S (mulLo S aLo aLo) aLo
  let a3Hi := mulHi S (mulHi S aHi aHi) aHi
  let b24Lo := sqStepLo S 3 (mulLo S (mulLo S bLo bLo) bLo)
  let b24Hi := sqStepHi S 3 (mulHi S (mulHi S bHi bHi) bHi)
  decide (sqLo * sqLo ≤ d * S * S) &&
  decide (d * S * S ≤ sqHi * sqHi) &&
  decide (2 * yHi ≤ S) &&
  decide (4000 * S ≤ exLo) &&
  decide (240 * uHi < S) &&
  decide (uHi + (uHi * uHi + S - 1) / S < S) &&
  decide (0 < b24Lo) &&
  decide (4 ≤ 10 * Jabs) &&
  decide ((10 * Jabs - 4) * S * b24Hi ≤ 10 * exLo * a3Lo) &&
  decide (10 * exHi * a3Hi ≤ (10 * Jabs + 4) * S * b24Lo)

/-- All 11 analytic CM discriminants pass `checkCMCert` by kernel evaluation. -/
theorem checkCMCert_all11 :
    checkCMCert 7 false 3375 2645751311064590590501615 2645751311064590590501616 = true ∧
    checkCMCert 8 true 8000 2828427124746190097603377 2828427124746190097603378 = true ∧
    checkCMCert 11 false 32768 3316624790355399849114932 3316624790355399849114933 = true ∧
    checkCMCert 12 true 54000 3464101615137754587054892 3464101615137754587054893 = true ∧
    checkCMCert 16 true 287496 4000000000000000000000000 4000000000000000000000000 = true ∧
    checkCMCert 19 false 884736 4358898943540673552236981 4358898943540673552236982 = true ∧
    checkCMCert 27 false 12288000 5196152422706631880582339 5196152422706631880582340 = true ∧
    checkCMCert 28 true 16581375 5291502622129181181003231 5291502622129181181003232 = true ∧
    checkCMCert 43 false 884736000 6557438524302000652344109 6557438524302000652344110 = true ∧
    checkCMCert 67 false 147197952000 8185352771872449969953703 8185352771872449969953704 = true ∧
    checkCMCert 163 false 262537412640768000 12767145334803704661710952 12767145334803704661710953 = true := by
  decide

/-- Returning from |q| to q flips the sign of both terms for odd discriminants. -/
theorem signed_quotient {X A B : ℝ} {Jabs : ℕ} (isEven : Bool)
    (h : |X * A ^ 3 / B ^ 24 - (Jabs : ℝ)| ≤ 4 / 10) :
    let r : ℝ := (if isEven then 1 else -1) * X⁻¹
    let J : ℤ := if isEven then (Jabs : ℤ) else -(Jabs : ℤ)
    |A ^ 3 / (r * B ^ 24) - (J : ℝ)| ≤ 4 / 10 := by
  intro r J
  have hval : A ^ 3 / (X⁻¹ * B ^ 24) = X * A ^ 3 / B ^ 24 := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  cases isEven
  · have hneg : |-(X * A ^ 3 / B ^ 24) - -(Jabs : ℝ)| ≤ 4 / 10 := by
      rw [neg_sub_neg, abs_sub_comm]; exact h
    simpa [r, J, neg_mul, div_neg, hval] using hneg
  · simpa [r, J, hval] using h

set_option maxHeartbeats 600000 in
/-- Soundness of `checkCMCert`: if `checkCMCert d isEven Jabs sqLo sqHi = true`, then
`r = (if isEven then 1 else -1) * exp (-π √d)` satisfies `0 < |r| ≤ 1 / 4000` and
`|(1 + 240 r + 2160 r²)³ / (r (1 - r - r²)²⁴) - (if isEven then Jabs else -Jabs)| ≤ 4 / 10`. -/
theorem cmRatApprox_close_of_cert {d : ℕ} (_hd : 0 < d) (isEven : Bool) (Jabs sqLo sqHi : ℕ)
    (hcert : checkCMCert d isEven Jabs sqLo sqHi = true) :
    let r : ℝ := (if isEven then (1 : ℝ) else (-1 : ℝ)) * Real.exp (-(π * √(d : ℝ)))
    let J : ℤ := if isEven then (Jabs : ℤ) else -(Jabs : ℤ)
    0 < |r| ∧ |r| ≤ 1 / 4000 ∧
      |(1 + 240 * r + 2160 * r ^ 2) ^ 3 / (r * (1 - r - r ^ 2) ^ 24) - (J : ℝ)| ≤ 4 / 10 := by
  intro r J
  have hS : 0 < certScale := by decide
  let X := Real.exp (π * √(d : ℝ))
  have hr : r = (if isEven then (1 : ℝ) else -1) * X⁻¹ := by
    simp only [r, X, Real.exp_neg]
  have habs : |r| = X⁻¹ := by
    rw [hr, abs_mul, abs_of_pos (inv_pos.mpr (show 0 < X from Real.exp_pos _))]
    cases isEven <;> simp
  unfold checkCMCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsqLo, hsqHi⟩, hyHi⟩, hbig⟩, hc⟩, hb⟩, hpos⟩, hJ⟩, hlo⟩, hhi⟩
  obtain ⟨hL, hH⟩ := cm_exp_bounds hsqLo hsqHi hyHi
  obtain ⟨hu, hsmall, huL, huH⟩ := reciprocal_bounds hS hbig hL hH
  have hAB := cm_factor_bounds hS hu huL huH hc hb isEven
  have hp := cm_power_bounds hS hAB
  have hq := cm_quotient_bounds hS (Real.exp_pos _) hL hH hp hpos hJ hlo hhi
  refine ⟨habs.symm ▸ hu, habs.symm ▸ hsmall, ?_⟩
  rw [hr]
  exact signed_quotient isEven hq

#print axioms cm_exp_bounds
#print axioms checkCMCert_all11
#print axioms cmRatApprox_close_of_cert

end SerreUniformity
