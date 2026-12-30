import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1_H1_R1
import Mathlib

/-!
# Sharp 5-way Wigner-moment obstruction for `R1.H3.R1.H1.R1.H1`
Credit: Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh).
Character/Parseval setup adapted from @longvvy's R2.H1 (#388642, Apache-2.0).

Proves `OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1_H1_R1.H1`:
for any normalized pure state `ψ : (ℤ/5ℤ)² → ℂ`, let `w(r₀, r₁)` be the discrete Gross Wigner
function, `N_w = ∑ r₀ r₁, max (-w r₀ r₁) 0` its total negativity (mana), and
`M₃ = (1/25) ∑ r₀ r₁, w(r₀, r₁)³` its normalized cubic moment. Connecting `w` to the Hermitian
realignment matrix `C_{s,t} = ψ(2s + t) conj(ψ(s + 2t))` (`Tr(C) = Tr(C²) = 1`, `Re Tr(C³) = M₃`,
`Re Tr(C⁴) = Q ψ ≤ purity ψ`), we prove:
1. `N_w ≤ 225 / 7 → 49 / 625 ≤ purity ψ` via iterated Cauchy–Schwarz on `(∑ |w|, ∑ w², ∑ |w|³, ∑ w⁴)`.
2. `M₃ ≤ -19 / 125 ∨ 29 / 125 ≤ M₃ → 49 / 625 ≤ purity ψ` via the `3 × 3` Hankel spectral moment
   bound `(25 M₃² - 2 M₃ + 1) / 24 ≤ Q ψ ≤ purity ψ`.
3. `(∀ r₀ r₁, -(√105 - 5) / 50 ≤ w r₀ r₁) → 49 / 625 ≤ purity ψ` via Cauchy–Schwarz on
   `w + δ ≥ 0` yielding `(1 + δ)² ≤ (1 + 25 δ)(M₃ + δ)` and hence `29 / 125 ≤ M₃`.
4. `(∀ r₀ r₁, w r₀ r₁ ≤ (√145 - 5) / 50) → 49 / 625 ≤ purity ψ` via Cauchy–Schwarz on
   `M - w ≥ 0` yielding `(M - 1)² ≤ (25 M - 1)(M - M₃)` and hence `M₃ ≤ -19 / 125`.
-/

namespace OMA.P_two_ququint_maximal_stabilizer_entropy_R1_H3_R1_H1_R1_H1

open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
open scoped Matrix ComplexOrder

private abbrev F4 := F2 × F2

private noncomputable def χ (a : ZMod 5) : ℂ := ω ^ a.val

private noncomputable def weylPow (ψ : F2 → ℂ) (a : F4) : ℝ :=
  ‖∑ x : F2, star (ψ (x + a.1)) * ω ^ (dot a.2 x).val * ψ x‖ ^ 2

private noncomputable def pur (ψ : F2 → ℂ) : ℝ :=
  (1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2,
    (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2

private noncomputable def wignerVal (ψ : F2 → ℂ) (r : F4) : ℝ :=
  (∑ x : F2, star (ψ x) * χ (dot (2 • r.2) (x - r.1)) * ψ (2 • r.1 - x)).re

private noncomputable def wignerM3 (ψ : F2 → ℂ) : ℝ :=
  (1 / 25 : ℝ) * ∑ r : F4, wignerVal ψ r ^ 3

private noncomputable def wignerL1 (ψ : F2 → ℂ) : ℝ :=
  ∑ r : F4, |wignerVal ψ r|

private noncomputable def wignerNeg (ψ : F2 → ℂ) : ℝ :=
  ∑ r : F4, max (-wignerVal ψ r) 0

private noncomputable def realign (ψ : F2 → ℂ) : Matrix F2 F2 ℂ :=
  fun s t => ψ (2 • s + t) * star (ψ (s + 2 • t))

private noncomputable def Hsym (ψ : F2 → ℂ) (a : F4) : ℂ :=
  ∑ x : F2, star (ψ (x + a.1)) * χ (dot a.2 (x + 3 • a.1)) * ψ x

private noncomputable def Qval (ψ : F2 → ℂ) : ℝ :=
  (1 / 25 : ℝ) * ∑ a : F4, weylPow ψ a * weylPow ψ (2 • a)

private lemma omega_pow_five : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma norm_omega : ‖ω‖ = 1 := by
  unfold ω
  have h : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma chi_add (a b : ZMod 5) : χ (a + b) = χ a * χ b := by
  unfold χ
  rw [ZMod.val_add, ← pow_add]
  have hdiv : a.val + b.val = 5 * ((a.val + b.val) / 5) + (a.val + b.val) % 5 :=
    (Nat.div_add_mod (a.val + b.val) 5).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, omega_pow_five, one_pow, one_mul]

private lemma chi_zero : χ 0 = 1 := by simp [χ]

private lemma norm_chi (a : ZMod 5) : ‖χ a‖ = 1 := by simp [χ, norm_omega]

private lemma star_chi (a : ZMod 5) : star (χ a) = χ (-a) := by
  have h1 : χ a * star (χ a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_chi]; simp
  have h2 : χ a * χ (-a) = 1 := by
    rw [← chi_add, add_neg_cancel, chi_zero]
  have hne : χ a ≠ 0 := by
    intro h0; have := norm_chi a; simp [h0] at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma chi_ne_one {a : ZMod 5} (ha : a ≠ 0) : χ a ≠ 1 := by
  unfold χ ω
  rw [← Complex.exp_nat_mul, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have heq : (↑a.val / 5 : ℂ) = ↑k := by
    apply mul_right_cancel₀ hpi
    calc
      (↑a.val / 5 : ℂ) * (2 * ↑Real.pi * Complex.I)
          = ↑a.val * (2 * ↑Real.pi * Complex.I / 5) := by ring
      _ = ↑k * (2 * ↑Real.pi * Complex.I) := hk
  have heqR : (a.val : ℝ) / 5 = (k : ℝ) := by
    apply Complex.ofReal_injective; push_cast; exact heq
  have hmul : (a.val : ℤ) = 5 * k := by
    have : (a.val : ℝ) = (5 * k : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hlt : a.val < 5 := a.val_lt
  have hpos : 0 < a.val := by
    rcases Nat.eq_zero_or_pos a.val with h0 | hp
    · exfalso; apply ha
      have hcast : (a.val : ZMod 5) = 0 := by simp [h0]
      simpa [ZMod.natCast_zmod_val] using hcast
    · exact hp
  omega

private lemma sum_chi_zmod (a : ZMod 5) :
    (∑ t : ZMod 5, χ (a * t)) = if a = 0 then 5 else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [chi_zero]
  · rw [if_neg ha]
    have hshift : χ a * (∑ t : ZMod 5, χ (a * t)) = ∑ t : ZMod 5, χ (a * t) := by
      rw [mul_sum]
      calc
        ∑ t : ZMod 5, χ a * χ (a * t)
            = ∑ t : ZMod 5, χ (a * (t + 1)) :=
              sum_congr rfl fun t _ => by rw [← chi_add]; congr 1; ring
        _ = ∑ t : ZMod 5, χ (a * t) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) _ _ fun _ => rfl
    have hmul : (χ a - 1) * (∑ t : ZMod 5, χ (a * t)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (chi_ne_one ha))

private lemma dot_add_right (v x y : F2) : dot v (x + y) = dot v x + dot v y := by
  simp [dot, Fin.sum_univ_two]; ring

private lemma dot_sub_right (v x y : F2) : dot v (x - y) = dot v x - dot v y := by
  simp [dot, Fin.sum_univ_two]; ring

private lemma sum_chi_f2 (z : F2) :
    (∑ v : F2, χ (dot v z)) = if z = 0 then 25 else 0 := by
  let e : F2 ≃ ZMod 5 × ZMod 5 :=
    { toFun := fun v => (v 0, v 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun v => by funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  have hsplit : (∑ v : F2, χ (dot v z)) =
      (∑ v0 : ZMod 5, χ (z 0 * v0)) * (∑ v1 : ZMod 5, χ (z 1 * v1)) := by
    calc
      ∑ v : F2, χ (dot v z)
          = ∑ p : ZMod 5 × ZMod 5, χ (z 0 * p.1) * χ (z 1 * p.2) := by
            refine Fintype.sum_equiv e _ _ fun v => ?_
            simp only [e, dot, Fin.sum_univ_two, chi_add]
            rw [mul_comm (v 0), mul_comm (v 1)]; rfl
      _ = ∑ v0 : ZMod 5, ∑ v1 : ZMod 5, χ (z 0 * v0) * χ (z 1 * v1) := Fintype.sum_prod_type _
      _ = (∑ v0 : ZMod 5, χ (z 0 * v0)) * (∑ v1 : ZMod 5, χ (z 1 * v1)) := by
            rw [sum_mul]; refine sum_congr rfl fun v0 _ => by rw [mul_sum]
  rw [hsplit, sum_chi_zmod, sum_chi_zmod]
  by_cases hz : z = 0
  · subst hz; norm_num
  · rw [if_neg hz]
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra h; push Not at h; apply hz; funext i; fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · simp [h0]
    · simp [h1]

private def mul2F2 : F2 ≃ F2 where
  toFun v := 2 • v
  invFun v := 3 • v
  left_inv v := by
    funext i; simp only [Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    exact (by decide : ∀ a : ZMod 5, (3 : ZMod 5) * (2 * a) = a) (v i)
  right_inv v := by
    funext i; simp only [Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    exact (by decide : ∀ a : ZMod 5, (2 : ZMod 5) * (3 * a) = a) (v i)

private lemma sum_chi_2v (z : F2) :
    (∑ v : F2, χ (dot (2 • v) z)) = if z = 0 then 25 else 0 :=
  (Fintype.sum_equiv mul2F2 _ (fun w => χ (dot w z)) fun _ => rfl).trans (sum_chi_f2 z)

private lemma parseval2D (g : F2 → ℂ) :
    (∑ v : F2, ‖∑ w : F2, g w * χ (dot v w)‖ ^ 2) = 25 * ∑ w : F2, ‖g w‖ ^ 2 := by
  apply Complex.ofReal_injective; push_cast
  have hnsq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by rw [Complex.star_def, Complex.mul_conj']
  simp_rw [hnsq]
  calc
    ∑ v : F2, (∑ w : F2, g w * χ (dot v w)) * star (∑ w : F2, g w * χ (dot v w))
        = ∑ v : F2, ∑ w₁ : F2, ∑ w₂ : F2, g w₁ * star (g w₂) * χ (dot v (w₁ - w₂)) := by
          refine sum_congr rfl fun v _ => ?_
          rw [star_sum, sum_mul]
          refine sum_congr rfl fun w₁ _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun w₂ _ => ?_
          rw [star_mul, star_chi, dot_sub_right, sub_eq_add_neg, chi_add]; ring
    _ = ∑ w₁ : F2, ∑ w₂ : F2, g w₁ * star (g w₂) * ∑ v : F2, χ (dot v (w₁ - w₂)) := by
          rw [sum_comm]
          refine sum_congr rfl fun w₁ _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun w₂ _ => (mul_sum _ _ _).symm
    _ = 25 * ∑ w : F2, g w * star (g w) := by
          simp_rw [sum_chi_f2, sub_eq_zero]
          simp [mul_ite, mul_sum, mul_comm]

private lemma parseval2D_2v (g : F2 → ℂ) :
    (∑ v : F2, ‖∑ w : F2, g w * χ (dot (2 • v) w)‖ ^ 2) = 25 * ∑ w : F2, ‖g w‖ ^ 2 :=
  (Fintype.sum_equiv mul2F2 _ (fun v => ‖∑ w : F2, g w * χ (dot v w)‖ ^ 2) fun _ => rfl).trans
    (parseval2D g)

private lemma wignerVal_complex_eq (ψ : F2 → ℂ) (u v : F2) :
    ((wignerVal ψ (u, v) : ℝ) : ℂ) =
      ∑ x : F2, star (ψ x) * χ (dot (2 • v) (x - u)) * ψ (2 • u - x) := by
  have hreal : star (∑ x : F2, star (ψ x) * χ (dot (2 • v) (x - u)) * ψ (2 • u - x)) =
      ∑ x : F2, star (ψ x) * χ (dot (2 • v) (x - u)) * ψ (2 • u - x) := by
    rw [star_sum]
    refine Fintype.sum_equiv (Equiv.subLeft (2 • u)) _ _ fun x => ?_
    simp only [Equiv.subLeft_apply, star_mul, star_star, star_chi, sub_sub_cancel]
    have hph : -(dot (2 • v) (x - u)) = dot (2 • v) (2 • u - x - u) := by
      simp only [dot, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [hph]; ring
  have him : (∑ x : F2, star (ψ x) * χ (dot (2 • v) (x - u)) * ψ (2 • u - x)).im = 0 := by
    set S : ℂ := ∑ x : F2, star (ψ x) * χ (dot (2 • v) (x - u)) * ψ (2 • u - x)
    have h : (star S).im = S.im := congrArg Complex.im hreal
    rw [Complex.star_def, Complex.conj_im] at h
    linarith
  unfold wignerVal
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im, him]

/-! ### 1. Exact first, second, third, and fourth discrete Wigner moments -/

private lemma wignerVal_sum (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∑ r : F4, wignerVal ψ r = 25 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Fintype.sum_prod_type]
  simp_rw [wignerVal_complex_eq]
  have hinner (u : F2) :
      (∑ v : F2, ∑ x : F2, star (ψ x) * χ (dot (2 • v) (x - u)) * ψ (2 • u - x)) =
      25 * (star (ψ u) * ψ u) := by
    rw [sum_comm]
    have hpt (x : F2) :
        (∑ v : F2, star (ψ x) * χ (dot (2 • v) (x - u)) * ψ (2 • u - x)) =
        (star (ψ x) * ψ (2 • u - x)) * (∑ v : F2, χ (dot (2 • v) (x - u))) := by
      rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    simp_rw [hpt, sum_chi_2v, sub_eq_zero]
    simp; ring
  simp_rw [hinner, ← mul_sum]
  have hnorm : (∑ u : F2, star (ψ u) * ψ u) = 1 := by
    have h1 : (∑ u : F2, star (ψ u) * ψ u) = ((∑ u : F2, ‖ψ u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [h1, hn]; simp
  rw [hnorm, mul_one]; norm_num

private lemma wignerVal_sum_sq (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∑ r : F4, wignerVal ψ r ^ 2 = 25 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Fintype.sum_prod_type]
  have hsq (u v : F2) :
      ((wignerVal ψ (u, v) ^ 2 : ℝ) : ℂ) =
      ∑ x : F2, ∑ y : F2,
        star (ψ x) * ψ (2 • u - x) * star (ψ y) * ψ (2 • u - y) *
          χ (dot (2 • v) (x + y - 2 • u)) := by
    rw [Complex.ofReal_pow, sq, wignerVal_complex_eq, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have hph : dot (2 • v) (x - u) + dot (2 • v) (y - u) = dot (2 • v) (x + y - 2 • u) := by
      simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    calc
      star (ψ x) * χ (dot (2 • v) (x - u)) * ψ (2 • u - x) *
          (star (ψ y) * χ (dot (2 • v) (y - u)) * ψ (2 • u - y))
          = star (ψ x) * ψ (2 • u - x) * star (ψ y) * ψ (2 • u - y) *
              (χ (dot (2 • v) (x - u)) * χ (dot (2 • v) (y - u))) := by ring
      _ = _ := by rw [← chi_add, hph]
  simp_rw [hsq]
  have hrow (u : F2) :
      (∑ v : F2, ∑ x : F2, ∑ y : F2,
        star (ψ x) * ψ (2 • u - x) * star (ψ y) * ψ (2 • u - y) *
          χ (dot (2 • v) (x + y - 2 • u))) =
      25 * ∑ x : F2, (star (ψ x) * ψ x) * (star (ψ (2 • u - x)) * ψ (2 • u - x)) := by
    rw [sum_comm]
    have h1 (x : F2) :
        (∑ v : F2, ∑ y : F2,
          star (ψ x) * ψ (2 • u - x) * star (ψ y) * ψ (2 • u - y) *
            χ (dot (2 • v) (x + y - 2 • u))) =
        25 * ((star (ψ x) * ψ x) * (star (ψ (2 • u - x)) * ψ (2 • u - x))) := by
      rw [sum_comm]
      have h2 (y : F2) :
          (∑ v : F2, star (ψ x) * ψ (2 • u - x) * star (ψ y) * ψ (2 • u - y) *
            χ (dot (2 • v) (x + y - 2 • u))) =
          star (ψ x) * ψ (2 • u - x) * star (ψ y) * ψ (2 • u - y) *
            (if y = 2 • u - x then (25 : ℂ) else 0) := by
        rw [← mul_sum, sum_chi_2v]
        congr 1
        by_cases hy : y = 2 • u - x
        · subst hy; simp [add_sub_cancel]
        · have hne : x + y - 2 • u ≠ 0 := by
            intro h0; apply hy; have : x + y = 2 • u := sub_eq_zero.mp h0; rw [← this]; abel
          rw [if_neg hne, if_neg hy]
      simp_rw [h2]; simp; ring
    simp_rw [h1, ← mul_sum]
  simp_rw [hrow, ← mul_sum]
  rw [sum_comm]
  have hterm (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  have hin (x : F2) :
      (∑ u : F2, (star (ψ x) * ψ x) * (star (ψ (2 • u - x)) * ψ (2 • u - x))) = star (ψ x) * ψ x := by
    rw [← mul_sum]
    let e : F2 ≃ F2 :=
      { toFun := fun u => 2 • u - x
        invFun := fun y => 3 • (y + x)
        left_inv := fun u => by
          funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          exact (by decide : ∀ a b : ZMod 5, (3 : ZMod 5) * (2 * a - b + b) = a) (u i) (x i)
        right_inv := fun y => by
          funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          exact (by decide : ∀ a b : ZMod 5, (2 : ZMod 5) * (3 * (a + b)) - b = a) (y i) (x i) }
    have hsum1 : (∑ u : F2, star (ψ (2 • u - x)) * ψ (2 • u - x)) = 1 := by
      have heq : (∑ u : F2, star (ψ (2 • u - x)) * ψ (2 • u - x)) = ∑ y : F2, star (ψ y) * ψ y :=
        Fintype.sum_equiv e _ (fun y => star (ψ y) * ψ y) fun _ => rfl
      rw [heq]; simp_rw [hterm, ← Complex.ofReal_sum, show ∑ y : F2, ‖ψ y‖ ^ 2 = 1 from hn]; simp
    rw [hsum1, mul_one]
  simp_rw [hin, hterm, ← Complex.ofReal_sum, show ∑ x : F2, ‖ψ x‖ ^ 2 = 1 from hn]
  norm_num

private lemma wignerVal_sum_pow4_eq_pur (ψ : F2 → ℂ) :
    ∑ r : F4, wignerVal ψ r ^ 4 = 25 * pur ψ := by
  have hwig_row (u : F2) :
      (∑ v : F2, wignerVal ψ (u, v) ^ 4) =
        25 * ∑ w : F2, ‖∑ z : F2, star (ψ (z + w)) * ψ (2 • u - z - w) * ψ z * star (ψ (2 • u - z))‖ ^ 2 := by
    let g : F2 → ℂ := fun w =>
      ∑ z : F2, star (ψ (z + w)) * ψ (2 • u - z - w) * ψ z * star (ψ (2 • u - z))
    have hft (v : F2) : ((wignerVal ψ (u, v) ^ 2 : ℝ) : ℂ) =
        ∑ w : F2, g w * χ (dot (2 • v) w) := by
      have hsq : ((wignerVal ψ (u, v) ^ 2 : ℝ) : ℂ) =
          (∑ x : F2, star (ψ x) * χ (dot (2 • v) (x - u)) * ψ (2 • u - x)) *
          star (∑ y : F2, star (ψ y) * χ (dot (2 • v) (y - u)) * ψ (2 • u - y)) := by
        rw [Complex.ofReal_pow, sq, ← wignerVal_complex_eq]; simp
      rw [hsq, star_sum, sum_mul]
      have h1 :
          (∑ x : F2, star (ψ x) * χ (dot (2 • v) (x - u)) * ψ (2 • u - x) *
            ∑ y : F2, star (star (ψ y) * χ (dot (2 • v) (y - u)) * ψ (2 • u - y))) =
          ∑ x : F2, ∑ y : F2,
            star (ψ x) * ψ (2 • u - x) * ψ y * star (ψ (2 • u - y)) * χ (dot (2 • v) (x - y)) := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [star_mul, star_mul, star_star, star_chi]
        have hph : dot (2 • v) (x - u) + -dot (2 • v) (y - u) = dot (2 • v) (x - y) := by
          simp [dot, Fin.sum_univ_two]; ring
        calc
          star (ψ x) * χ (dot (2 • v) (x - u)) * ψ (2 • u - x) *
              (star (ψ (2 • u - y)) * (χ (-dot (2 • v) (y - u)) * ψ y))
              = star (ψ x) * ψ (2 • u - x) * ψ y * star (ψ (2 • u - y)) *
                  (χ (dot (2 • v) (x - u)) * χ (-dot (2 • v) (y - u))) := by ring
          _ = _ := by rw [← chi_add, hph]
      rw [h1, sum_comm]
      have hreidx (y : F2) :
          (∑ x : F2, star (ψ x) * ψ (2 • u - x) * ψ y * star (ψ (2 • u - y)) * χ (dot (2 • v) (x - y))) =
          ∑ w : F2, star (ψ (y + w)) * ψ (2 • u - y - w) * ψ y * star (ψ (2 • u - y)) *
            χ (dot (2 • v) w) :=
        (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun w => by
          simp only [Equiv.coe_addLeft, add_sub_cancel_left]
          rw [show 2 • u - (y + w) = 2 • u - y - w by abel]).symm
      simp_rw [hreidx]
      rw [sum_comm]
      exact sum_congr rfl fun w _ => (sum_mul _ _ _).symm
    have h4 (v : F2) : wignerVal ψ (u, v) ^ 4 = ‖∑ w : F2, g w * χ (dot (2 • v) w)‖ ^ 2 := by
      rw [← hft v, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    simp_rw [h4]
    exact parseval2D_2v g
  have hweyl_row (a : F2) :
      (∑ v : F2, weylPow ψ (a, v) ^ 2) =
        25 * ∑ b : F2, ‖∑ x : F2, star (ψ (x + b + a)) * ψ (x + b) * ψ (x + a) * star (ψ x)‖ ^ 2 := by
    let g : F2 → ℂ := fun b =>
      ∑ x : F2, star (ψ (x + b + a)) * ψ (x + b) * ψ (x + a) * star (ψ x)
    have hft (v : F2) : ((weylPow ψ (a, v) : ℝ) : ℂ) = ∑ b : F2, g b * χ (dot v b) := by
      unfold weylPow
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, mul_comm, star_sum, sum_mul]
      have h1 :
          (∑ x : F2, star (star (ψ (x + a)) * ω ^ (dot v x).val * ψ x) *
            ∑ y : F2, star (ψ (y + a)) * ω ^ (dot v y).val * ψ y) =
          ∑ x : F2, ∑ y : F2,
            star (ψ (y + a)) * ψ y * ψ (x + a) * star (ψ x) * χ (dot v (y - x)) := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [star_mul, star_mul, star_star]
        change star (ψ x) * (star (χ (dot v x)) * ψ (x + a)) *
            (star (ψ (y + a)) * χ (dot v y) * ψ y) = _
        rw [star_chi]
        have hph : -dot v x + dot v y = dot v (y - x) := by simp [dot, Fin.sum_univ_two]; ring
        calc
          star (ψ x) * (χ (-dot v x) * ψ (x + a)) * (star (ψ (y + a)) * χ (dot v y) * ψ y)
              = star (ψ (y + a)) * ψ y * ψ (x + a) * star (ψ x) * (χ (-dot v x) * χ (dot v y)) := by ring
          _ = _ := by rw [← chi_add, hph]
      rw [h1]
      have hreidx (x : F2) :
          (∑ y : F2, star (ψ (y + a)) * ψ y * ψ (x + a) * star (ψ x) * χ (dot v (y - x))) =
          ∑ b : F2, star (ψ (x + b + a)) * ψ (x + b) * ψ (x + a) * star (ψ x) * χ (dot v b) :=
        (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun b => by
          simp only [Equiv.coe_addLeft, add_sub_cancel_left]).symm
      simp_rw [hreidx]
      rw [sum_comm]
      exact sum_congr rfl fun b _ => (sum_mul _ _ _).symm
    have hnorm (v : F2) : weylPow ψ (a, v) ^ 2 = ‖∑ b : F2, g b * χ (dot v b)‖ ^ 2 := by
      rw [← hft v, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm]
    exact parseval2D g
  have hwig_tot : ∑ r : F4, wignerVal ψ r ^ 4 =
      25 * ∑ u : F2, ∑ w : F2, ‖∑ z : F2, star (ψ (z + w)) * ψ (2 • u - z - w) * ψ z * star (ψ (2 • u - z))‖ ^ 2 := by
    rw [Fintype.sum_prod_type]; simp_rw [hwig_row, ← mul_sum]
  have hpur_tot : pur ψ =
      ∑ a : F2, ∑ b : F2, ‖∑ x : F2, star (ψ (x + b + a)) * ψ (x + b) * ψ (x + a) * star (ψ x)‖ ^ 2 := by
    unfold pur
    change (1 / 25 : ℝ) * ∑ a : F2, ∑ v : F2, weylPow ψ (a, v) ^ 2 = _
    simp_rw [hweyl_row, ← mul_sum]; ring
  rw [hwig_tot, hpur_tot]
  congr 1
  apply Complex.ofReal_injective
  have hnsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  have hexp_lhs :
      ((∑ u : F2, ∑ w : F2,
        ‖∑ z : F2, star (ψ (z + w)) * ψ (2 • u - z - w) * ψ z * star (ψ (2 • u - z))‖ ^ 2 : ℝ) : ℂ) =
      ∑ q : (F2 × F2) × (F2 × F2),
        (ψ (q.2.1 + q.1.2) * star (ψ (2 • q.1.1 - q.2.1 - q.1.2)) * star (ψ q.2.1) * ψ (2 • q.1.1 - q.2.1)) *
        (star (ψ (q.2.2 + q.1.2)) * ψ (2 • q.1.1 - q.2.2 - q.1.2) * ψ q.2.2 * star (ψ (2 • q.1.1 - q.2.2))) := by
    rw [Complex.ofReal_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [hnsq, star_sum, sum_mul, Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z' _ => ?_
    simp only [star_mul, star_star]; ring
  have hexp_rhs :
      ((∑ a : F2, ∑ b : F2,
        ‖∑ x : F2, star (ψ (x + b + a)) * ψ (x + b) * ψ (x + a) * star (ψ x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : (F2 × F2) × (F2 × F2),
        (ψ (p.2.1 + p.1.2 + p.1.1) * star (ψ (p.2.1 + p.1.2)) * star (ψ (p.2.1 + p.1.1)) * ψ p.2.1) *
        (star (ψ (p.2.2 + p.1.2 + p.1.1)) * ψ (p.2.2 + p.1.2) * ψ (p.2.2 + p.1.1) * star (ψ p.2.2)) := by
    rw [Complex.ofReal_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [hnsq, star_sum, sum_mul, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [star_mul, star_star]; ring
  rw [hexp_lhs, hexp_rhs]
  let e : ((F2 × F2) × (F2 × F2)) ≃ ((F2 × F2) × (F2 × F2)) :=
    { toFun := fun q => ((2 • q.1.1 - q.2.1 - q.2.2 - q.1.2, q.1.2), (q.2.2, q.2.1))
      invFun := fun p => ((3 • (p.1.1 + p.1.2 + p.2.1 + p.2.2), p.1.2), (p.2.2, p.2.1))
      left_inv := fun ⟨⟨u, w⟩, ⟨z, z'⟩⟩ => by
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
        exact (by decide : ∀ a b c d : ZMod 5, 3 * (2 * a - c - d - b + b + d + c) = a) (u i) (w i) (z i) (z' i)
      right_inv := fun ⟨⟨a, b⟩, ⟨x, y⟩⟩ => by
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
        exact (by decide : ∀ a b c d : ZMod 5, 2 * (3 * (a + b + c + d)) - d - c - b = a) (a i) (b i) (x i) (y i) }
  refine Fintype.sum_equiv e _ _ fun ⟨⟨u, w⟩, ⟨z, z'⟩⟩ => ?_
  simp only [e, Equiv.coe_fn_mk]
  have h1 : z' + w + (2 • u - z - z' - w) = 2 • u - z := by abel
  have h2 : z' + (2 • u - z - z' - w) = 2 • u - z - w := by abel
  have h3 : z + w + (2 • u - z - z' - w) = 2 • u - z' := by abel
  have h4 : z + (2 • u - z - z' - w) = 2 • u - z' - w := by abel
  rw [h1, h2, h3, h4]; ring

/-! ### 2. Hermitian realignment matrix, exact trace powers 1..4, and `Q ≤ purity` -/

private def realignEquiv : F2 × F2 ≃ F2 × F2 where
  toFun p := (2 • p.1 + p.2, p.1 + 2 • p.2)
  invFun q := (4 • q.1 + 3 • q.2, 3 • q.1 + 4 • q.2)
  left_inv p := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    refine Prod.ext ?_ ?_ <;> (funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat])
    · linear_combination (2 * p.1 i + 2 * p.2 i) * h5
    · linear_combination (2 * p.1 i + 2 * p.2 i) * h5
  right_inv q := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    refine Prod.ext ?_ ?_ <;> (funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat])
    · linear_combination (2 * q.1 i + 2 * q.2 i) * h5
    · linear_combination (2 * q.1 i + 2 * q.2 i) * h5

private lemma realign_isHermitian (ψ : F2 → ℂ) : (realign ψ).IsHermitian := by
  ext s t
  change star (ψ (2 • t + s) * star (ψ (t + 2 • s))) = ψ (2 • s + t) * star (ψ (s + 2 • t))
  rw [star_mul, star_star, add_comm t (2 • s), add_comm (2 • t) s, mul_comm]

private lemma realign_trace (ψ : F2 → ℂ) (hn : IsNormalized ψ) : (realign ψ).trace = 1 := by
  have hdiag (s : F2) : realign ψ s s = ((‖ψ (3 • s)‖ ^ 2 : ℝ) : ℂ) := by
    unfold realign
    have h3 : 2 • s + s = 3 • s := by ext i; simp [nsmul_eq_mul]; ring
    have h3' : s + 2 • s = 3 • s := by rw [add_comm, h3]
    rw [h3, h3', Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  change (∑ s : F2, realign ψ s s) = 1
  simp_rw [hdiag, ← Complex.ofReal_sum]
  rw [show (∑ s : F2, ‖ψ (3 • s)‖ ^ 2) = ∑ x : F2, ‖ψ x‖ ^ 2 from
    Fintype.sum_equiv mul2F2.symm _ _ fun _ => rfl, hn]
  simp

private lemma realign_trace_sq (ψ : F2 → ℂ) (hn : IsNormalized ψ) : ((realign ψ) ^ 2).trace = 1 := by
  rw [sq]
  change (∑ s : F2, ∑ t : F2, realign ψ s t * realign ψ t s) = 1
  rw [← Fintype.sum_prod_type (f := fun p : F2 × F2 => realign ψ p.1 p.2 * realign ψ p.2 p.1)]
  have hterm (p : F2 × F2) :
      realign ψ p.1 p.2 * realign ψ p.2 p.1 =
        ((‖ψ (realignEquiv p).1‖ ^ 2 * ‖ψ (realignEquiv p).2‖ ^ 2 : ℝ) : ℂ) := by
    simp only [realign, realignEquiv, Equiv.coe_fn_mk, add_comm p.2 (2 • p.1), add_comm (2 • p.2) p.1]
    rw [show ψ (2 • p.1 + p.2) * star (ψ (p.1 + 2 • p.2)) *
        (ψ (p.1 + 2 • p.2) * star (ψ (2 • p.1 + p.2))) =
        (ψ (2 • p.1 + p.2) * star (ψ (2 • p.1 + p.2))) *
        (ψ (p.1 + 2 • p.2) * star (ψ (p.1 + 2 • p.2))) by ring]
    rw [Complex.star_def, Complex.mul_conj', Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  simp_rw [hterm]
  rw [Fintype.sum_equiv realignEquiv _
    (fun q : F2 × F2 => ((‖ψ q.1‖ ^ 2 * ‖ψ q.2‖ ^ 2 : ℝ) : ℂ)) fun _ => rfl]
  rw [← Complex.ofReal_sum, Fintype.sum_prod_type]
  have hnorm_prod : (∑ x : F2, ∑ y : F2, ‖ψ x‖ ^ 2 * ‖ψ y‖ ^ 2) = 1 := by
    have hsum1 : (∑ y : F2, ‖ψ y‖ ^ 2) = 1 := hn
    simp_rw [← mul_sum, hsum1, mul_one]; exact hsum1
  rw [hnorm_prod, Complex.ofReal_one]

private lemma realign_trace_cube_eq_wigner_cube (ψ : F2 → ℂ) :
    ((realign ψ ^ 3).trace).re = wignerM3 ψ := by
  have hcomplex : ((∑ r : F4, wignerVal ψ r ^ 3 : ℝ) : ℂ) = 25 * (realign ψ ^ 3).trace := by
    rw [Complex.ofReal_sum, Fintype.sum_prod_type]
    have hcube (u v : F2) :
        ((wignerVal ψ (u, v) ^ 3 : ℝ) : ℂ) =
        ∑ x : F2, ∑ y : F2, ∑ z : F2,
          star (ψ x) * ψ (2 • u - x) * star (ψ y) * ψ (2 • u - y) * star (ψ z) * ψ (2 • u - z) *
            χ (dot (2 • v) (x + y + z - 3 • u)) := by
      rw [Complex.ofReal_pow, pow_three, wignerVal_complex_eq, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      have hph : dot (2 • v) (x - u) + dot (2 • v) (y - u) + dot (2 • v) (z - u) =
          dot (2 • v) (x + y + z - 3 • u) := by
        simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
      calc
        star (ψ x) * χ (dot (2 • v) (x - u)) * ψ (2 • u - x) *
          (star (ψ y) * χ (dot (2 • v) (y - u)) * ψ (2 • u - y) *
            (star (ψ z) * χ (dot (2 • v) (z - u)) * ψ (2 • u - z)))
            = star (ψ x) * ψ (2 • u - x) * star (ψ y) * ψ (2 • u - y) * star (ψ z) * ψ (2 • u - z) *
                (χ (dot (2 • v) (x - u)) * χ (dot (2 • v) (y - u)) * χ (dot (2 • v) (z - u))) := by ring
        _ = _ := by rw [← chi_add, ← chi_add, hph]
    simp_rw [hcube]
    let F : F2 → F2 → F2 → F2 → ℂ := fun u x y z =>
      star (ψ x) * ψ (2 • u - x) * star (ψ y) * ψ (2 • u - y) * star (ψ z) * ψ (2 • u - z)
    have hsumv (u : F2) :
        (∑ v : F2, ∑ x : F2, ∑ y : F2, ∑ z : F2,
          F u x y z * χ (dot (2 • v) (x + y + z - 3 • u))) =
        ∑ x : F2, ∑ y : F2, ∑ z : F2,
          F u x y z * (if u = 2 • (x + y + z) then (25 : ℂ) else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_sum, sum_chi_2v]
      congr 1
      have hiff : x + y + z - 3 • u = 0 ↔ u = 2 • (x + y + z) := by
        constructor
        · intro h0
          have h1 := sub_eq_zero.mp h0
          funext i; have hi := congrFun h1 i
          simp only [Pi.add_apply, Pi.smul_apply] at hi ⊢
          simp only [nsmul_eq_mul, Nat.cast_ofNat] at hi ⊢
          exact (by decide : ∀ a b : ZMod 5, a = 3 * b → b = 2 * a) _ _ hi
        · intro hu; subst hu; funext i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply]
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          exact (by decide : ∀ a : ZMod 5, a - 3 * (2 * a) = 0) _
      by_cases hu : u = 2 • (x + y + z)
      · rw [if_pos (hiff.mpr hu), if_pos hu]
      · rw [if_neg (fun h0 => hu (hiff.mp h0)), if_neg hu]
    change (∑ u : F2, ∑ v : F2, ∑ x : F2, ∑ y : F2, ∑ z : F2,
      F u x y z * χ (dot (2 • v) (x + y + z - 3 • u))) = _
    simp_rw [hsumv]
    have hcollapse :
        (∑ u : F2, ∑ x : F2, ∑ y : F2, ∑ z : F2,
          F u x y z * (if u = 2 • (x + y + z) then (25 : ℂ) else 0)) =
        25 * ∑ p : F2 × F2 × F2, F (2 • (p.1 + p.2.1 + p.2.2)) p.1 p.2.1 p.2.2 := by
      rw [sum_comm]
      have h1 : (∑ x : F2, ∑ u : F2, ∑ y : F2, ∑ z : F2,
          F u x y z * (if u = 2 • (x + y + z) then (25 : ℂ) else 0)) =
          ∑ x : F2, ∑ y : F2, ∑ z : F2, F (2 • (x + y + z)) x y z * 25 := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun z _ => by
          simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      rw [h1, Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
    rw [hcollapse]
    congr 1
    have htr3 : (realign ψ ^ 3).trace =
        ∑ q : F2 × F2 × F2, realign ψ q.1 q.2.1 * realign ψ q.2.1 q.2.2 * realign ψ q.2.2 q.1 := by
      rw [pow_three, ← Matrix.mul_assoc]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [sum_mul]; rw [sum_comm]
    rw [htr3]
    have h5 : (5 : ZMod 5) = 0 := by decide
    let e : (F2 × F2 × F2) ≃ (F2 × F2 × F2) :=
      { toFun := fun q => (q.1 + 2 • q.2.1, q.2.1 + 2 • q.2.2, q.2.2 + 2 • q.1)
        invFun := fun p =>
          (4 • p.1 + 2 • p.2.1 + p.2.2, p.1 + 4 • p.2.1 + 2 • p.2.2, 2 • p.1 + p.2.1 + 4 • p.2.2)
        left_inv := fun ⟨s, t, r⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
            (funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat])
          · linear_combination (s i + 2 * t i + r i) * h5
          · linear_combination (s i + t i + 2 * r i) * h5
          · linear_combination (2 * s i + t i + r i) * h5
        right_inv := fun ⟨x, y, z⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
            (funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat])
          · linear_combination (x i + 2 * y i + z i) * h5
          · linear_combination (x i + y i + 2 * z i) * h5
          · linear_combination (2 * x i + y i + z i) * h5 }
    refine (Fintype.sum_equiv e _ _ fun ⟨s, t, r⟩ => ?_).symm
    simp only [e, Equiv.coe_fn_mk, F, realign]
    have ha1 : 2 • (2 • (s + 2 • t + (t + 2 • r) + (r + 2 • s))) - (s + 2 • t) = 2 • r + s := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (2 * s i + 2 * t i + 2 * r i) * h5
    have ha2 : 2 • (2 • (s + 2 • t + (t + 2 • r) + (r + 2 • s))) - (t + 2 • r) = 2 • s + t := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (2 * s i + 2 * t i + 2 * r i) * h5
    have ha3 : 2 • (2 • (s + 2 • t + (t + 2 • r) + (r + 2 • s))) - (r + 2 • s) = 2 • t + r := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (2 * s i + 2 * t i + 2 * r i) * h5
    rw [ha1, ha2, ha3]; ring
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.ofReal_re, show (25 : ℂ) = ((25 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul] at hre
  unfold wignerM3; linarith

private lemma norm_sq_Hsym (ψ : F2 → ℂ) (a : F4) : ‖Hsym ψ a‖ ^ 2 = weylPow ψ a := by
  unfold Hsym weylPow
  have hfac : (∑ x : F2, star (ψ (x + a.1)) * χ (dot a.2 (x + 3 • a.1)) * ψ x) =
      χ (dot a.2 (3 • a.1)) * ∑ x : F2, star (ψ (x + a.1)) * ω ^ (dot a.2 x).val * ψ x := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [dot_add_right, chi_add]; unfold χ; ring
  rw [hfac, norm_mul, norm_chi, one_mul]

private lemma weylPow_neg (ψ : F2 → ℂ) (a : F4) : weylPow ψ (-a) = weylPow ψ a := by
  rw [← norm_sq_Hsym, ← norm_sq_Hsym]
  have hneg : Hsym ψ (-a) = star (Hsym ψ a) := by
    unfold Hsym
    rw [star_sum]
    refine Fintype.sum_equiv (Equiv.addRight (-a.1)) _ _ fun x => ?_
    simp only [Equiv.coe_addRight, Prod.fst_neg, Prod.snd_neg, neg_add_cancel_right,
      star_mul, star_star, star_chi]
    have hph : dot (-a.2) (x + 3 • (-a.1)) = -dot a.2 (x + (-a.1) + 3 • a.1) := by
      have h5 : (5 : ZMod 5) = 0 := by decide
      simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (a.1 0 * a.2 0 + a.1 1 * a.2 1) * h5
    rw [hph]; ring
  rw [hneg, norm_star]

private lemma realign_sq_weyl (ψ : F2 → ℂ) (u v : F2) :
    ∑ s : F2, ((realign ψ) ^ 2) s (s + u) * χ (dot v (s + 3 • u)) =
      Hsym ψ (2 • u, -v) * Hsym ψ (-u, -(2 • v)) := by
  rw [sq]
  have hsum : (∑ s : F2, (realign ψ * realign ψ) s (s + u) * χ (dot v (s + 3 • u))) =
      ∑ p : F2 × F2, realign ψ p.1 p.2 * realign ψ p.2 (p.1 + u) * χ (dot v (p.1 + 3 • u)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    change (∑ t : F2, realign ψ s t * realign ψ t (s + u)) * χ (dot v (s + 3 • u)) = _
    rw [sum_mul]
  rw [hsum]
  have hreidx :
      (∑ p : F2 × F2, realign ψ p.1 p.2 * realign ψ p.2 (p.1 + u) * χ (dot v (p.1 + 3 • u))) =
      ∑ q : F2 × F2,
        ψ q.1 * star (ψ q.2) * ψ (q.2 + u) * star (ψ (q.1 + 2 • u)) *
          χ (dot v (4 • q.1 + 3 • q.2 + 3 • u)) := by
    refine Fintype.sum_equiv realignEquiv _ _ fun p => ?_
    simp only [realign, realignEquiv, Equiv.coe_fn_mk]
    have h1 : 2 • p.2 + (p.1 + u) = p.1 + 2 • p.2 + u := by ext i; simp; ring
    have h2 : p.2 + 2 • (p.1 + u) = 2 • p.1 + p.2 + 2 • u := by ext i; simp; ring
    have h3 : 4 • (2 • p.1 + p.2) + 3 • (p.1 + 2 • p.2) = p.1 := by
      have h5 : (5 : ZMod 5) = 0 := by decide
      funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (2 * p.1 i + 2 * p.2 i) * h5
    rw [h1, h2, h3]; ring
  rw [hreidx, Fintype.sum_prod_type]
  have hfac :
      (∑ x : F2, ∑ y : F2,
        ψ x * star (ψ y) * ψ (y + u) * star (ψ (x + 2 • u)) *
          χ (dot v (4 • x + 3 • y + 3 • u))) =
      (∑ x : F2, star (ψ (x + 2 • u)) * χ (dot (-v) (x + 3 • (2 • u))) * ψ x) *
      (∑ y : F2, star (ψ y) * χ (dot (-(2 • v)) (y + 3 • u)) * ψ (y + u)) := by
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have hph : dot v (4 • x + 3 • y + 3 • u) =
        dot (-v) (x + 3 • (2 • u)) + dot (-(2 • v)) (y + 3 • u) := by
      simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      have h5 : (5 : ZMod 5) = 0 := by decide
      linear_combination (v 0 * x 0 + v 0 * y 0 + 3 * v 0 * u 0 +
        v 1 * x 1 + v 1 * y 1 + 3 * v 1 * u 1) * h5
    rw [hph, chi_add]; ring
  rw [hfac]; unfold Hsym; congr 1
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun y => ?_
  simp only [Equiv.coe_addRight]
  have h1 : y + u + -u = y := add_neg_cancel_right y u
  have h2 : y + u + 3 • (-u) = y + 3 • u := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    funext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (-u i) * h5
  rw [h1, h2]

private lemma realign_trace_pow4 (ψ : F2 → ℂ) : (((realign ψ) ^ 4).trace).re = Qval ψ := by
  have hpow4 : (realign ψ) ^ 4 = (realign ψ) ^ 2 * ((realign ψ) ^ 2)ᴴ := by
    have hh : ((realign ψ) ^ 2)ᴴ = (realign ψ) ^ 2 := by
      rw [sq, Matrix.conjTranspose_mul, (realign_isHermitian ψ).eq]
    rw [hh, ← pow_add]
  have horth (A : Matrix F2 F2 ℂ) :
      (∑ u : F2, ∑ v : F2, ‖∑ s : F2, A s (s + u) * χ (dot v (s + 3 • u))‖ ^ 2) =
        25 * ((A * Aᴴ).trace).re := by
    have hrow (u : F2) :
        (∑ v : F2, ‖∑ s : F2, A s (s + u) * χ (dot v (s + 3 • u))‖ ^ 2) =
          25 * ∑ s : F2, ‖A s (s + u)‖ ^ 2 := by
      have hfac (v : F2) :
          ‖∑ s : F2, A s (s + u) * χ (dot v (s + 3 • u))‖ ^ 2 =
            ‖∑ s : F2, A s (s + u) * χ (dot v s)‖ ^ 2 := by
        have heq : (∑ s : F2, A s (s + u) * χ (dot v (s + 3 • u))) =
            χ (dot v (3 • u)) * ∑ s : F2, A s (s + u) * χ (dot v s) := by
          rw [mul_sum]
          exact sum_congr rfl fun s _ => by rw [dot_add_right, chi_add]; ring
        rw [heq, norm_mul, norm_chi, one_mul]
      simp_rw [hfac]; exact parseval2D (fun s => A s (s + u))
    simp_rw [hrow, ← mul_sum]; congr 1; rw [sum_comm]
    have htr : ((A * Aᴴ).trace).re = ∑ s : F2, ∑ t : F2, ‖A s t‖ ^ 2 := by
      change (∑ s : F2, ∑ t : F2, A s t * star (A s t)).re = _
      simp_rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
        Complex.ofReal_re]
    rw [htr]
    exact sum_congr rfl fun s _ => Fintype.sum_equiv (Equiv.addLeft s) _ _ fun _ => rfl
  have h1 := horth ((realign ψ) ^ 2)
  rw [← hpow4] at h1
  simp_rw [realign_sq_weyl, norm_mul, mul_pow, norm_sq_Hsym] at h1
  have hpair (u v : F2) :
      weylPow ψ (2 • u, -v) * weylPow ψ (-u, -(2 • v)) =
        weylPow ψ (u, 2 • v) * weylPow ψ (2 • (u, 2 • v)) := by
    have hneg : (-u, -(2 • v)) = -((u, 2 • v) : F4) := rfl
    have h2 : (2 • u, -v) = (2 : ℕ) • ((u, 2 • v) : F4) := by
      refine Prod.ext rfl ?_
      funext i; simp only [Pi.neg_apply, Prod.smul_snd, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
      exact (by decide : ∀ x : ZMod 5, -x = 2 * (2 * x)) (v i)
    rw [hneg, weylPow_neg, h2, mul_comm]
  have hsum_eq : (∑ u : F2, ∑ v : F2, weylPow ψ (2 • u, -v) * weylPow ψ (-u, -(2 • v))) =
      ∑ a : F4, weylPow ψ a * weylPow ψ (2 • a) := by
    simp_rw [hpair]
    rw [← Fintype.sum_prod_type (f := fun p : F4 => weylPow ψ (p.1, 2 • p.2) * weylPow ψ (2 • (p.1, 2 • p.2)))]
    exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl F2) mul2F2) _
      (fun a : F4 => weylPow ψ a * weylPow ψ (2 • a)) fun _ => rfl
  rw [hsum_eq] at h1
  unfold Qval; linarith

private lemma Qval_le_pur (ψ : F2 → ℂ) : Qval ψ ≤ pur ψ := by
  have hbij : (∑ a : F4, weylPow ψ (2 • a) ^ 2) = ∑ a : F4, weylPow ψ a ^ 2 :=
    Fintype.sum_equiv (Equiv.prodCongr mul2F2 mul2F2) _ (fun a => weylPow ψ a ^ 2) fun _ => rfl
  have hnn : 0 ≤ ∑ a : F4, (weylPow ψ a - weylPow ψ (2 • a)) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ a : F4, (weylPow ψ a - weylPow ψ (2 • a)) ^ 2 =
      2 * ∑ a : F4, weylPow ψ a ^ 2 - 2 * ∑ a : F4, weylPow ψ a * weylPow ψ (2 • a) := by
    have hpt (a : F4) : (weylPow ψ a - weylPow ψ (2 • a)) ^ 2 =
        weylPow ψ a ^ 2 + weylPow ψ (2 • a) ^ 2 - 2 * (weylPow ψ a * weylPow ψ (2 • a)) := by ring
    simp_rw [hpt]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hbij]; ring
  have hpur : 25 * pur ψ = ∑ a : F4, weylPow ψ a ^ 2 := by
    rw [Fintype.sum_prod_type]; unfold pur weylPow; ring
  unfold Qval; linarith

/-! ### 3. Mana bound, `3 × 3` Hankel cubic moment bound, and sharp Wigner floor -/

private lemma wigner_negativity_lower (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : wignerNeg ψ ≤ 225 / 7) : 49 / 625 ≤ pur ψ := by
  have h2 := wignerVal_sum_sq ψ hn
  have h4 := wignerVal_sum_pow4_eq_pur ψ
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F4)
    (fun r => Real.sqrt |wignerVal ψ r|)
    (fun r => Real.sqrt |wignerVal ψ r| * |wignerVal ψ r|)
  have h1l : (∑ r : F4, Real.sqrt |wignerVal ψ r| * (Real.sqrt |wignerVal ψ r| * |wignerVal ψ r|)) = 25 := by
    rw [← h2]; refine sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
  have h1r1 : (∑ r : F4, Real.sqrt |wignerVal ψ r| ^ 2) = wignerL1 ψ :=
    sum_congr rfl fun r _ => Real.sq_sqrt (abs_nonneg _)
  have h1r2 : (∑ r : F4, (Real.sqrt |wignerVal ψ r| * |wignerVal ψ r|) ^ 2) =
      ∑ r : F4, |wignerVal ψ r| ^ 3 :=
    sum_congr rfl fun r _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
  rw [h1l, h1r1, h1r2] at hcs1
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F4)
    (fun r => |wignerVal ψ r|) (fun r => |wignerVal ψ r| ^ 2)
  have h2l : (∑ r : F4, |wignerVal ψ r| * |wignerVal ψ r| ^ 2) = ∑ r : F4, |wignerVal ψ r| ^ 3 :=
    sum_congr rfl fun r _ => by ring
  have h2r1 : (∑ r : F4, |wignerVal ψ r| ^ 2) = 25 := by
    rw [← h2]; exact sum_congr rfl fun r _ => sq_abs _
  have h2r2 : (∑ r : F4, (|wignerVal ψ r| ^ 2) ^ 2) = 25 * pur ψ := by
    rw [← h4]; exact sum_congr rfl fun r _ => by rw [sq_abs]; ring
  rw [h2l, h2r1, h2r2] at hcs2
  have hl1_eq : wignerL1 ψ = 25 + 2 * wignerNeg ψ := by
    have hpt (r : F4) : |wignerVal ψ r| = wignerVal ψ r + 2 * max (-wignerVal ψ r) 0 := by
      by_cases hr : 0 ≤ wignerVal ψ r
      · rw [abs_of_nonneg hr, max_eq_right (by linarith)]; ring
      · push Not at hr; rw [abs_of_neg hr, max_eq_left (by linarith)]; ring
    unfold wignerL1 wignerNeg
    simp_rw [hpt, sum_add_distrib, ← mul_sum, wignerVal_sum ψ hn]
  have hl1_le : wignerL1 ψ ≤ 625 / 7 := by linarith
  have hl1_nn : 0 ≤ wignerL1 ψ := sum_nonneg fun _ _ => abs_nonneg _
  have hs3_nn : 0 ≤ ∑ r : F4, |wignerVal ψ r| ^ 3 := sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) 3
  have hp_nn : 0 ≤ pur ψ := by
    have hnn : 0 ≤ ∑ r : F4, wignerVal ψ r ^ 4 := sum_nonneg fun _ _ => by positivity
    linarith
  have hm : 625 ≤ wignerL1 ψ ^ 2 * pur ψ := by nlinarith only [hcs1, hcs2, hl1_nn, hs3_nn]
  have hsq : wignerL1 ψ ^ 2 ≤ (625 / 7 : ℝ) ^ 2 := by nlinarith only [hl1_nn, hl1_le]
  nlinarith only [hm, hsq, hp_nn]

private lemma herm_trace_pow_eq_sum_eigenvalues {A : Matrix F2 F2 ℂ} (hA : A.IsHermitian) (n : ℕ) :
    ((A ^ n).trace).re = ∑ i : F2, (hA.eigenvalues i) ^ n := by
  let U : Matrix F2 F2 ℂ := (hA.eigenvectorUnitary : Matrix F2 F2 ℂ)
  have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have hUU : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hpow : ∀ k : ℕ, A ^ k = U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) * Uᴴ := by
    intro k
    induction k with
    | zero =>
      have hU1 : U * Uᴴ = 1 := by
        have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
        simpa [U, Matrix.star_eq_conjTranspose] using h
      simp [hU1]
    | succ k ih =>
      conv_lhs => rw [pow_succ, ih]; arg 2; rw [hspec]
      calc
        U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ)
            = U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) *
              Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) * Uᴴ := by
              rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ (k + 1) : ℝ) : ℂ)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hdiag : (fun i : F2 => ((hA.eigenvalues i ^ k : ℝ) : ℂ) * (hA.eigenvalues i : ℂ)) =
                  (fun i : F2 => ((hA.eigenvalues i ^ (k + 1) : ℝ) : ℂ)) := by
                funext i; push_cast; rw [pow_succ]
              rw [hdiag]
  rw [hpow n, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_re _

private lemma Qval_ge_hankel_M3 (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (25 * wignerM3 ψ ^ 2 - 2 * wignerM3 ψ + 1) / 24 ≤ Qval ψ := by
  let hC := realign_isHermitian ψ
  let lam : F2 → ℝ := hC.eigenvalues
  have h1 : ∑ i : F2, lam i = 1 := by
    have hpow := herm_trace_pow_eq_sum_eigenvalues hC 1
    rw [pow_one, realign_trace ψ hn, Complex.one_re] at hpow
    simpa [lam] using hpow.symm
  have h2 : ∑ i : F2, lam i ^ 2 = 1 := by
    have hpow := herm_trace_pow_eq_sum_eigenvalues hC 2
    rw [realign_trace_sq ψ hn, Complex.one_re] at hpow
    simpa [lam] using hpow.symm
  have h3 : ∑ i : F2, lam i ^ 3 = wignerM3 ψ := by
    have hpow := herm_trace_pow_eq_sum_eigenvalues hC 3
    rw [realign_trace_cube_eq_wigner_cube ψ] at hpow
    simpa [lam] using hpow.symm
  have h4 : ∑ i : F2, lam i ^ 4 = Qval ψ := by
    have hpow := herm_trace_pow_eq_sum_eigenvalues hC 4
    rw [realign_trace_pow4 ψ] at hpow
    simpa [lam] using hpow.symm
  have hsq_nn : 0 ≤ ∑ i : F2, (24 * lam i ^ 2 - (25 * wignerM3 ψ - 1) * lam i + (wignerM3 ψ - 1)) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hcard : (∑ _i : F2, (1 : ℝ)) = 25 := by simp [F2, ZMod.card]
  have hexp :
      (∑ i : F2, (24 * lam i ^ 2 - (25 * wignerM3 ψ - 1) * lam i + (wignerM3 ψ - 1)) ^ 2) =
      576 * (∑ i : F2, lam i ^ 4) -
      48 * (25 * wignerM3 ψ - 1) * (∑ i : F2, lam i ^ 3) +
      ((25 * wignerM3 ψ - 1) ^ 2 + 48 * (wignerM3 ψ - 1)) * (∑ i : F2, lam i ^ 2) -
      2 * (25 * wignerM3 ψ - 1) * (wignerM3 ψ - 1) * (∑ i : F2, lam i) +
      (wignerM3 ψ - 1) ^ 2 * (∑ _i : F2, (1 : ℝ)) := by
    have hpt (i : F2) :
        (24 * lam i ^ 2 - (25 * wignerM3 ψ - 1) * lam i + (wignerM3 ψ - 1)) ^ 2 =
        576 * lam i ^ 4 -
        48 * (25 * wignerM3 ψ - 1) * lam i ^ 3 +
        ((25 * wignerM3 ψ - 1) ^ 2 + 48 * (wignerM3 ψ - 1)) * lam i ^ 2 -
        2 * (25 * wignerM3 ψ - 1) * (wignerM3 ψ - 1) * lam i +
        (wignerM3 ψ - 1) ^ 2 * 1 := by ring
    simp_rw [hpt]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hexp, h1, h2, h3, h4, hcard] at hsq_nn
  linarith

private lemma wignerM3_of_floor (ψ : F2 → ℂ) (hn : IsNormalized ψ) (δ : ℝ)
    (hfloor : ∀ r : F4, -δ ≤ wignerVal ψ r) :
    (1 + δ) ^ 2 ≤ (1 + 25 * δ) * (wignerM3 ψ + δ) := by
  have hnn (r : F4) : 0 ≤ wignerVal ψ r + δ := by linarith [hfloor r]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F4)
    (fun r => Real.sqrt (wignerVal ψ r + δ))
    (fun r => wignerVal ψ r * Real.sqrt (wignerVal ψ r + δ))
  have hl : (∑ r : F4, Real.sqrt (wignerVal ψ r + δ) *
      (wignerVal ψ r * Real.sqrt (wignerVal ψ r + δ))) = 25 * (1 + δ) := by
    have hpt (r : F4) : Real.sqrt (wignerVal ψ r + δ) *
        (wignerVal ψ r * Real.sqrt (wignerVal ψ r + δ)) =
        wignerVal ψ r ^ 2 + δ * wignerVal ψ r := by
      have hs := Real.mul_self_sqrt (hnn r)
      calc
        Real.sqrt (wignerVal ψ r + δ) * (wignerVal ψ r * Real.sqrt (wignerVal ψ r + δ))
            = wignerVal ψ r * (Real.sqrt (wignerVal ψ r + δ) * Real.sqrt (wignerVal ψ r + δ)) := by ring
        _ = wignerVal ψ r * (wignerVal ψ r + δ) := by rw [hs]
        _ = wignerVal ψ r ^ 2 + δ * wignerVal ψ r := by ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum, wignerVal_sum ψ hn, wignerVal_sum_sq ψ hn]; ring
  have hr1 : (∑ r : F4, Real.sqrt (wignerVal ψ r + δ) ^ 2) = 25 * (1 + 25 * δ) := by
    have hcard : (∑ _r : F4, δ) = 625 * δ := by simp [F4, F2, ZMod.card, nsmul_eq_mul]
    simp_rw [Real.sq_sqrt (hnn _), sum_add_distrib, wignerVal_sum ψ hn, hcard]; ring
  have hr2 : (∑ r : F4, (wignerVal ψ r * Real.sqrt (wignerVal ψ r + δ)) ^ 2) =
      25 * (wignerM3 ψ + δ) := by
    have hpt (r : F4) : (wignerVal ψ r * Real.sqrt (wignerVal ψ r + δ)) ^ 2 =
        wignerVal ψ r ^ 3 + δ * wignerVal ψ r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hnn r)]; ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum, wignerVal_sum_sq ψ hn]
    unfold wignerM3; ring
  rw [hl, hr1, hr2] at hcs
  linarith

private lemma wignerM3_of_cap (ψ : F2 → ℂ) (hn : IsNormalized ψ) (M : ℝ)
    (hcap : ∀ r : F4, wignerVal ψ r ≤ M) :
    (M - 1) ^ 2 ≤ (25 * M - 1) * (M - wignerM3 ψ) := by
  have hnn (r : F4) : 0 ≤ M - wignerVal ψ r := sub_nonneg.mpr (hcap r)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F4)
    (fun r => Real.sqrt (M - wignerVal ψ r))
    (fun r => wignerVal ψ r * Real.sqrt (M - wignerVal ψ r))
  have hl : (∑ r : F4, Real.sqrt (M - wignerVal ψ r) *
      (wignerVal ψ r * Real.sqrt (M - wignerVal ψ r))) = 25 * (M - 1) := by
    have hpt (r : F4) : Real.sqrt (M - wignerVal ψ r) *
        (wignerVal ψ r * Real.sqrt (M - wignerVal ψ r)) =
        M * wignerVal ψ r - wignerVal ψ r ^ 2 := by
      have hs := Real.mul_self_sqrt (hnn r)
      calc
        Real.sqrt (M - wignerVal ψ r) * (wignerVal ψ r * Real.sqrt (M - wignerVal ψ r))
            = wignerVal ψ r * (Real.sqrt (M - wignerVal ψ r) * Real.sqrt (M - wignerVal ψ r)) := by ring
        _ = wignerVal ψ r * (M - wignerVal ψ r) := by rw [hs]
        _ = M * wignerVal ψ r - wignerVal ψ r ^ 2 := by ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum, wignerVal_sum ψ hn, wignerVal_sum_sq ψ hn]; ring
  have hr1 : (∑ r : F4, Real.sqrt (M - wignerVal ψ r) ^ 2) = 25 * (25 * M - 1) := by
    have hcard : (∑ _r : F4, M) = 625 * M := by simp [F4, F2, ZMod.card, nsmul_eq_mul]
    simp_rw [Real.sq_sqrt (hnn _), sum_sub_distrib, wignerVal_sum ψ hn, hcard]; ring
  have hr2 : (∑ r : F4, (wignerVal ψ r * Real.sqrt (M - wignerVal ψ r)) ^ 2) =
      25 * (M - wignerM3 ψ) := by
    have hpt (r : F4) : (wignerVal ψ r * Real.sqrt (M - wignerVal ψ r)) ^ 2 =
        M * wignerVal ψ r ^ 2 - wignerVal ψ r ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (hnn r)]; ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum, wignerVal_sum_sq ψ hn]
    unfold wignerM3; ring
  rw [hl, hr1, hr2] at hcs
  linarith

/-- Exact bijection identifying the target Wigner convention `w(r₀, r₁)` with `wignerVal ψ`. -/
private lemma w_eq_wignerVal (ψ : F2 → ℂ) (u v : F2) :
    (∑ x : F2, star (ψ (2 • u - x)) * ω ^ (dot (-v) (2 • x - 2 • u)).val * ψ x).re =
      wignerVal ψ (u, v) := by
  unfold wignerVal χ
  congr 1
  refine Fintype.sum_equiv (Equiv.subLeft (2 • u)) _ _ fun x => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  have hph : dot (-v) (2 • x - 2 • u) = dot (2 • v) (2 • u - x - u) := by
    simp only [dot, Fin.sum_univ_two, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hph]

theorem proof_H1 : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1_H1_R1.H1 := by
  intro ψ hn w M₃ N_w hdisj
  let e : F4 ≃ F4 := Equiv.prodCongr mul2F2 (Equiv.neg F2)
  have hwe (r : F4) : w (e r).1 (e r).2 = wignerVal ψ r := by
    rcases r with ⟨u, v⟩; exact w_eq_wignerVal ψ u v
  have hN_eq : N_w = wignerNeg ψ := by
    dsimp only [N_w, wignerNeg]
    rw [← Fintype.sum_prod_type (f := fun p : F4 => max (-w p.1 p.2) 0)]
    exact (Fintype.sum_equiv e (fun r => max (-wignerVal ψ r) 0)
      (fun p => max (-w p.1 p.2) 0) fun r => by rw [hwe r]).symm
  have hM_eq : M₃ = wignerM3 ψ := by
    dsimp only [M₃, wignerM3]; congr 1
    rw [← Fintype.sum_prod_type (f := fun p : F4 => w p.1 p.2 ^ 3)]
    exact (Fintype.sum_equiv e (fun r => wignerVal ψ r ^ 3)
      (fun p => w p.1 p.2 ^ 3) fun r => by rw [hwe r]).symm
  have hpur_eq : pur ψ = purity ψ := by
    unfold pur purity
    congr 1
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [← hpur_eq]
  have hQ : (25 * wignerM3 ψ ^ 2 - 2 * wignerM3 ψ + 1) / 24 ≤ pur ψ :=
    (Qval_ge_hankel_M3 ψ hn).trans (Qval_le_pur ψ)
  have hfac : (25 * wignerM3 ψ ^ 2 - 2 * wignerM3 ψ + 1) / 24 - 49 / 625 =
      (125 * wignerM3 ψ - 29) * (125 * wignerM3 ψ + 19) / 15000 := by ring
  rcases hdisj with hN | hMlo | hMhi | hfloor | hcap
  · rw [hN_eq] at hN; exact wigner_negativity_lower ψ hn hN
  · rw [hM_eq] at hMlo; nlinarith only [hQ, hfac, hMlo]
  · rw [hM_eq] at hMhi; nlinarith only [hQ, hfac, hMhi]
  · have hfl : ∀ r : F4, -((Real.sqrt 105 - 5) / 50) ≤ wignerVal ψ r := fun r => by
      rw [← hwe r]; linarith [hfloor (e r).1 (e r).2]
    set δ := (Real.sqrt 105 - 5) / 50
    have hsq105 : Real.sqrt 105 ^ 2 = 105 := Real.sq_sqrt (by norm_num)
    have hs_pos : 0 < Real.sqrt 105 := Real.sqrt_pos.mpr (by norm_num)
    have hδ_pos : 0 < δ := by
      have : 5 < Real.sqrt 105 := by nlinarith
      dsimp only [δ]; linarith
    have hδ_quad : 125 * δ ^ 2 + 25 * δ - 4 = 0 := by
      dsimp only [δ]; nlinarith [hsq105]
    have hm := wignerM3_of_floor ψ hn δ hfl
    have hM29 : 29 / 125 ≤ wignerM3 ψ := by
      have h1 : 0 < 1 + 25 * δ := by linarith
      have hid : (1 + δ) ^ 2 - (1 + 25 * δ) * (29 / 125 + δ) =
          -(24 / 125) * (125 * δ ^ 2 + 25 * δ - 4) := by ring
      rw [hδ_quad, mul_zero] at hid
      nlinarith
    nlinarith only [hQ, hfac, hM29]
  · have hcp : ∀ r : F4, wignerVal ψ r ≤ (Real.sqrt 145 - 5) / 50 := fun r => by
      rw [← hwe r]; exact hcap (e r).1 (e r).2
    set M := (Real.sqrt 145 - 5) / 50
    have hsq145 : Real.sqrt 145 ^ 2 = 145 := Real.sq_sqrt (by norm_num)
    have hs_pos : 0 < Real.sqrt 145 := Real.sqrt_pos.mpr (by norm_num)
    have hM_gt : 1 / 25 < M := by
      have : (7 : ℝ) < Real.sqrt 145 := by nlinarith
      dsimp only [M]; linarith
    have hM_quad : 125 * M ^ 2 + 25 * M - 6 = 0 := by
      dsimp only [M]; nlinarith [hsq145]
    have hm := wignerM3_of_cap ψ hn M hcp
    have hM19 : wignerM3 ψ ≤ -19 / 125 := by
      have h1 : 0 < 25 * M - 1 := by linarith
      have hid : (25 * M - 1) * (M + 19 / 125) - (M - 1) ^ 2 =
          (24 / 125) * (125 * M ^ 2 + 25 * M - 6) := by ring
      rw [hM_quad, mul_zero] at hid
      nlinarith
    nlinarith only [hQ, hfac, hM19]

end OMA.P_two_ququint_maximal_stabilizer_entropy_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H3_R1_H1_R1.H1 :=
  OMA.P_two_ququint_maximal_stabilizer_entropy_R1_H3_R1_H1_R1_H1.proof_H1
