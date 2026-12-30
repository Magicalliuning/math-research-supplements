import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R2
import Mathlib

/-!
# An exterior variational test on the 600 largest Weyl powers
Credit: Liuning Peng (@Magicalliuning), with OpenAI Codex and Antigravity (Gemini Neon XHigh).
Source: Knipfer et al., arXiv:2607.07197, (59). Parent by @TheBeems.
Related to the rounding argument of @rough93 (#2615459), the extremal profiles
in #3352806 and the R2.H1 expansion by @longvvy (#388642).
Here the measure of smallness is the total on any 24 labels. No rounding
hypothesis on the other 600 labels or prior choice of a stabilizer basis.

H1 asks for self-duality and a Fourier projection inequality for an arbitrary
set of 25 phase-space points. H2 is pure finite symplectic incidence geometry.
H3 is the remaining analytic problem. Once a set of 24 smallest powers is
identified, the score itself reads only the other powers. It permits an arbitrary
real test vector. The projection and incidence steps leave a strictly positive
small-set mass and force commutation whenever that mass is at most 19/1875.
-/
namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R2
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset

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

set_option maxHeartbeats 2400000 in
private lemma row_sum_sq (ψ : F2 → ℂ) (u : F2) :
    (∑ v : F2, (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2) =
      25 * ∑ w : F2, ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) *
        (ψ (x + u) * star (ψ x))‖ ^ 2 := by
  let χ : ZMod 5 → ℂ := fun a => ω ^ a.val
  have chi_add (a b : ZMod 5) : χ (a + b) = χ a * χ b := by
    unfold χ
    rw [ZMod.val_add, ← pow_add]
    have hdiv : a.val + b.val = 5 * ((a.val + b.val) / 5) + (a.val + b.val) % 5 :=
      (Nat.div_add_mod (a.val + b.val) 5).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, omega_pow_five, one_pow, one_mul]

  have chi_zero : χ 0 = 1 := by simp [χ]

  have norm_chi (a : ZMod 5) : ‖χ a‖ = 1 := by simp [χ, norm_omega]

  have star_chi (a : ZMod 5) : star (χ a) = χ (-a) := by
    have h1 : χ a * star (χ a) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', norm_chi]; simp
    have h2 : χ a * χ (-a) = 1 := by
      rw [← chi_add, add_neg_cancel, chi_zero]
    have hne : χ a ≠ 0 := by
      intro h0; have := norm_chi a; simp [h0] at this
    exact mul_left_cancel₀ hne (h1.trans h2.symm)

  have chi_ne_one {a : ZMod 5} (ha : a ≠ 0) : χ a ≠ 1 := by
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

  have sum_chi_zmod (a : ZMod 5) :
      (∑ x : ZMod 5, χ (a * x)) = if a = 0 then 5 else 0 := by
    split_ifs with h
    · subst h; simp [chi_zero, ZMod.card]
    · have hshift : χ a * ∑ x : ZMod 5, χ (a * x) = ∑ x : ZMod 5, χ (a * x) := by
        rw [mul_sum]
        refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod 5)) _ _ fun x => ?_
        simp only [Equiv.coe_addLeft, ← chi_add]; congr 1; ring
      have hmul0 : (χ a - 1) * ∑ x : ZMod 5, χ (a * x) = 0 := by
        linear_combination hshift
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr (chi_ne_one h))

  let f2Equiv : F2 ≃ ZMod 5 × ZMod 5 := {
    toFun x := (x 0, x 1)
    invFun p := ![p.1, p.2]
    left_inv x := by funext i; fin_cases i <;> rfl
    right_inv p := by rcases p with ⟨a, b⟩; rfl }

  have dot_sub_right (v x y : F2) : dot v (x - y) = dot v x - dot v y := by
    simp [dot, mul_sub, Finset.sum_sub_distrib]

  have sum_chi_dot (z : F2) :
      (∑ v : F2, χ (dot v z)) = if z = 0 then 25 else 0 := by
    have hsplit : (∑ v : F2, χ (dot v z)) =
        (∑ v0 : ZMod 5, χ (z 0 * v0)) * (∑ v1 : ZMod 5, χ (z 1 * v1)) := by
      calc
        ∑ v : F2, χ (dot v z)
            = ∑ p : ZMod 5 × ZMod 5, χ (z 0 * p.1) * χ (z 1 * p.2) := by
              refine Fintype.sum_equiv f2Equiv _ _ fun v => ?_
              simp only [f2Equiv, dot, Fin.sum_univ_two, chi_add]
              rw [mul_comm (v 0), mul_comm (v 1)]
              rfl
        _ = ∑ v0 : ZMod 5, ∑ v1 : ZMod 5, χ (z 0 * v0) * χ (z 1 * v1) := Fintype.sum_prod_type _
        _ = (∑ v0 : ZMod 5, χ (z 0 * v0)) * (∑ v1 : ZMod 5, χ (z 1 * v1)) := by
              rw [sum_mul]; refine sum_congr rfl fun v0 _ => (mul_sum _ _ _).symm
    rw [hsplit, sum_chi_zmod, sum_chi_zmod]
    by_cases hz : z = 0
    · subst hz; simp; norm_num
    · rw [if_neg hz]
      by_cases h0 : z 0 = 0
      · have h1 : z 1 ≠ 0 := by
          intro h1; apply hz; funext i; fin_cases i <;> simpa using ‹_›
        simp [h0, h1]
      · simp [h0]

  have parseval2D (g : F2 → ℂ) :
      (∑ v : F2, ‖∑ w : F2, g w * χ (dot v w)‖ ^ 2) = 25 * ∑ w : F2, ‖g w‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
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
            simp_rw [sum_chi_dot, sub_eq_zero]
            simp [mul_ite, mul_sum, mul_comm]

  let h : F2 → ℂ := fun x => star (ψ (x + u)) * ψ x
  let g : F2 → ℂ := fun w => ∑ x : F2, h (x + w) * star (h x)
  have hr (v : F2) :
      ((‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2 : ℝ) : ℂ) =
        ∑ w : F2, g w * χ (dot v w) := by
    have h1 : (∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x) =
        ∑ x : F2, h x * χ (dot v x) :=
      sum_congr rfl fun x _ => by dsimp only [h, χ]; ring
    rw [h1, Complex.ofReal_pow, ← Complex.mul_conj']
    rw [← Complex.star_def, star_sum, sum_mul]
    calc
      (∑ y : F2, h y * χ (dot v y) * ∑ x : F2, star (h x * χ (dot v x)))
          = ∑ x : F2, ∑ y : F2, h y * star (h x) * χ (dot v (y - x)) := by
            rw [sum_comm]
            refine sum_congr rfl fun x _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun y _ => ?_
            rw [star_mul, star_chi, dot_sub_right, sub_eq_add_neg, chi_add]; ring
      _ = ∑ x : F2, ∑ w : F2, h (x + w) * star (h x) * χ (dot v w) := by
            refine sum_congr rfl fun x _ => ?_
            refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun w => ?_).symm
            simp only [Equiv.coe_addLeft, add_sub_cancel_left]
      _ = ∑ w : F2, g w * χ (dot v w) := by
            rw [sum_comm]
            refine sum_congr rfl fun w _ => ?_
            dsimp only [g]; rw [sum_mul]
  have hnorm (v : F2) :
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2 =
        ‖∑ w : F2, g w * χ (dot v w)‖ ^ 2 := by
    rw [← hr v, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp_rw [hnorm, parseval2D g]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  congr 2
  refine sum_congr rfl fun x _ => ?_
  dsimp only [h]; rw [star_mul, star_star]; ring

private lemma sum_C_all (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ u : F2, ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) = 1 := by
  rw [sum_comm]
  have h1 : (∑ x : F2, ∑ u : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) =
      (∑ x : F2, ‖ψ x‖ ^ 2) * (∑ y : F2, ‖ψ y‖ ^ 2) := by
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, mul_comm]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  rw [h1, show ∑ x : F2, ‖ψ x‖ ^ 2 = 1 from hn, one_mul]

/-- Exact Parseval identity linking `purity ψ` to `(D, V, E)` on `R2.H2.R1.H3.R1.H3`. -/
private lemma purity_sub_49_625_eq (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    let S := (univ : Finset F2).erase 0
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let V := 2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2)
    let D := 13 / 12 * (c - 1 / 25) * (37 / 325 - c)
    let E := ∑ u ∈ S, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2
    (1 / 25 : ℝ) * (∑ u : F2, ∑ v : F2,
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2) - 49 / 625 =
      E + V - D := by
  intro S C c V D E
  simp_rw [row_sum_sq]
  have hfac : (1 / 25 : ℝ) * (∑ u : F2, 25 * ∑ w : F2,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2) =
      ∑ u : F2, ∑ w : F2,
        ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
    rw [← mul_sum]; ring
  rw [hfac]
  have hnorm_C (u : F2) :
      ‖∑ x : F2, star (ψ (x + 0 + u)) * ψ (x + 0) * (ψ (x + u) * star (ψ x))‖ ^ 2 = C u ^ 2 := by
    have hpt (x : F2) : star (ψ (x + 0 + u)) * ψ (x + 0) * (ψ (x + u) * star (ψ x)) =
        ((‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [add_zero]
      have ha : star (ψ (x + u)) * ψ (x + u) = ((‖ψ (x + u)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      have hb : ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [Complex.ofReal_mul]; linear_combination (ψ x * star (ψ x)) * ha + ((‖ψ (x + u)‖ ^ 2 : ℝ) : ℂ) * hb
    simp_rw [hpt, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl
  have hnorm_Cw (w : F2) :
      ‖∑ x : F2, star (ψ (x + w + 0)) * ψ (x + w) * (ψ (x + 0) * star (ψ x))‖ ^ 2 = C w ^ 2 := by
    have hpt (x : F2) : star (ψ (x + w + 0)) * ψ (x + w) * (ψ (x + 0) * star (ψ x)) =
        ((‖ψ (x + w)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [add_zero, add_zero]
      have ha : star (ψ (x + w)) * ψ (x + w) = ((‖ψ (x + w)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      have hb : ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [Complex.ofReal_mul]; linear_combination (ψ x * star (ψ x)) * ha + ((‖ψ (x + w)‖ ^ 2 : ℝ) : ℂ) * hb
    simp_rw [hpt, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl
  have hsplit : (∑ u : F2, ∑ w : F2,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2) =
      c ^ 2 + 2 * (∑ u ∈ S, C u ^ 2) + E := by
    rw [← add_sum_erase _ _ (mem_univ (0 : F2))]
    have hu0 : (∑ w : F2, ‖∑ x : F2, star (ψ (x + w + 0)) * ψ (x + w) * (ψ (x + 0) * star (ψ x))‖ ^ 2) =
        c ^ 2 + ∑ w ∈ S, C w ^ 2 := by
      rw [← add_sum_erase _ _ (mem_univ (0 : F2))]
      simp_rw [hnorm_Cw]; rfl
    have hus : (∑ u ∈ S, ∑ w : F2,
        ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2) =
        (∑ u ∈ S, C u ^ 2) + E := by
      have hrow (u : F2) : (∑ w : F2,
          ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2) =
          C u ^ 2 + ∑ w ∈ S,
            ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
        rw [← add_sum_erase _ _ (mem_univ (0 : F2)), hnorm_C u]
      simp_rw [hrow, sum_add_distrib]; rfl
    rw [hu0, hus]; ring
  have hsumS : ∑ u ∈ S, C u = 1 - c := by
    have h := sum_C_all ψ hn
    rw [← add_sum_erase _ _ (mem_univ (0 : F2))] at h
    change c + ∑ u ∈ S, C u = 1 at h
    linarith only [h]
  have hcardS : (S.card : ℝ) = 24 := by
    have : S.card = 24 := by simp [S, F2, ZMod.card]
    exact_mod_cast this
  have hV_id : 2 * (∑ u ∈ S, C u ^ 2) = V + (1 - c) ^ 2 / 12 := by
    have hexp : ∑ u ∈ S, (C u - (1 - c) / 24) ^ 2 =
        (∑ u ∈ S, C u ^ 2) - 2 * ((1 - c) / 24) * (∑ u ∈ S, C u) + S.card * ((1 - c) / 24) ^ 2 := by
      calc
        ∑ u ∈ S, (C u - (1 - c) / 24) ^ 2
            = ∑ u ∈ S, (C u ^ 2 - 2 * ((1 - c) / 24) * C u + ((1 - c) / 24) ^ 2) :=
              sum_congr rfl fun u _ => by ring
        _ = (∑ u ∈ S, C u ^ 2) - ∑ u ∈ S, 2 * ((1 - c) / 24) * C u +
              ∑ _u ∈ S, ((1 - c) / 24) ^ 2 := by rw [sum_add_distrib, sum_sub_distrib]
        _ = _ := by rw [← mul_sum, sum_const, nsmul_eq_mul]
    rw [hsumS, hcardS] at hexp
    dsimp only [V]
    linarith only [hexp]
  rw [hsplit, hV_id]
  dsimp only [D]
  ring

def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let r := fun a : F2 × F2 => ‖∑ x, star (ψ (x + a.1)) * ω ^ (dot a.2 x).val * ψ x‖ ^ 2
    let K := fun a b : F2 × F2 => (ω ^ (dot a.1 b.2 - dot a.2 b.1).val).re
    (∀ a, ∑ b, K a b * r b = 25 * r a) ∧
    ∀ Z : Finset (F2 × F2), 0 ∈ Z → Z.card = 25 →
      ∑ a ∈ Z, ∑ b ∈ Z, (1 - K a b) ≤
        781250 * (purity ψ - 49 / 625) + 2500 * ∑ a ∈ Z.erase 0, r a

def H2 : Prop :=
  ∀ Z : Finset (F2 × F2), 0 ∈ Z → Z.card = 25 →
    let s := fun a b : F2 × F2 => dot a.1 b.2 - dot a.2 b.1
    (∃ a ∈ Z, ∃ b ∈ Z, s a b ≠ 0) →
      76 / 3 ≤ ∑ a ∈ Z, ∑ b ∈ Z, (1 - (ω ^ (s a b).val).re)

def H3 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let r := fun a : F2 × F2 => ‖∑ x, star (ψ (x + a.1)) * ω ^ (dot a.2 x).val * ψ x‖ ^ 2
    let s := fun a b : F2 × F2 => dot a.1 b.2 - dot a.2 b.1
    let K := fun a b => (ω ^ (s a b).val).re
    ∀ A : Finset (F2 × F2), 0 ∉ A → A.card = 24 →
      let q := ∑ a ∈ A, r a
      let Z := insert (0 : F2 × F2) A
      let B := univ \ A
      (∀ T : Finset (F2 × F2), 0 ∉ T → T.card = 24 → q ≤ ∑ t ∈ T, r t) →
      0 < q →
      (∑ a ∈ Z, ∑ b ∈ Z, (1 - K a b)) < 2500 * q →
      (q ≤ 19 / 1875 → ∀ a ∈ Z, ∀ b ∈ Z, s a b = 0) →
      ∃ u : F2 × F2 → ℝ,
        49 / 25 ≤ (∑ b ∈ B, r b ^ 2) +
          2 * (∑ a ∈ A, u a * ∑ b ∈ B, K a b * r b) -
          ∑ a ∈ A, (25 * u a - ∑ b ∈ A, K b a * u b) ^ 2

private lemma test_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ℝ) (r u : ι → ℝ) (A : Finset ι)
    (dual : ∀ a, ∑ b, K a b * r b = 25 * r a) :
    (∑ b ∈ univ \ A, r b ^ 2) +
       2 * (∑ a ∈ A, u a * ∑ b ∈ univ \ A, K a b * r b) -
       (∑ a ∈ A, (25 * u a - ∑ b ∈ A, K b a * u b) ^ 2) ≤ ∑ b, r b ^ 2 := by
  let g := fun a => 25 * u a - ∑ b ∈ A, K b a * u b
  have he (a : ι) : (∑ b ∈ univ \ A, K a b * r b) =
      25 * r a - ∑ b ∈ A, K a b * r b := by
    rw [← dual a]
    exact eq_sub_of_add_eq (sum_sdiff (subset_univ A))
  have hmul : (∑ a ∈ A, u a * ∑ b ∈ univ \ A, K a b * r b) =
      ∑ a ∈ A, g a * r a := by
    simp only [he, g, mul_sub, sub_mul, mul_sum, sum_mul, sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hmul, ← sum_sdiff (subset_univ A) (f := fun a => r a ^ 2)]
  have hsq : 2 * (∑ a ∈ A, g a * r a) ≤ (∑ a ∈ A, g a ^ 2) + ∑ a ∈ A, r a ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun a _ => by nlinarith only [sq_nonneg (g a - r a)]
  dsimp only [g] at hsq
  linarith only [hsq]

theorem main : H1 → H2 → H3 → OMA.R_two_ququint_maximal_stabilizer_entropy_R2.H2 := by
  intro h1 h2 h3 ψ hn S C c E V D _ _ _
  let r := fun a : F2 × F2 => ‖∑ x, star (ψ (x + a.1)) * ω ^ (dot a.2 x).val * ψ x‖ ^ 2
  let s := fun a b : F2 × F2 => dot a.1 b.2 - dot a.2 b.1
  let K := fun a b => (ω ^ (s a b).val).re
  have hP : (1/25 : ℝ) * (∑ a, r a ^ 2) - 49 / 625 = E + V - D := by
    rw [Fintype.sum_prod_type]
    exact purity_sub_49_625_eq ψ hn
  have hpure : 25 * purity ψ = ∑ a, r a ^ 2 := by
    unfold purity r
    rw [Fintype.sum_prod_type]
    have he (z : ℂ) : (‖z‖ ^ 2) ^ 2 = ‖z‖ ^ 4 := by ring
    simp_rw [he]
    ring
  by_contra! hbad
  have hp : purity ψ < 49 / 625 := by linarith only [hP,hpure,hbad]
  let F := ((univ : Finset (F2 × F2)).erase 0).powersetCard 24
  have hnF : F.Nonempty := by
    apply powersetCard_nonempty.mpr
    rw [card_erase_of_mem (mem_univ _), card_univ]
    simp [F2, ZMod.card]
  obtain ⟨A,hA,hmin⟩ := F.exists_min_image (fun T => ∑ a ∈ T, r a) hnF
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
  have hz : (0 : F2 × F2) ∉ A := fun h => (mem_erase.mp (hs h)).1 rfl
  let Z := insert (0 : F2 × F2) A
  have hzZ : (0 : F2 × F2) ∈ Z := mem_insert_self _ _
  have hcZ : Z.card = 25 := by unfold Z; rw [card_insert_of_notMem hz, hc]
  have heZ : Z.erase 0 = A := erase_insert hz
  let q := ∑ a ∈ A, r a
  have hd : (∑ a ∈ Z, ∑ b ∈ Z, (1 - K a b)) < 2500 * q := by
    have h : (∑ a ∈ Z, ∑ b ∈ Z, (1 - K a b)) ≤
        781250 * (purity ψ - 49 / 625) + 2500 * ∑ a ∈ Z.erase 0, r a :=
      (h1 ψ hn).2 Z hzZ hcZ
    rw [heZ] at h
    unfold q
    linarith only [h,hp]
  have hq : 0 < q := by
    have hnK (a b : F2 × F2) : 0 ≤ 1 - K a b := by
      have hw := Complex.re_le_norm (ω ^ (s a b).val)
      rw [norm_pow, norm_omega, one_pow] at hw
      exact sub_nonneg.mpr hw
    have hnon : 0 ≤ ∑ a ∈ Z, ∑ b ∈ Z, (1 - K a b) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => hnK _ _
    linarith only [hnon,hd]
  have hcomm : q ≤ 19 / 1875 → ∀ a ∈ Z, ∀ b ∈ Z, s a b = 0 := by
    intro h a ha b hb
    by_contra hab
    have hgap : 76 / 3 ≤ ∑ a ∈ Z, ∑ b ∈ Z, (1 - K a b) :=
      h2 Z hzZ hcZ ⟨a,ha,b,hb,hab⟩
    linarith only [hd,h,hgap]
  have hm (T : Finset (F2 × F2)) (ht : 0 ∉ T) (htc : T.card = 24) :
      q ≤ ∑ a ∈ T, r a := by
    apply hmin T
    exact mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr
      ⟨fun he => ht (he ▸ hx),mem_univ x⟩,htc⟩
  obtain ⟨u,hu⟩ := h3 ψ hn A hz hc hm hq hd hcomm
  have hle : 49 / 25 ≤ ∑ a, r a ^ 2 := le_trans hu (test_bound K r u A (h1 ψ hn).1)
  linarith only [hle,hP,hbad]

end OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R2
