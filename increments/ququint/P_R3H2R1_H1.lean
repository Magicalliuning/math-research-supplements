import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1
import Mathlib

/-!
# Proof of R3.H2.R1.H1: sharp bipartite entanglement cutoff on the 3-direction target
Credit: Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh).

Proves `OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1.H1`:
for any normalized two-ququint state `ψ` with `∑_{v ≠ 0} (r ψ 0 v - 1/26)^2 < 6/4225`,
if the standard bipartite reduced purity `γ` lies outside `(29/100, 49/100)`, then the
three-direction Weyl deviation already satisfies `12/625 ≤ ∑ u ∈ A, ∑ v, (r ψ u v - 1/25)^2`.

Method:
Restrict `A` to the two disjoint axis shift lines `L₁ = {(0, u₁) : u₁ ≠ 0}` and
`L₂ = {(u₀, 0) : u₀ ≠ 0}` (200 of the 300 labels in `A × F₂`), partition each line's 100
labels into the 20 bipartite-plane entries and 80 off-plane entries, apply Cauchy-Schwarz to
all four blocks plus the `(8, 16)` partition of `S = F₂ \ {0}`, and close both regimes
`γ ≤ 29/100` (`λ = 2`) and `49/100 ≤ γ` (`λ = 3`) by exact rational S-lemma sum-of-squares
identities.
-/

namespace OMA.P_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H1
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset

private noncomputable def χ (a : ZMod 5) : ℂ := ω ^ a.val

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

private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma f2_eta (x : F2) : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl

private lemma parseval1D (f : ZMod 5 → ℂ) :
    (∑ k : ZMod 5, ‖∑ x : ZMod 5, f x * χ (k * x)‖ ^ 2) = 5 * ∑ x : ZMod 5, ‖f x‖ ^ 2 := by
  have htot : ((∑ k : ZMod 5, ‖∑ x : ZMod 5, f x * χ (k * x)‖ ^ 2 : ℝ) : ℂ) =
      ((5 * ∑ x : ZMod 5, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    calc
      ((∑ k : ZMod 5, ‖∑ x : ZMod 5, f x * χ (k * x)‖ ^ 2 : ℝ) : ℂ)
          = ∑ k : ZMod 5, (∑ x : ZMod 5, f x * χ (k * x)) *
              star (∑ y : ZMod 5, f y * χ (k * y)) := by
            rw [Complex.ofReal_sum]
            refine sum_congr rfl fun k _ => ?_
            rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      _ = ∑ k : ZMod 5, ∑ x : ZMod 5, ∑ y : ZMod 5, f x * star (f y) * χ ((x - y) * k) := by
            refine sum_congr rfl fun k _ => ?_
            rw [star_sum, sum_mul]
            refine sum_congr rfl fun x _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun y _ => ?_
            rw [star_mul, star_chi]
            calc
              f x * χ (k * x) * (χ (-(k * y)) * star (f y))
                  = f x * star (f y) * (χ (k * x) * χ (-(k * y))) := by ring
              _ = f x * star (f y) * χ ((x - y) * k) := by
                  rw [← chi_add]; congr 2; ring
      _ = ∑ x : ZMod 5, ∑ y : ZMod 5, f x * star (f y) * ∑ k : ZMod 5, χ ((x - y) * k) := by
            rw [sum_comm]
            refine sum_congr rfl fun x _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun y _ => (mul_sum _ _ _).symm
      _ = 5 * ∑ x : ZMod 5, f x * star (f x) := by
            rw [mul_sum]
            refine sum_congr rfl fun x _ => ?_
            simp_rw [sum_chi_zmod, sub_eq_zero]; simp; ring
      _ = ((5 * ∑ x : ZMod 5, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; congr 1
            refine sum_congr rfl fun x _ => ?_
            rw [Complex.star_def, Complex.mul_conj']
  exact Complex.ofReal_injective htot

private lemma dot_sub_right (v x y : F2) : dot v (x - y) = dot v x - dot v y := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

private lemma sum_chi_dot (z : F2) :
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
            rw [sum_mul]; refine sum_congr rfl fun v0 _ => by rw [mul_sum]
  rw [hsplit, sum_chi_zmod, sum_chi_zmod]
  by_cases hz : z = 0
  · subst hz; norm_num
  · rw [if_neg hz]
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra h; push Not at h; apply hz
      funext i; fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · simp [h0]
    · simp [h1]

private lemma parseval2D (g : F2 → ℂ) :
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

private noncomputable def rVal (ψ : F2 → ℂ) (u v : F2) : ℝ :=
  ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2

private lemma row_sum (ψ : F2 → ℂ) (u : F2) :
    (∑ v : F2, rVal ψ u v) = 25 * ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
  let g : F2 → ℂ := fun x => star (ψ (x + u)) * ψ x
  have h1 (v : F2) : rVal ψ u v = ‖∑ x : F2, g x * χ (dot v x)‖ ^ 2 := by
    unfold rVal; congr 2; refine sum_congr rfl fun x _ => ?_; dsimp only [g, χ]; ring
  simp_rw [h1, parseval2D g]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only [g]; rw [norm_mul, norm_star, mul_pow]

private lemma rVal_zero_zero (ψ : F2 → ℂ) (hn : IsNormalized ψ) : rVal ψ 0 0 = 1 := by
  have hx (x : F2) : star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, ZMod.val_zero, pow_zero, mul_one,
      add_zero]
    rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  unfold rVal
  simp_rw [hx]
  rw [← Complex.ofReal_sum, show ∑ x : F2, ‖ψ x‖ ^ 2 = 1 from hn]
  simp

private lemma sum_r0_row (ψ : F2 → ℂ) :
    (∑ v0 : ZMod 5, rVal ψ 0 ![v0, 0]) = 5 * ∑ a : ZMod 5, (∑ b : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2 := by
  let f : ZMod 5 → ℂ := fun a => ((∑ b : ZMod 5, ‖ψ ![a, b]‖ ^ 2 : ℝ) : ℂ)
  have hm (v0 : ZMod 5) : rVal ψ 0 ![v0, 0] = ‖∑ a : ZMod 5, f a * χ (v0 * a)‖ ^ 2 := by
    unfold rVal
    congr 2
    rw [Fintype.sum_equiv f2Equiv
      (fun x => star (ψ (x + 0)) * ω ^ (dot ![v0, 0] x).val * ψ x)
      (fun p => ((‖ψ ![p.1, p.2]‖ ^ 2 : ℝ) : ℂ) * χ (v0 * p.1))
      fun x => by
        change star (ψ (x + 0)) * ω ^ (dot ![v0, 0] x).val * ψ x =
          ((‖ψ ![x 0, x 1]‖ ^ 2 : ℝ) : ℂ) * χ (v0 * x 0)
        rw [add_zero, f2_eta x, show dot ![v0, 0] x = v0 * x 0 by simp [dot, Fin.sum_univ_two]]
        have hsq : star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        change star (ψ x) * χ (v0 * x 0) * ψ x = _
        rw [mul_right_comm, hsq]]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    dsimp only
    rw [← sum_mul, ← Complex.ofReal_sum]
  simp_rw [hm, parseval1D f]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  dsimp only [f]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma sum_r0_col (ψ : F2 → ℂ) :
    (∑ v1 : ZMod 5, rVal ψ 0 ![0, v1]) = 5 * ∑ b : ZMod 5, (∑ a : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2 := by
  let f : ZMod 5 → ℂ := fun b => ((∑ a : ZMod 5, ‖ψ ![a, b]‖ ^ 2 : ℝ) : ℂ)
  have hm (v1 : ZMod 5) : rVal ψ 0 ![0, v1] = ‖∑ b : ZMod 5, f b * χ (v1 * b)‖ ^ 2 := by
    unfold rVal
    congr 2
    rw [Fintype.sum_equiv f2Equiv
      (fun x => star (ψ (x + 0)) * ω ^ (dot ![0, v1] x).val * ψ x)
      (fun p => ((‖ψ ![p.1, p.2]‖ ^ 2 : ℝ) : ℂ) * χ (v1 * p.2))
      fun x => by
        change star (ψ (x + 0)) * ω ^ (dot ![0, v1] x).val * ψ x =
          ((‖ψ ![x 0, x 1]‖ ^ 2 : ℝ) : ℂ) * χ (v1 * x 1)
        rw [add_zero, f2_eta x, show dot ![0, v1] x = v1 * x 1 by simp [dot, Fin.sum_univ_two]]
        have hsq : star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        change star (ψ x) * χ (v1 * x 1) * ψ x = _
        rw [mul_right_comm, hsq]]
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun b _ => ?_
    dsimp only
    rw [← sum_mul, ← Complex.ofReal_sum]
  simp_rw [hm, parseval1D f]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  dsimp only [f]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma sum_sideA (ψ : F2 → ℂ) :
    (∑ u0 : ZMod 5, ∑ v0 : ZMod 5, rVal ψ ![u0, 0] ![v0, 0]) =
      5 * ∑ a : ZMod 5, ∑ a' : ZMod 5, ‖∑ b : ZMod 5, star (ψ ![a, b]) * ψ ![a', b]‖ ^ 2 := by
  have hrow (u0 : ZMod 5) :
      (∑ v0 : ZMod 5, rVal ψ ![u0, 0] ![v0, 0]) =
        5 * ∑ a : ZMod 5, ‖∑ b : ZMod 5, star (ψ ![a + u0, b]) * ψ ![a, b]‖ ^ 2 := by
    have hm (v0 : ZMod 5) : rVal ψ ![u0, 0] ![v0, 0] =
        ‖∑ a : ZMod 5, (∑ b : ZMod 5, star (ψ ![a + u0, b]) * ψ ![a, b]) * χ (v0 * a)‖ ^ 2 := by
      unfold rVal χ
      congr 2
      rw [Fintype.sum_equiv f2Equiv
        (fun x => star (ψ (x + ![u0, 0])) * ω ^ (dot ![v0, 0] x).val * ψ x)
        (fun p => star (ψ ![p.1 + u0, p.2]) * ω ^ (v0 * p.1).val * ψ ![p.1, p.2])
        fun x => by
          change star (ψ (x + ![u0, 0])) * ω ^ (dot ![v0, 0] x).val * ψ x =
            star (ψ ![x 0 + u0, x 1]) * ω ^ (v0 * x 0).val * ψ ![x 0, x 1]
          have hadd : x + ![u0, 0] = ![x 0 + u0, x 1] := by funext i; fin_cases i <;> simp
          have hdot : dot ![v0, 0] x = v0 * x 0 := by simp [dot, Fin.sum_univ_two]
          rw [hadd, hdot, f2_eta x]]
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun b _ => by ring
    simp_rw [hm]
    exact parseval1D _
  simp_rw [hrow, ← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun u0 => ?_
  have hs : ‖∑ b : ZMod 5, star (ψ ![a + u0, b]) * ψ ![a, b]‖ =
      ‖∑ b : ZMod 5, star (ψ ![a, b]) * ψ ![a + u0, b]‖ := by
    rw [← norm_star, star_sum]
    congr 1
    exact sum_congr rfl fun b _ => by rw [star_mul, star_star]
  rw [hs]; rfl

private lemma sum_sideB (ψ : F2 → ℂ) :
    (∑ u1 : ZMod 5, ∑ v1 : ZMod 5, rVal ψ ![0, u1] ![0, v1]) =
      5 * ∑ a : ZMod 5, ∑ a' : ZMod 5, ‖∑ b : ZMod 5, star (ψ ![a, b]) * ψ ![a', b]‖ ^ 2 := by
  have hre_sq (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
    have h := congrArg Complex.re (show ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def])
    simpa only [Complex.ofReal_re] using h
  have hcutB :
      (∑ a : ZMod 5, ∑ a' : ZMod 5, ‖∑ b : ZMod 5, star (ψ ![b, a]) * ψ ![b, a']‖ ^ 2) =
      (∑ a : ZMod 5, ∑ a' : ZMod 5, ‖∑ b : ZMod 5, star (ψ ![a, b]) * ψ ![a', b]‖ ^ 2) := by
    simp_rw [hre_sq, star_sum, sum_mul, mul_sum, Complex.re_sum, star_mul, star_star]
    rw [sum_comm]
    conv_lhs => arg 2; ext j; rw [sum_comm]
    rw [sum_comm]
    conv_lhs =>
      arg 2; ext k; rw [sum_comm]
      arg 2; ext j; rw [sum_comm]
    conv_lhs => arg 2; ext k; rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ =>
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    congr 1; ring
  have hsw : (∑ u1 : ZMod 5, ∑ v1 : ZMod 5, rVal ψ ![0, u1] ![0, v1]) =
      ∑ u1 : ZMod 5, ∑ v1 : ZMod 5, rVal (fun x => ψ ![x 1, x 0]) ![u1, 0] ![v1, 0] := by
    refine sum_congr rfl fun u1 _ => sum_congr rfl fun v1 _ => ?_
    unfold rVal
    congr 2
    let sw : F2 ≃ F2 :=
      { toFun := fun x => ![x 1, x 0]
        invFun := fun x => ![x 1, x 0]
        left_inv := fun x => by funext i; fin_cases i <;> rfl
        right_inv := fun x => by funext i; fin_cases i <;> rfl }
    refine Fintype.sum_equiv sw _ _ fun x => ?_
    have h1 : x + ![0, u1] = ![x 0, x 1 + u1] := by funext i; fin_cases i <;> simp
    have h2 : dot ![0, v1] x = dot ![v1, 0] (sw x) := by simp [dot, sw, Fin.sum_univ_two]
    rw [h1, h2]
    dsimp only [sw, Equiv.coe_fn_mk]
    have h3 : ![x 1, x 0] + ![u1, 0] = ![x 1 + u1, x 0] := by funext i; fin_cases i <;> simp
    rw [h3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, f2_eta x]
  rw [hsw, sum_sideA (fun x => ψ ![x 1, x 0])]
  exact congrArg (5 * ·) hcutB

private lemma sum_L1_all (ψ : F2 → ℂ) :
    (∑ u1 ∈ (univ : Finset (ZMod 5)).erase 0, ∑ v : F2, rVal ψ ![0, u1] v) =
      25 * ((∑ a : ZMod 5, (∑ b : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2) - ∑ x : F2, ‖ψ x‖ ^ 2 * ‖ψ x‖ ^ 2) := by
  simp_rw [row_sum, ← mul_sum]
  congr 1
  have hall : (∑ u1 : ZMod 5, ∑ x : F2, ‖ψ (x + ![0, u1])‖ ^ 2 * ‖ψ x‖ ^ 2) =
      ∑ a : ZMod 5, (∑ b : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2 := by
    have hpt (u1 : ZMod 5) :
        (∑ x : F2, ‖ψ (x + ![0, u1])‖ ^ 2 * ‖ψ x‖ ^ 2) =
        ∑ a : ZMod 5, ∑ b : ZMod 5, ‖ψ ![a, b + u1]‖ ^ 2 * ‖ψ ![a, b]‖ ^ 2 := by
      rw [← Fintype.sum_prod_type
        (f := fun p : ZMod 5 × ZMod 5 => ‖ψ ![p.1, p.2 + u1]‖ ^ 2 * ‖ψ ![p.1, p.2]‖ ^ 2)]
      refine Fintype.sum_equiv f2Equiv _ _ fun x => ?_
      have hadd : x + ![0, u1] = ![x 0, x 1 + u1] := by funext i; fin_cases i <;> simp
      change ‖ψ (x + ![0, u1])‖ ^ 2 * ‖ψ x‖ ^ 2 = ‖ψ ![x 0, x 1 + u1]‖ ^ 2 * ‖ψ ![x 0, x 1]‖ ^ 2
      rw [hadd, f2_eta x]
    simp_rw [hpt]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sq, mul_sum, sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft b) _ _ fun _ => rfl
  rw [← hall, ← add_sum_erase _ _ (mem_univ (0 : ZMod 5))]
  have hz : (∑ x : F2, ‖ψ (x + ![0, 0])‖ ^ 2 * ‖ψ x‖ ^ 2) = ∑ x : F2, ‖ψ x‖ ^ 2 * ‖ψ x‖ ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [show (![0, 0] : F2) = 0 by funext i; fin_cases i <;> rfl, add_zero]
  rw [hz]; ring

private lemma sum_L2_all (ψ : F2 → ℂ) :
    (∑ u0 ∈ (univ : Finset (ZMod 5)).erase 0, ∑ v : F2, rVal ψ ![u0, 0] v) =
      25 * ((∑ b : ZMod 5, (∑ a : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2) - ∑ x : F2, ‖ψ x‖ ^ 2 * ‖ψ x‖ ^ 2) := by
  simp_rw [row_sum, ← mul_sum]
  congr 1
  have hall : (∑ u0 : ZMod 5, ∑ x : F2, ‖ψ (x + ![u0, 0])‖ ^ 2 * ‖ψ x‖ ^ 2) =
      ∑ b : ZMod 5, (∑ a : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2 := by
    have hpt (u0 : ZMod 5) :
        (∑ x : F2, ‖ψ (x + ![u0, 0])‖ ^ 2 * ‖ψ x‖ ^ 2) =
        ∑ b : ZMod 5, ∑ a : ZMod 5, ‖ψ ![a + u0, b]‖ ^ 2 * ‖ψ ![a, b]‖ ^ 2 := by
      rw [sum_comm, ← Fintype.sum_prod_type
        (f := fun p : ZMod 5 × ZMod 5 => ‖ψ ![p.1 + u0, p.2]‖ ^ 2 * ‖ψ ![p.1, p.2]‖ ^ 2)]
      refine Fintype.sum_equiv f2Equiv _ _ fun x => ?_
      have hadd : x + ![u0, 0] = ![x 0 + u0, x 1] := by funext i; fin_cases i <;> simp
      change ‖ψ (x + ![u0, 0])‖ ^ 2 * ‖ψ x‖ ^ 2 = ‖ψ ![x 0 + u0, x 1]‖ ^ 2 * ‖ψ ![x 0, x 1]‖ ^ 2
      rw [hadd, f2_eta x]
    simp_rw [hpt]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sq, mul_sum, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ => rfl
  rw [← hall, ← add_sum_erase _ _ (mem_univ (0 : ZMod 5))]
  have hz : (∑ x : F2, ‖ψ (x + ![0, 0])‖ ^ 2 * ‖ψ x‖ ^ 2) = ∑ x : F2, ‖ψ x‖ ^ 2 * ‖ψ x‖ ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [show (![0, 0] : F2) = 0 by funext i; fin_cases i <;> rfl, add_zero]
  rw [hz]; ring

private lemma algebraic_H1 (γ M_row M_col c a b sB1 sR1 sB2 sR2 sA : ℝ)
    (hγ : γ ≤ 29 / 100 ∨ 49 / 100 ≤ γ)
    (ha_eq : a = 5 * M_row + 5 * M_col - 30 / 13)
    (hab_eq : a + b = 25 * c - 25 / 13)
    (hax_ab : a ^ 2 / 8 + b ^ 2 / 16 < 6 / 4225)
    (hcs_B1 : (5 * (γ - M_col) - 20 * (1 / 25 : ℝ)) ^ 2 ≤ 20 * sB1)
    (hcs_R1 : (25 * (M_row - c) - 5 * (γ - M_col) - 80 * (1 / 25 : ℝ)) ^ 2 ≤ 80 * sR1)
    (hcs_B2 : (5 * (γ - M_row) - 20 * (1 / 25 : ℝ)) ^ 2 ≤ 20 * sB2)
    (hcs_R2 : (25 * (M_col - c) - 5 * (γ - M_row) - 80 * (1 / 25 : ℝ)) ^ 2 ≤ 80 * sR2)
    (hA_ge : (sB1 + sR1) + (sB2 + sR2) ≤ sA) :
    12 / 625 ≤ sA := by
  have havg1 : (5 / 2 : ℝ) * (γ - 127 / 325 - a / 10) ^ 2 ≤
      (5 / 4 : ℝ) * (γ - M_col - 4 / 25) ^ 2 + (5 / 4 : ℝ) * (γ - M_row - 4 / 25) ^ 2 := by
    have hid : (5 / 4 : ℝ) * (γ - M_col - 4 / 25) ^ 2 + (5 / 4 : ℝ) * (γ - M_row - 4 / 25) ^ 2 -
        (5 / 2 : ℝ) * (γ - 127 / 325 - a / 10) ^ 2 =
        (5 / 8 : ℝ) * (M_row - M_col) ^ 2 := by rw [ha_eq]; ring
    linarith only [hid, sq_nonneg (M_row - M_col)]
  have havg2 : (5 / 8 : ℝ) * (9 / 25 + 2 * a / 5 - b / 5 - γ) ^ 2 ≤
      (5 / 16 : ℝ) * (5 * M_row + M_col - 5 * c - γ - 16 / 25) ^ 2 +
      (5 / 16 : ℝ) * (5 * M_col + M_row - 5 * c - γ - 16 / 25) ^ 2 := by
    have hb_eq : b = 25 * c - 25 / 13 - a := by linarith only [hab_eq]
    have hid : (5 / 16 : ℝ) * (5 * M_row + M_col - 5 * c - γ - 16 / 25) ^ 2 +
        (5 / 16 : ℝ) * (5 * M_col + M_row - 5 * c - γ - 16 / 25) ^ 2 -
        (5 / 8 : ℝ) * (9 / 25 + 2 * a / 5 - b / 5 - γ) ^ 2 =
        (5 / 2 : ℝ) * (M_row - M_col) ^ 2 := by rw [hb_eq, ha_eq]; ring
    linarith only [hid, sq_nonneg (M_row - M_col)]
  have hb1 : (5 / 4 : ℝ) * (γ - M_col - 4 / 25) ^ 2 ≤ sB1 := by
    have heq : (5 * (γ - M_col) - 20 * (1 / 25 : ℝ)) ^ 2 = 25 * (γ - M_col - 4 / 25) ^ 2 := by ring
    linarith only [hcs_B1, heq]
  have hr1 : (5 / 16 : ℝ) * (5 * M_row + M_col - 5 * c - γ - 16 / 25) ^ 2 ≤ sR1 := by
    have heq : (25 * (M_row - c) - 5 * (γ - M_col) - 80 * (1 / 25 : ℝ)) ^ 2 =
        25 * (5 * M_row + M_col - 5 * c - γ - 16 / 25) ^ 2 := by ring
    linarith only [hcs_R1, heq]
  have hb2 : (5 / 4 : ℝ) * (γ - M_row - 4 / 25) ^ 2 ≤ sB2 := by
    have heq : (5 * (γ - M_row) - 20 * (1 / 25 : ℝ)) ^ 2 = 25 * (γ - M_row - 4 / 25) ^ 2 := by ring
    linarith only [hcs_B2, heq]
  have hr2 : (5 / 16 : ℝ) * (5 * M_col + M_row - 5 * c - γ - 16 / 25) ^ 2 ≤ sR2 := by
    have heq : (25 * (M_col - c) - 5 * (γ - M_row) - 80 * (1 / 25 : ℝ)) ^ 2 =
        25 * (5 * M_col + M_row - 5 * c - γ - 16 / 25) ^ 2 := by ring
    linarith only [hcs_R2, heq]
  have hLB : (5 / 2 : ℝ) * (γ - 127 / 325 - a / 10) ^ 2 +
      (5 / 8 : ℝ) * (9 / 25 + 2 * a / 5 - b / 5 - γ) ^ 2 ≤ sA := by
    linarith only [hA_ge, havg1, havg2, hb1, hr1, hb2, hr2]
  have hgoal : 12 / 625 ≤ (5 / 2 : ℝ) * (γ - 127 / 325 - a / 10) ^ 2 +
      (5 / 8 : ℝ) * (9 / 25 + 2 * a / 5 - b / 5 - γ) ^ 2 := by
    rcases hγ with hlo | hhi
    · have hid : (5 / 2 : ℝ) * (γ - 127 / 325 - a / 10) ^ 2 +
          (5 / 8 : ℝ) * (9 / 25 + 2 * a / 5 - b / 5 - γ) ^ 2 +
          2 * (a ^ 2 / 8 + b ^ 2 / 16 - 6 / 4225) - 12 / 625 =
          (3 / 20 : ℝ) * (b - a / 3 + 5 * γ / 6 - 3 / 10) ^ 2 +
          (43 / 120 : ℝ) * (a - 55 * γ / 43 + 1347 / 2795) ^ 2 +
          ((1675 / 688 : ℝ) * (γ - 29 / 100) ^ 2 + (8497 / 17888 : ℝ) * (29 / 100 - γ) +
            1724051 / 1162720000) := by ring
      linarith only [hid, hlo, hax_ab,
        sq_nonneg (γ - 29 / 100),
        sq_nonneg (b - a / 3 + 5 * γ / 6 - 3 / 10),
        sq_nonneg (a - 55 * γ / 43 + 1347 / 2795)]
    · have hid : (5 / 2 : ℝ) * (γ - 127 / 325 - a / 10) ^ 2 +
          (5 / 8 : ℝ) * (9 / 25 + 2 * a / 5 - b / 5 - γ) ^ 2 +
          3 * (a ^ 2 / 8 + b ^ 2 / 16 - 6 / 4225) - 12 / 625 =
          (17 / 80 : ℝ) * (b - 4 * a / 17 + 10 * γ / 17 - 18 / 85) ^ 2 +
          (83 / 170 : ℝ) * (a - 80 * γ / 83 + 1957 / 5395) ^ 2 +
          ((1725 / 664 : ℝ) * (γ - 49 / 100) ^ 2 + (9261 / 17264 : ℝ) * (γ - 49 / 100) +
            5181453 / 1122160000) := by ring
      linarith only [hid, hhi, hax_ab,
        sq_nonneg (γ - 49 / 100),
        sq_nonneg (b - 4 * a / 17 + 10 * γ / 17 - 18 / 85),
        sq_nonneg (a - 80 * γ / 83 + 1957 / 5395)]
  exact hgoal.trans hLB

theorem proof_H1 : OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1.H1 := by
  intro ψ hn hax γ hγ
  let S : Finset F2 := (univ : Finset F2).erase 0
  let A : Finset F2 := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
  let Z0 : Finset (ZMod 5) := (univ : Finset (ZMod 5)).erase 0
  let L1 : Finset F2 := Z0.image fun u1 => ![0, u1]
  let L2 : Finset F2 := Z0.image fun u0 => ![u0, 0]
  have hinj1 : Function.Injective (fun t : ZMod 5 => (![0, t] : F2)) := fun x y h => congrFun h 1
  have hinj2 : Function.Injective (fun t : ZMod 5 => (![t, 0] : F2)) := fun x y h => congrFun h 0
  have hL1_sub : L1 ⊆ A := by
    intro u hu
    simp only [L1, mem_image, Z0, mem_erase, mem_univ, and_true] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨fun h0 => ht (by simpa using congrFun h0 1), mem_univ _⟩,
      Or.inl rfl⟩
  have hL2_sub : L2 ⊆ A := by
    intro u hu
    simp only [L2, mem_image, Z0, mem_erase, mem_univ, and_true] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨fun h0 => ht (by simpa using congrFun h0 0), mem_univ _⟩,
      Or.inr (Or.inl rfl)⟩
  have hdisj12 : Disjoint L1 L2 := by
    rw [disjoint_left]
    intro u h1 h2
    simp only [L1, L2, mem_image, Z0, mem_erase, mem_univ, and_true] at h1 h2
    obtain ⟨t1, ht1, rfl⟩ := h1
    obtain ⟨t2, _, heq⟩ := h2
    exact ht1 (by simpa using (congrFun heq 1).symm)
  have hA_ge : (∑ u ∈ L1, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2) +
      (∑ u ∈ L2, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2) ≤
      ∑ u ∈ A, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2 := by
    rw [← sum_union hdisj12]
    exact sum_le_sum_of_subset_of_nonneg (union_subset hL1_sub hL2_sub) fun _ _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _
  -- Partition S into S_axes = L1 ∪ L2 (size 8) and S_off = S \ S_axes (size 16)
  let S_axes : Finset F2 := L1 ∪ L2
  let S_off : Finset F2 := S \ S_axes
  have hS_sub : S_axes ⊆ S := union_subset (hL1_sub.trans (filter_subset _ _))
    (hL2_sub.trans (filter_subset _ _))
  have hcardZ0 : Z0.card = 4 := by simp [Z0, ZMod.card]
  have hcardL1 : L1.card = 4 := by rw [card_image_of_injective _ hinj1, hcardZ0]
  have hcardL2 : L2.card = 4 := by rw [card_image_of_injective _ hinj2, hcardZ0]
  have hcardAxes : S_axes.card = 8 := by rw [card_union_of_disjoint hdisj12, hcardL1, hcardL2]
  have hcardS : S.card = 24 := by simp [S, F2, ZMod.card]
  have hcardOff : S_off.card = 16 := by
    rw [show S_off = S \ S_axes from rfl, card_sdiff_of_subset hS_sub, hcardS, hcardAxes]
  let M_row := ∑ a : ZMod 5, (∑ b : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2
  let M_col := ∑ b : ZMod 5, (∑ a : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2
  let c := ∑ x : F2, ‖ψ x‖ ^ 2 * ‖ψ x‖ ^ 2
  have h00 : rVal ψ 0 0 = 1 := rVal_zero_zero ψ hn
  have hsum_L1_r0 : ∑ v ∈ L1, rVal ψ 0 v = 5 * M_col - 1 := by
    rw [sum_image fun _ _ _ _ h => hinj1 h, sum_erase_eq_sub (mem_univ (0 : ZMod 5)),
      show (![0, 0] : F2) = 0 by funext i; fin_cases i <;> rfl, h00, sum_r0_col]
  have hsum_L2_r0 : ∑ v ∈ L2, rVal ψ 0 v = 5 * M_row - 1 := by
    rw [sum_image fun _ _ _ _ h => hinj2 h, sum_erase_eq_sub (mem_univ (0 : ZMod 5)),
      show (![0, 0] : F2) = 0 by funext i; fin_cases i <;> rfl, h00, sum_r0_row]
  have hsum_S_r0 : ∑ v ∈ S, rVal ψ 0 v = 25 * c - 1 := by
    have h := row_sum ψ 0
    rw [← add_sum_erase _ _ (mem_univ (0 : F2)), h00] at h
    have hc' : (∑ x : F2, ‖ψ (x + 0)‖ ^ 2 * ‖ψ x‖ ^ 2) = c := by simp [c]
    rw [hc'] at h
    linarith
  let a : ℝ := ∑ v ∈ S_axes, (rVal ψ 0 v - 1 / 26)
  let b : ℝ := ∑ v ∈ S_off, (rVal ψ 0 v - 1 / 26)
  have ha_eq : a = 5 * M_row + 5 * M_col - 30 / 13 := by
    dsimp only [a, S_axes]
    rw [sum_sub_distrib, sum_union hdisj12, hsum_L1_r0, hsum_L2_r0, sum_const,
      card_union_of_disjoint hdisj12, hcardL1, hcardL2, nsmul_eq_mul]
    norm_num; ring
  have hab_eq : a + b = 25 * c - 25 / 13 := by
    have hunion : S_axes ∪ S_off = S := union_sdiff_of_subset hS_sub
    have hdisj : Disjoint S_axes S_off := disjoint_sdiff_self_right
    have h1 : a + b = ∑ v ∈ S, (rVal ψ 0 v - 1 / 26) := by
      dsimp only [a, b]; rw [← sum_union hdisj, hunion]
    rw [h1, sum_sub_distrib, hsum_S_r0, sum_const, hcardS, nsmul_eq_mul]
    norm_num; ring
  have hax_ab : a ^ 2 / 8 + b ^ 2 / 16 < 6 / 4225 := by
    have hcs1 := sq_sum_le_card_mul_sum_sq (s := S_axes) (f := fun v => rVal ψ 0 v - 1 / 26)
    have hcs2 := sq_sum_le_card_mul_sum_sq (s := S_off) (f := fun v => rVal ψ 0 v - 1 / 26)
    rw [hcardAxes] at hcs1
    rw [hcardOff] at hcs2
    push_cast at hcs1 hcs2
    have htot : (∑ v ∈ S_axes, (rVal ψ 0 v - 1 / 26) ^ 2) +
        (∑ v ∈ S_off, (rVal ψ 0 v - 1 / 26) ^ 2) = ∑ v ∈ S, (rVal ψ 0 v - 1 / 26) ^ 2 := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hS_sub]
    have hax' : ∑ v ∈ S, (rVal ψ 0 v - 1 / 26) ^ 2 < 6 / 4225 := hax
    change a ^ 2 ≤ 8 * _ at hcs1
    change b ^ 2 ≤ 16 * _ at hcs2
    linarith
  -- 4-block Cauchy-Schwarz on L1 × F2 and L2 × F2
  let V_v0 : Finset F2 := (univ : Finset (ZMod 5)).image fun v1 => ![0, v1]
  let V_v1 : Finset F2 := (univ : Finset (ZMod 5)).image fun v0 => ![v0, 0]
  have hcardV0 : V_v0.card = 5 := by rw [card_image_of_injective _ hinj1, card_univ]; simp [ZMod.card]
  have hcardV1 : V_v1.card = 5 := by rw [card_image_of_injective _ hinj2, card_univ]; simp [ZMod.card]
  let B1 : Finset (F2 × F2) := L1 ×ˢ V_v0
  let R1 : Finset (F2 × F2) := L1 ×ˢ (univ \ V_v0)
  let B2 : Finset (F2 × F2) := L2 ×ˢ V_v1
  let R2 : Finset (F2 × F2) := L2 ×ˢ (univ \ V_v1)
  have hcardB1 : B1.card = 20 := by rw [card_product, hcardL1, hcardV0]
  have hcardR1 : R1.card = 80 := by
    rw [card_product, hcardL1, card_sdiff_of_subset (subset_univ _), card_univ,
      show Fintype.card F2 = 25 by simp [F2, ZMod.card], hcardV0]
  have hcardB2 : B2.card = 20 := by rw [card_product, hcardL2, hcardV1]
  have hcardR2 : R2.card = 80 := by
    rw [card_product, hcardL2, card_sdiff_of_subset (subset_univ _), card_univ,
      show Fintype.card F2 = 25 by simp [F2, ZMod.card], hcardV1]
  have hsum_B1 : ∑ p ∈ B1, rVal ψ p.1 p.2 = 5 * (γ - M_col) := by
    dsimp only [B1, L1, V_v0, Z0]
    rw [sum_product, sum_image fun _ _ _ _ h => hinj1 h]
    simp_rw [sum_image fun _ _ _ _ h => hinj1 h]
    rw [sum_erase_eq_sub (mem_univ (0 : ZMod 5)),
      show (![0, 0] : F2) = 0 by funext i; fin_cases i <;> rfl, sum_r0_col, sum_sideB]
    ring
  have hsum_B2 : ∑ p ∈ B2, rVal ψ p.1 p.2 = 5 * (γ - M_row) := by
    dsimp only [B2, L2, V_v1, Z0]
    rw [sum_product, sum_image fun _ _ _ _ h => hinj2 h]
    simp_rw [sum_image fun _ _ _ _ h => hinj2 h]
    rw [sum_erase_eq_sub (mem_univ (0 : ZMod 5)),
      show (![0, 0] : F2) = 0 by funext i; fin_cases i <;> rfl, sum_r0_row, sum_sideA]
    ring
  have hL1_tot : ∑ p ∈ L1 ×ˢ (univ : Finset F2), rVal ψ p.1 p.2 = 25 * (M_row - c) := by
    rw [sum_product, sum_image fun _ _ _ _ h => hinj1 h, sum_L1_all]
  have hL2_tot : ∑ p ∈ L2 ×ˢ (univ : Finset F2), rVal ψ p.1 p.2 = 25 * (M_col - c) := by
    rw [sum_product, sum_image fun _ _ _ _ h => hinj2 h, sum_L2_all]
  have hsplit1 (f : F2 × F2 → ℝ) :
      (∑ p ∈ L1 ×ˢ (univ : Finset F2), f p) = (∑ p ∈ B1, f p) + ∑ p ∈ R1, f p := by
    have hdisj : Disjoint B1 R1 := by
      rw [disjoint_left]; intro p h1 h2
      exact (mem_sdiff.mp (mem_product.mp h2).2).2 (mem_product.mp h1).2
    have hunion : B1 ∪ R1 = L1 ×ˢ (univ : Finset F2) := by
      ext p; simp only [B1, R1, mem_union, mem_product, mem_sdiff, mem_univ, true_and, and_true]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro h1; by_cases h2 : p.2 ∈ V_v0
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
    rw [← sum_union hdisj, hunion]
  have hsplit2 (f : F2 × F2 → ℝ) :
      (∑ p ∈ L2 ×ˢ (univ : Finset F2), f p) = (∑ p ∈ B2, f p) + ∑ p ∈ R2, f p := by
    have hdisj : Disjoint B2 R2 := by
      rw [disjoint_left]; intro p h1 h2
      exact (mem_sdiff.mp (mem_product.mp h2).2).2 (mem_product.mp h1).2
    have hunion : B2 ∪ R2 = L2 ×ˢ (univ : Finset F2) := by
      ext p; simp only [B2, R2, mem_union, mem_product, mem_sdiff, mem_univ, true_and, and_true]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro h1; by_cases h2 : p.2 ∈ V_v1
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
    rw [← sum_union hdisj, hunion]
  have hsum_R1 : ∑ p ∈ R1, rVal ψ p.1 p.2 = 25 * (M_row - c) - 5 * (γ - M_col) := by
    have hs := hsplit1 (fun p => rVal ψ p.1 p.2)
    rw [hL1_tot, hsum_B1] at hs; linarith
  have hsum_R2 : ∑ p ∈ R2, rVal ψ p.1 p.2 = 25 * (M_col - c) - 5 * (γ - M_row) := by
    have hs := hsplit2 (fun p => rVal ψ p.1 p.2)
    rw [hL2_tot, hsum_B2] at hs; linarith
  have hcs_B1 := sq_sum_le_card_mul_sum_sq (s := B1) (f := fun p => rVal ψ p.1 p.2 - 1 / 25)
  have hcs_R1 := sq_sum_le_card_mul_sum_sq (s := R1) (f := fun p => rVal ψ p.1 p.2 - 1 / 25)
  have hcs_B2 := sq_sum_le_card_mul_sum_sq (s := B2) (f := fun p => rVal ψ p.1 p.2 - 1 / 25)
  have hcs_R2 := sq_sum_le_card_mul_sum_sq (s := R2) (f := fun p => rVal ψ p.1 p.2 - 1 / 25)
  rw [sum_sub_distrib, hsum_B1, sum_const, hcardB1, nsmul_eq_mul] at hcs_B1
  rw [sum_sub_distrib, hsum_R1, sum_const, hcardR1, nsmul_eq_mul] at hcs_R1
  rw [sum_sub_distrib, hsum_B2, sum_const, hcardB2, nsmul_eq_mul] at hcs_B2
  rw [sum_sub_distrib, hsum_R2, sum_const, hcardR2, nsmul_eq_mul] at hcs_R2
  push_cast at hcs_B1 hcs_R1 hcs_B2 hcs_R2
  have hs1 : (∑ u ∈ L1, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2) =
      (∑ p ∈ B1, (rVal ψ p.1 p.2 - 1 / 25) ^ 2) + ∑ p ∈ R1, (rVal ψ p.1 p.2 - 1 / 25) ^ 2 := by
    rw [← sum_product (f := fun p : F2 × F2 => (rVal ψ p.1 p.2 - 1 / 25) ^ 2)]
    exact hsplit1 _
  have hs2 : (∑ u ∈ L2, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2) =
      (∑ p ∈ B2, (rVal ψ p.1 p.2 - 1 / 25) ^ 2) + ∑ p ∈ R2, (rVal ψ p.1 p.2 - 1 / 25) ^ 2 := by
    rw [← sum_product (f := fun p : F2 × F2 => (rVal ψ p.1 p.2 - 1 / 25) ^ 2)]
    exact hsplit2 _
  rw [hs1, hs2] at hA_ge
  exact algebraic_H1 γ M_row M_col c a b _ _ _ _ _ hγ ha_eq hab_eq hax_ab
    hcs_B1 hcs_R1 hcs_B2 hcs_R2 hA_ge

end OMA.P_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H1

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1.H1 :=
  OMA.P_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H1.proof_H1
