import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1
import Mathlib

/-!
# Proof of R3.H2.R1.H2: diagonal bipartite entanglement cutoff on the 3rd direction
Credit: Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh).

Proves `OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1.H2`:
for any normalized two-ququint state `ψ` with `∑_{v ≠ 0} (r ψ 0 v - 1/26)^2 < 6/4225`,
if the diagonal bipartite reduced purity
`γ₃ = ∑ s, ∑ s', ‖∑ d, star (ψ ![s + d, s - d]) * ψ ![s' + d, s' - d]‖ ^ 2`
satisfies `γ₃ ≤ 1/4 ∨ 13/25 ≤ γ₃`, then the single diagonal shift line
`L₃ = {(u₀, u₀) : u₀ ≠ 0} ⊆ A` (100 of the 300 labels in `A × F₂`) already forces
`12/625 ≤ ∑ u ∈ A, ∑ v, (r ψ u v - 1/25)^2`.

Method:
Reindex `F₂` by `(s, d) ↦ ![s + d, s - d]`, partition `L₃ × F₂` into the 20 diagonal-plane
entries `v = ![v₀, v₀]` and 80 off-plane entries, partition `S = F₂ \ {0}` into the two
4-element diagonal/anti-diagonal axes and the 16-element complement, and close both sides
`γ₃ ≤ 1/4` and `13/25 ≤ γ₃` simultaneously via a single `λ = 2` sum-of-squares certificate.
-/

namespace OMA.P_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H2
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

private def diagEquiv : F2 ≃ ZMod 5 × ZMod 5 where
  toFun x := (3 * (x 0 + x 1), 3 * (x 0 - x 1))
  invFun p := ![p.1 + p.2, p.1 - p.2]
  left_inv x := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    funext i; fin_cases i
    · change 3 * (x 0 + x 1) + 3 * (x 0 - x 1) = x 0; linear_combination x 0 * h5
    · change 3 * (x 0 + x 1) - 3 * (x 0 - x 1) = x 1; linear_combination x 1 * h5
  right_inv p := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    refine Prod.ext ?_ ?_
    · change 3 * ((p.1 + p.2) + (p.1 - p.2)) = p.1; linear_combination p.1 * h5
    · change 3 * ((p.1 + p.2) - (p.1 - p.2)) = p.2; linear_combination p.2 * h5

private def mulTwoEquiv : ZMod 5 ≃ ZMod 5 where
  toFun a := 2 * a
  invFun a := 3 * a
  left_inv a := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    change 3 * (2 * a) = a; linear_combination a * h5
  right_inv a := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    change 2 * (3 * a) = a; linear_combination a * h5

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

private lemma sum_r0_antidiag (ψ : F2 → ℂ) :
    (∑ v0 : ZMod 5, rVal ψ 0 ![v0, v0]) =
      5 * ∑ s : ZMod 5, (∑ d : ZMod 5, ‖ψ ![s + d, s - d]‖ ^ 2) ^ 2 := by
  let f : ZMod 5 → ℂ := fun s => ((∑ d : ZMod 5, ‖ψ ![s + d, s - d]‖ ^ 2 : ℝ) : ℂ)
  have hm (v0 : ZMod 5) : rVal ψ 0 ![v0, v0] = ‖∑ s : ZMod 5, f s * χ ((2 * v0) * s)‖ ^ 2 := by
    unfold rVal
    congr 2
    rw [← Fintype.sum_equiv diagEquiv.symm
      (fun p => ((‖ψ ![p.1 + p.2, p.1 - p.2]‖ ^ 2 : ℝ) : ℂ) * χ ((2 * v0) * p.1))
      (fun x => star (ψ (x + 0)) * ω ^ (dot ![v0, v0] x).val * ψ x)
      fun ⟨s, d⟩ => by
        change ((‖ψ ![s + d, s - d]‖ ^ 2 : ℝ) : ℂ) * χ ((2 * v0) * s) =
          star (ψ (![s + d, s - d] + 0)) * ω ^ (dot ![v0, v0] ![s + d, s - d]).val * ψ ![s + d, s - d]
        rw [add_zero, show dot ![v0, v0] ![s + d, s - d] = (2 * v0) * s by
          simp [dot, Fin.sum_univ_two]; ring]
        have hsq : star (ψ ![s + d, s - d]) * ψ ![s + d, s - d] =
            ((‖ψ ![s + d, s - d]‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        change _ = star (ψ ![s + d, s - d]) * χ ((2 * v0) * s) * ψ ![s + d, s - d]
        conv_rhs => rw [mul_right_comm, hsq]]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    dsimp only
    rw [← sum_mul, ← Complex.ofReal_sum]
  simp_rw [hm]
  have hre : (∑ v0 : ZMod 5, ‖∑ s : ZMod 5, f s * χ ((2 * v0) * s)‖ ^ 2) =
      ∑ k : ZMod 5, ‖∑ s : ZMod 5, f s * χ (k * s)‖ ^ 2 :=
    Fintype.sum_equiv mulTwoEquiv _ _ fun _ => rfl
  rw [hre, parseval1D f]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  dsimp only [f]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma sum_r0_diag (ψ : F2 → ℂ) :
    (∑ v0 : ZMod 5, rVal ψ 0 ![v0, -v0]) =
      5 * ∑ d : ZMod 5, (∑ s : ZMod 5, ‖ψ ![s + d, s - d]‖ ^ 2) ^ 2 := by
  let f : ZMod 5 → ℂ := fun d => ((∑ s : ZMod 5, ‖ψ ![s + d, s - d]‖ ^ 2 : ℝ) : ℂ)
  have hm (v0 : ZMod 5) : rVal ψ 0 ![v0, -v0] = ‖∑ d : ZMod 5, f d * χ ((2 * v0) * d)‖ ^ 2 := by
    unfold rVal
    congr 2
    rw [← Fintype.sum_equiv diagEquiv.symm
      (fun p => ((‖ψ ![p.1 + p.2, p.1 - p.2]‖ ^ 2 : ℝ) : ℂ) * χ ((2 * v0) * p.2))
      (fun x => star (ψ (x + 0)) * ω ^ (dot ![v0, -v0] x).val * ψ x)
      fun ⟨s, d⟩ => by
        change ((‖ψ ![s + d, s - d]‖ ^ 2 : ℝ) : ℂ) * χ ((2 * v0) * d) =
          star (ψ (![s + d, s - d] + 0)) * ω ^ (dot ![v0, -v0] ![s + d, s - d]).val * ψ ![s + d, s - d]
        rw [add_zero, show dot ![v0, -v0] ![s + d, s - d] = (2 * v0) * d by
          simp [dot, Fin.sum_univ_two]; ring]
        have hsq : star (ψ ![s + d, s - d]) * ψ ![s + d, s - d] =
            ((‖ψ ![s + d, s - d]‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        change _ = star (ψ ![s + d, s - d]) * χ ((2 * v0) * d) * ψ ![s + d, s - d]
        conv_rhs => rw [mul_right_comm, hsq]]
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun d _ => ?_
    dsimp only
    rw [← sum_mul, ← Complex.ofReal_sum]
  simp_rw [hm]
  have hre : (∑ v0 : ZMod 5, ‖∑ d : ZMod 5, f d * χ ((2 * v0) * d)‖ ^ 2) =
      ∑ k : ZMod 5, ‖∑ d : ZMod 5, f d * χ (k * d)‖ ^ 2 :=
    Fintype.sum_equiv mulTwoEquiv _ _ fun _ => rfl
  rw [hre, parseval1D f]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  dsimp only [f]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma sum_V3 (ψ : F2 → ℂ) :
    (∑ u0 : ZMod 5, ∑ v0 : ZMod 5, rVal ψ ![u0, u0] ![v0, v0]) =
      5 * ∑ s : ZMod 5, ∑ s' : ZMod 5,
        ‖∑ d : ZMod 5, star (ψ ![s + d, s - d]) * ψ ![s' + d, s' - d]‖ ^ 2 := by
  have hrow (u0 : ZMod 5) :
      (∑ v0 : ZMod 5, rVal ψ ![u0, u0] ![v0, v0]) =
        5 * ∑ s : ZMod 5, ‖∑ d : ZMod 5, star (ψ ![s + u0 + d, s + u0 - d]) * ψ ![s + d, s - d]‖ ^ 2 := by
    have hm (v0 : ZMod 5) : rVal ψ ![u0, u0] ![v0, v0] =
        ‖∑ s : ZMod 5, (∑ d : ZMod 5, star (ψ ![s + u0 + d, s + u0 - d]) * ψ ![s + d, s - d]) *
          χ ((2 * v0) * s)‖ ^ 2 := by
      unfold rVal χ
      congr 2
      rw [← Fintype.sum_equiv diagEquiv.symm
        (fun p => star (ψ ![p.1 + u0 + p.2, p.1 + u0 - p.2]) * ω ^ ((2 * v0) * p.1).val *
          ψ ![p.1 + p.2, p.1 - p.2])
        (fun x => star (ψ (x + ![u0, u0])) * ω ^ (dot ![v0, v0] x).val * ψ x)
        fun ⟨s, d⟩ => by
          change star (ψ ![s + u0 + d, s + u0 - d]) * ω ^ ((2 * v0) * s).val * ψ ![s + d, s - d] =
            star (ψ (![s + d, s - d] + ![u0, u0])) * ω ^ (dot ![v0, v0] ![s + d, s - d]).val *
              ψ ![s + d, s - d]
          have hadd : ![s + d, s - d] + ![u0, u0] = ![s + u0 + d, s + u0 - d] := by
            funext i; fin_cases i <;> simp <;> ring
          have hdot : dot ![v0, v0] ![s + d, s - d] = (2 * v0) * s := by
            simp [dot, Fin.sum_univ_two]; ring
          rw [hadd, hdot]]
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun s _ => ?_
      dsimp only
      rw [sum_mul]
      exact sum_congr rfl fun d _ => by ring
    simp_rw [hm]
    have hre : (∑ v0 : ZMod 5, ‖∑ s : ZMod 5,
        (∑ d : ZMod 5, star (ψ ![s + u0 + d, s + u0 - d]) * ψ ![s + d, s - d]) * χ ((2 * v0) * s)‖ ^ 2) =
        ∑ k : ZMod 5, ‖∑ s : ZMod 5,
          (∑ d : ZMod 5, star (ψ ![s + u0 + d, s + u0 - d]) * ψ ![s + d, s - d]) * χ (k * s)‖ ^ 2 :=
      Fintype.sum_equiv mulTwoEquiv _ _ fun _ => rfl
    rw [hre]
    exact parseval1D _
  simp_rw [hrow, ← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft s) _ _ fun u0 => ?_
  have hs : ‖∑ d : ZMod 5, star (ψ ![s + u0 + d, s + u0 - d]) * ψ ![s + d, s - d]‖ =
      ‖∑ d : ZMod 5, star (ψ ![s + d, s - d]) * ψ ![s + u0 + d, s + u0 - d]‖ := by
    rw [← norm_star, star_sum]
    congr 1
    exact sum_congr rfl fun d _ => by rw [star_mul, star_star]
  rw [hs]; rfl

private lemma sum_L3_all (ψ : F2 → ℂ) :
    (∑ u0 ∈ (univ : Finset (ZMod 5)).erase 0, ∑ v : F2, rVal ψ ![u0, u0] v) =
      25 * ((∑ d : ZMod 5, (∑ s : ZMod 5, ‖ψ ![s + d, s - d]‖ ^ 2) ^ 2) -
        ∑ x : F2, ‖ψ x‖ ^ 2 * ‖ψ x‖ ^ 2) := by
  simp_rw [row_sum, ← mul_sum]
  congr 1
  have hall : (∑ u0 : ZMod 5, ∑ x : F2, ‖ψ (x + ![u0, u0])‖ ^ 2 * ‖ψ x‖ ^ 2) =
      ∑ d : ZMod 5, (∑ s : ZMod 5, ‖ψ ![s + d, s - d]‖ ^ 2) ^ 2 := by
    have hpt (u0 : ZMod 5) :
        (∑ x : F2, ‖ψ (x + ![u0, u0])‖ ^ 2 * ‖ψ x‖ ^ 2) =
        ∑ d : ZMod 5, ∑ s : ZMod 5, ‖ψ ![s + u0 + d, s + u0 - d]‖ ^ 2 * ‖ψ ![s + d, s - d]‖ ^ 2 := by
      rw [sum_comm, ← Fintype.sum_prod_type
        (f := fun p : ZMod 5 × ZMod 5 => ‖ψ ![p.1 + u0 + p.2, p.1 + u0 - p.2]‖ ^ 2 * ‖ψ ![p.1 + p.2, p.1 - p.2]‖ ^ 2)]
      refine (Fintype.sum_equiv diagEquiv.symm _ _ fun ⟨s, d⟩ => ?_).symm
      have hadd : ![s + d, s - d] + ![u0, u0] = ![s + u0 + d, s + u0 - d] := by
        funext i; fin_cases i <;> simp <;> ring
      change ‖ψ ![s + u0 + d, s + u0 - d]‖ ^ 2 * ‖ψ ![s + d, s - d]‖ ^ 2 =
        ‖ψ (![s + d, s - d] + ![u0, u0])‖ ^ 2 * ‖ψ ![s + d, s - d]‖ ^ 2
      rw [hadd]
    simp_rw [hpt]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sq, mul_sum, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft s) _ _ fun _ => rfl
  rw [← hall, ← add_sum_erase _ _ (mem_univ (0 : ZMod 5))]
  have hz : (∑ x : F2, ‖ψ (x + ![0, 0])‖ ^ 2 * ‖ψ x‖ ^ 2) = ∑ x : F2, ‖ψ x‖ ^ 2 * ‖ψ x‖ ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [show (![0, 0] : F2) = 0 by funext i; fin_cases i <;> rfl, add_zero]
  rw [hz]; ring

private lemma algebraic_H2 (γ₃ M_anti M_diag c d3 d4 dr sB3 sR3 sA : ℝ)
    (hγ₃ : γ₃ ≤ 1 / 4 ∨ 13 / 25 ≤ γ₃)
    (hd3_eq : d3 = 5 * M_anti - 15 / 13)
    (hd4_eq : d4 = 5 * M_diag - 15 / 13)
    (hdr_eq : d3 + d4 + dr = 25 * c - 25 / 13)
    (hax_d : d3 ^ 2 / 4 + d4 ^ 2 / 4 + dr ^ 2 / 16 < 6 / 4225)
    (hcs_B3 : (5 * (γ₃ - M_anti) - 20 * (1 / 25 : ℝ)) ^ 2 ≤ 20 * sB3)
    (hcs_R3 : (25 * (M_diag - c) - 5 * (γ₃ - M_anti) - 80 * (1 / 25 : ℝ)) ^ 2 ≤ 80 * sR3)
    (hA_ge : sB3 + sR3 ≤ sA) :
    12 / 625 ≤ sA := by
  have hb3 : (5 / 4 : ℝ) * (γ₃ - 127 / 325 - d3 / 5) ^ 2 ≤ sB3 := by
    have heq : 5 * (γ₃ - M_anti) - 20 * (1 / 25 : ℝ) = 5 * (γ₃ - 127 / 325 - d3 / 5) := by
      linarith only [hd3_eq]
    have hsq : (5 * (γ₃ - 127 / 325 - d3 / 5)) ^ 2 = 25 * (γ₃ - 127 / 325 - d3 / 5) ^ 2 := by ring
    rw [heq, hsq] at hcs_B3
    linarith only [hcs_B3]
  have hr3 : (5 / 16 : ℝ) * (9 / 25 + 4 * d4 / 5 - dr / 5 - γ₃) ^ 2 ≤ sR3 := by
    have heq : 25 * (M_diag - c) - 5 * (γ₃ - M_anti) - 80 * (1 / 25 : ℝ) =
        5 * (9 / 25 + 4 * d4 / 5 - dr / 5 - γ₃) := by
      linarith only [hd3_eq, hd4_eq, hdr_eq]
    have hsq : (5 * (9 / 25 + 4 * d4 / 5 - dr / 5 - γ₃)) ^ 2 =
        25 * (9 / 25 + 4 * d4 / 5 - dr / 5 - γ₃) ^ 2 := by ring
    rw [heq, hsq] at hcs_R3
    linarith only [hcs_R3]
  have hLB3 : (5 / 4 : ℝ) * (γ₃ - 127 / 325 - d3 / 5) ^ 2 +
      (5 / 16 : ℝ) * (9 / 25 + 4 * d4 / 5 - dr / 5 - γ₃) ^ 2 ≤ sA := by
    linarith only [hA_ge, hb3, hr3]
  have hid : (5 / 4 : ℝ) * (γ₃ - 127 / 325 - d3 / 5) ^ 2 +
      (5 / 16 : ℝ) * (9 / 25 + 4 * d4 / 5 - dr / 5 - γ₃) ^ 2 +
      2 * (d3 ^ 2 / 4 + d4 ^ 2 / 4 + dr ^ 2 / 16 - 6 / 4225) - 12 / 625 =
      (11 / 20 : ℝ) * (d3 - 5 / 11 * (γ₃ - 127 / 325)) ^ 2 +
      (1 / 10 : ℝ) * (d4 + dr) ^ 2 +
      (15 / 16 : ℝ) * ((4 * d4 - dr) / 5 + (9 / 25 - γ₃) / 3) ^ 2 +
      ((25 / 22 : ℝ) * (γ₃ - 127 / 325) ^ 2 + (5 / 24 : ℝ) * (9 / 25 - γ₃) ^ 2 -
        12 / 4225 - 12 / 625) := by ring
  have hq : 0 ≤ (25 / 22 : ℝ) * (γ₃ - 127 / 325) ^ 2 + (5 / 24 : ℝ) * (9 / 25 - γ₃) ^ 2 -
      12 / 4225 - 12 / 625 := by
    rcases hγ₃ with hlo | hhi
    · have hqid : (25 / 22 : ℝ) * (γ₃ - 127 / 325) ^ 2 + (5 / 24 : ℝ) * (9 / 25 - γ₃) ^ 2 -
          12 / 4225 - 12 / 625 =
          (355 / 264 : ℝ) * (γ₃ - 1 / 4) ^ 2 + (12553 / 34320 : ℝ) * (1 / 4 - γ₃) +
          1337923 / 446160000 := by ring
      linarith only [hqid, hlo, sq_nonneg (γ₃ - 1 / 4)]
    · have hqid : (25 / 22 : ℝ) * (γ₃ - 127 / 325) ^ 2 + (5 / 24 : ℝ) * (9 / 25 - γ₃) ^ 2 -
          12 / 4225 - 12 / 625 =
          (355 / 264 : ℝ) * (γ₃ - 13 / 25) ^ 2 + (773 / 2145 : ℝ) * (γ₃ - 13 / 25) +
          7916 / 3485625 := by ring
      linarith only [hqid, hhi, sq_nonneg (γ₃ - 13 / 25)]
  have hgoal : 12 / 625 ≤ (5 / 4 : ℝ) * (γ₃ - 127 / 325 - d3 / 5) ^ 2 +
      (5 / 16 : ℝ) * (9 / 25 + 4 * d4 / 5 - dr / 5 - γ₃) ^ 2 := by
    linarith only [hid, hq, hax_d,
      sq_nonneg (d3 - 5 / 11 * (γ₃ - 127 / 325)),
      sq_nonneg (d4 + dr),
      sq_nonneg ((4 * d4 - dr) / 5 + (9 / 25 - γ₃) / 3)]
  exact hgoal.trans hLB3

theorem proof_H2 : OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1.H2 := by
  intro ψ hn hax γ₃ hγ₃
  let S : Finset F2 := (univ : Finset F2).erase 0
  let A : Finset F2 := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
  let Z0 : Finset (ZMod 5) := (univ : Finset (ZMod 5)).erase 0
  let L3 : Finset F2 := Z0.image fun u0 => ![u0, u0]
  let L4 : Finset F2 := Z0.image fun v0 => ![v0, -v0]
  have hinj3 : Function.Injective (fun t : ZMod 5 => (![t, t] : F2)) := fun x y h => congrFun h 0
  have hinj4 : Function.Injective (fun t : ZMod 5 => (![t, -t] : F2)) := fun x y h => congrFun h 0
  have hL3_sub : L3 ⊆ A := by
    intro u hu
    simp only [L3, mem_image, Z0, mem_erase, mem_univ, and_true] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h0 => ht (by simpa using congrFun h0 0), mem_univ _⟩,
      Or.inr (Or.inr rfl)⟩
  have hL4_subS : L4 ⊆ S := by
    intro v hv
    simp only [L4, mem_image, Z0, mem_erase, mem_univ, and_true] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    exact mem_erase.mpr ⟨fun h0 => ht (by simpa using congrFun h0 0), mem_univ _⟩
  have hdisj34 : Disjoint L3 L4 := by
    rw [disjoint_left]
    intro v h3 h4
    simp only [L3, L4, mem_image, Z0, mem_erase, mem_univ, and_true] at h3 h4
    obtain ⟨t3, ht3, rfl⟩ := h3
    obtain ⟨t4, _, heq⟩ := h4
    have h0 : t3 = t4 := by simpa using (congrFun heq 0).symm
    have h1 : t3 = -t4 := by simpa using (congrFun heq 1).symm
    have h2t : (2 : ZMod 5) * t3 = 0 := by linear_combination h0 + h1
    exact ht3 ((by decide : ∀ x : ZMod 5, 2 * x = 0 → x = 0) t3 h2t)
  have hA_ge : (∑ u ∈ L3, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2) ≤
      ∑ u ∈ A, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hL3_sub fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
  -- Partition S into L3 (size 4), L4 (size 4), S_rem (size 16)
  let S_rem : Finset F2 := S \ (L3 ∪ L4)
  have h34_sub : L3 ∪ L4 ⊆ S := union_subset (hL3_sub.trans (filter_subset _ _)) hL4_subS
  have hcardZ0 : Z0.card = 4 := by simp [Z0, ZMod.card]
  have hcardL3 : L3.card = 4 := by rw [card_image_of_injective _ hinj3, hcardZ0]
  have hcardL4 : L4.card = 4 := by rw [card_image_of_injective _ hinj4, hcardZ0]
  have hcardS : S.card = 24 := by simp [S, F2, ZMod.card]
  have hcardRem : S_rem.card = 16 := by
    rw [show S_rem = S \ (L3 ∪ L4) from rfl, card_sdiff_of_subset h34_sub,
      card_union_of_disjoint hdisj34, hcardS, hcardL3, hcardL4]
  let M_anti := ∑ s : ZMod 5, (∑ d : ZMod 5, ‖ψ ![s + d, s - d]‖ ^ 2) ^ 2
  let M_diag := ∑ d : ZMod 5, (∑ s : ZMod 5, ‖ψ ![s + d, s - d]‖ ^ 2) ^ 2
  let c := ∑ x : F2, ‖ψ x‖ ^ 2 * ‖ψ x‖ ^ 2
  have h00 : rVal ψ 0 0 = 1 := rVal_zero_zero ψ hn
  have hsum_L3_r0 : ∑ v ∈ L3, rVal ψ 0 v = 5 * M_anti - 1 := by
    rw [sum_image fun _ _ _ _ h => hinj3 h, sum_erase_eq_sub (mem_univ (0 : ZMod 5)),
      show (![0, 0] : F2) = 0 by funext i; fin_cases i <;> rfl, h00, sum_r0_antidiag]
  have hsum_L4_r0 : ∑ v ∈ L4, rVal ψ 0 v = 5 * M_diag - 1 := by
    rw [sum_image fun _ _ _ _ h => hinj4 h, sum_erase_eq_sub (mem_univ (0 : ZMod 5)),
      show (![0, -(0 : ZMod 5)] : F2) = 0 by funext i; fin_cases i <;> simp, h00, sum_r0_diag]
  have hsum_S_r0 : ∑ v ∈ S, rVal ψ 0 v = 25 * c - 1 := by
    have h := row_sum ψ 0
    rw [← add_sum_erase _ _ (mem_univ (0 : F2)), h00] at h
    have hc' : (∑ x : F2, ‖ψ (x + 0)‖ ^ 2 * ‖ψ x‖ ^ 2) = c := by simp [c]
    rw [hc'] at h; linarith
  let d3 : ℝ := ∑ v ∈ L3, (rVal ψ 0 v - 1 / 26)
  let d4 : ℝ := ∑ v ∈ L4, (rVal ψ 0 v - 1 / 26)
  let dr : ℝ := ∑ v ∈ S_rem, (rVal ψ 0 v - 1 / 26)
  have hd3_eq : d3 = 5 * M_anti - 15 / 13 := by
    dsimp only [d3]; rw [sum_sub_distrib, hsum_L3_r0, sum_const, hcardL3, nsmul_eq_mul]
    norm_num; ring
  have hd4_eq : d4 = 5 * M_diag - 15 / 13 := by
    dsimp only [d4]; rw [sum_sub_distrib, hsum_L4_r0, sum_const, hcardL4, nsmul_eq_mul]
    norm_num; ring
  have hdr_eq : d3 + d4 + dr = 25 * c - 25 / 13 := by
    have h1 : d3 + d4 + dr = ∑ v ∈ S, (rVal ψ 0 v - 1 / 26) := by
      dsimp only [d3, d4, dr]
      rw [← sum_union hdisj34, ← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset h34_sub]
    rw [h1, sum_sub_distrib, hsum_S_r0, sum_const, hcardS, nsmul_eq_mul]
    norm_num; ring
  have hax_d : d3 ^ 2 / 4 + d4 ^ 2 / 4 + dr ^ 2 / 16 < 6 / 4225 := by
    have hcs3 := sq_sum_le_card_mul_sum_sq (s := L3) (f := fun v => rVal ψ 0 v - 1 / 26)
    have hcs4 := sq_sum_le_card_mul_sum_sq (s := L4) (f := fun v => rVal ψ 0 v - 1 / 26)
    have hcsr := sq_sum_le_card_mul_sum_sq (s := S_rem) (f := fun v => rVal ψ 0 v - 1 / 26)
    rw [hcardL3] at hcs3
    rw [hcardL4] at hcs4
    rw [hcardRem] at hcsr
    push_cast at hcs3 hcs4 hcsr
    have htot : (∑ v ∈ L3, (rVal ψ 0 v - 1 / 26) ^ 2) + (∑ v ∈ L4, (rVal ψ 0 v - 1 / 26) ^ 2) +
        (∑ v ∈ S_rem, (rVal ψ 0 v - 1 / 26) ^ 2) = ∑ v ∈ S, (rVal ψ 0 v - 1 / 26) ^ 2 := by
      rw [← sum_union hdisj34, ← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset h34_sub]
    have hax' : ∑ v ∈ S, (rVal ψ 0 v - 1 / 26) ^ 2 < 6 / 4225 := hax
    change d3 ^ 2 ≤ 4 * _ at hcs3
    change d4 ^ 2 ≤ 4 * _ at hcs4
    change dr ^ 2 ≤ 16 * _ at hcsr
    linarith
  -- 2-block Cauchy-Schwarz on L3 × F2
  let V_diag : Finset F2 := (univ : Finset (ZMod 5)).image fun v0 => ![v0, v0]
  have hcardVd : V_diag.card = 5 := by rw [card_image_of_injective _ hinj3, card_univ]; simp [ZMod.card]
  let B3 : Finset (F2 × F2) := L3 ×ˢ V_diag
  let R3 : Finset (F2 × F2) := L3 ×ˢ (univ \ V_diag)
  have hcardB3 : B3.card = 20 := by rw [card_product, hcardL3, hcardVd]
  have hcardR3 : R3.card = 80 := by
    rw [card_product, hcardL3, card_sdiff_of_subset (subset_univ _), card_univ,
      show Fintype.card F2 = 25 by simp [F2, ZMod.card], hcardVd]
  have hsum_B3 : ∑ p ∈ B3, rVal ψ p.1 p.2 = 5 * (γ₃ - M_anti) := by
    dsimp only [B3, L3, V_diag, Z0]
    rw [sum_product, sum_image fun _ _ _ _ h => hinj3 h]
    simp_rw [sum_image fun _ _ _ _ h => hinj3 h]
    rw [sum_erase_eq_sub (mem_univ (0 : ZMod 5)),
      show (![0, 0] : F2) = 0 by funext i; fin_cases i <;> rfl, sum_r0_antidiag, sum_V3]
    ring
  have hL3_tot : ∑ p ∈ L3 ×ˢ (univ : Finset F2), rVal ψ p.1 p.2 = 25 * (M_diag - c) := by
    rw [sum_product, sum_image fun _ _ _ _ h => hinj3 h, sum_L3_all]
  have hsplit3 (f : F2 × F2 → ℝ) :
      (∑ p ∈ L3 ×ˢ (univ : Finset F2), f p) = (∑ p ∈ B3, f p) + ∑ p ∈ R3, f p := by
    have hdisj : Disjoint B3 R3 := by
      rw [disjoint_left]; intro p h1 h2
      exact (mem_sdiff.mp (mem_product.mp h2).2).2 (mem_product.mp h1).2
    have hunion : B3 ∪ R3 = L3 ×ˢ (univ : Finset F2) := by
      ext p; simp only [B3, R3, mem_union, mem_product, mem_sdiff, mem_univ, true_and, and_true]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro h1; by_cases h2 : p.2 ∈ V_diag
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
    rw [← sum_union hdisj, hunion]
  have hsum_R3 : ∑ p ∈ R3, rVal ψ p.1 p.2 = 25 * (M_diag - c) - 5 * (γ₃ - M_anti) := by
    have hs := hsplit3 (fun p => rVal ψ p.1 p.2)
    rw [hL3_tot, hsum_B3] at hs; linarith
  have hcs_B3 := sq_sum_le_card_mul_sum_sq (s := B3) (f := fun p => rVal ψ p.1 p.2 - 1 / 25)
  have hcs_R3 := sq_sum_le_card_mul_sum_sq (s := R3) (f := fun p => rVal ψ p.1 p.2 - 1 / 25)
  rw [sum_sub_distrib, hsum_B3, sum_const, hcardB3, nsmul_eq_mul] at hcs_B3
  rw [sum_sub_distrib, hsum_R3, sum_const, hcardR3, nsmul_eq_mul] at hcs_R3
  push_cast at hcs_B3 hcs_R3
  have hs3 : (∑ u ∈ L3, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2) =
      (∑ p ∈ B3, (rVal ψ p.1 p.2 - 1 / 25) ^ 2) + ∑ p ∈ R3, (rVal ψ p.1 p.2 - 1 / 25) ^ 2 := by
    rw [← sum_product (f := fun p : F2 × F2 => (rVal ψ p.1 p.2 - 1 / 25) ^ 2)]
    exact hsplit3 _
  rw [hs3] at hA_ge
  exact algebraic_H2 γ₃ M_anti M_diag c d3 d4 dr _ _ _ hγ₃ hd3_eq hd4_eq hdr_eq hax_d
    hcs_B3 hcs_R3 hA_ge

end OMA.P_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H2

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1.H2 :=
  OMA.P_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H2.proof_H2
