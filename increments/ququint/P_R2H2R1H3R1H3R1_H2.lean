import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# Diagonal symplectic bipartition cutoff for `R2.H2.R1.H3.R1.H3.R1.H2`
Credit: Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh).
Character/Parseval setup adapted from @longvvy's R2.H1 (#388642, Apache-2.0).

Proves `OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1_H3_R1.H2`:
applying the invertible `(ℤ/5ℤ)²`-linear change of coordinates `φ(s, d) = ψ(s + d, s - d)` preserves
normalization and stabilizer purity `purity φ = purity ψ` while identifying the diagonal bipartite
purity `γ₃(ψ)` with the standard coordinate bipartition purity `cutPurity φ`.
Using 1D Parseval along each factor and Cauchy–Schwarz across the `1 + 24 + 24 + 576` partition of
`(ℤ/5ℤ)⁴`, we obtain `25 / 13 + (13 / 144) * (5 * γ₃ - 25 / 13) ^ 2 ≤ 25 * purity ψ`, whence
`γ₃ ≤ 1 / 4 ∨ 13 / 25 ≤ γ₃` forces `49 / 625 ≤ purity ψ`.
-/

namespace OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1_H3_R1_H2

open OMA.S_two_ququint_maximal_stabilizer_entropy Finset

private abbrev F4 := F2 × F2

private noncomputable def χ (a : ZMod 5) : ℂ := ω ^ a.val

private noncomputable def weylPow (ψ : F2 → ℂ) (a : F4) : ℝ :=
  ‖∑ x : F2, star (ψ (x + a.1)) * ω ^ (dot a.2 x).val * ψ x‖ ^ 2

private noncomputable def cutPurity (ψ : F2 → ℂ) : ℝ :=
  ∑ i : ZMod 5, ∑ j : ZMod 5, ‖∑ k : ZMod 5, star (ψ ![i, k]) * ψ ![j, k]‖ ^ 2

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

private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 :=
  { toFun := fun x => (x 0, x 1)
    invFun := fun p => ![p.1, p.2]
    left_inv := fun x => by funext i; fin_cases i <;> rfl
    right_inv := fun _ => rfl }

private lemma f2_eta (x : F2) : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl

private lemma parseval1D (f : ZMod 5 → ℂ) :
    (∑ v : ZMod 5, ‖∑ x : ZMod 5, f x * χ (v * x)‖ ^ 2) = 5 * ∑ x : ZMod 5, ‖f x‖ ^ 2 := by
  have hmul (v : ZMod 5) :
      ((‖∑ x : ZMod 5, f x * χ (v * x)‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : ZMod 5, ∑ y : ZMod 5, f x * star (f y) * χ (v * (x - y)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [star_mul, star_chi]
    have hsub : v * (x - y) = v * x + -(v * y) := by ring
    rw [hsub, chi_add]; ring
  have htot := congrArg Complex.re <| calc
    ((∑ v : ZMod 5, ‖∑ x : ZMod 5, f x * χ (v * x)‖ ^ 2 : ℝ) : ℂ)
        = ∑ v : ZMod 5, ∑ x : ZMod 5, ∑ y : ZMod 5, f x * star (f y) * χ (v * (x - y)) := by
          rw [Complex.ofReal_sum]; exact sum_congr rfl fun v _ => hmul v
    _ = ∑ x : ZMod 5, ∑ y : ZMod 5, f x * star (f y) * (∑ v : ZMod 5, χ ((x - y) * v)) := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun v _ => by congr 1; congr 1; ring
    _ = ∑ x : ZMod 5, f x * star (f x) * 5 := by
          refine sum_congr rfl fun x _ => ?_
          simp_rw [sum_chi_zmod, sub_eq_zero]; simp
    _ = ((5 * ∑ x : ZMod 5, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]; ring
  simpa only [Complex.ofReal_re] using htot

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
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj']
  simp_rw [hnorm_sq]
  calc
    ∑ v : F2, (∑ w : F2, g w * χ (dot v w)) * star (∑ w : F2, g w * χ (dot v w))
        = ∑ v : F2, ∑ w₁ : F2, ∑ w₂ : F2, g w₁ * star (g w₂) * χ (dot v (w₁ - w₂)) := by
          refine sum_congr rfl fun v _ => ?_
          rw [star_sum, sum_mul]
          refine sum_congr rfl fun w₁ _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun w₂ _ => ?_
          rw [star_mul, star_chi, dot_sub_right, sub_eq_add_neg, chi_add]; ring
    _ = ∑ w₁ : F2, ∑ w₂ : F2, g w₁ * star (g w₂) * (∑ v : F2, χ (dot v (w₁ - w₂))) := by
          rw [sum_comm]
          refine sum_congr rfl fun w₁ _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun w₂ _ => (mul_sum _ _ _).symm
    _ = ∑ w₁ : F2, ∑ w₂ : F2, if w₁ = w₂ then (25 : ℂ) * (g w₁ * star (g w₂)) else 0 := by
          refine sum_congr rfl fun w₁ _ => sum_congr rfl fun w₂ _ => ?_
          rw [sum_chi_dot]
          by_cases h : w₁ = w₂
          · subst h; simp [mul_comm]
          · simp [h, sub_ne_zero.mpr h]
    _ = 25 * ∑ w : F2, g w * star (g w) := by simp [mul_sum]

private lemma weylPow_zero (ψ : F2 → ℂ) (hn : IsNormalized ψ) : weylPow ψ 0 = 1 := by
  unfold weylPow
  have hd (x : F2) : dot (0 : F2) x = 0 := by simp [dot]
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero, hd, ZMod.val_zero, pow_zero, mul_one]
  have hterm (x : F2) : star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [show (∑ x : F2, star (ψ x) * ψ x) = ((∑ x : F2, ‖ψ x‖ ^ 2 : ℝ) : ℂ) by
    rw [Complex.ofReal_sum]; exact sum_congr rfl fun x _ => hterm x, hn]
  simp

private lemma weylPow_sum (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∑ a : F4, weylPow ψ a = 25 := by
  rw [Fintype.sum_prod_type]
  have hrow (u : F2) : (∑ v : F2, weylPow ψ (u, v)) = 25 * ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
    have h1 : (∑ v : F2, weylPow ψ (u, v)) =
        ∑ v : F2, ‖∑ x : F2, (star (ψ (x + u)) * ψ x) * χ (dot v x)‖ ^ 2 := by
      refine sum_congr rfl fun v _ => ?_
      unfold weylPow χ; congr 2
      exact sum_congr rfl fun x _ => by ring
    rw [h1, parseval2D]
    congr 1
    exact sum_congr rfl fun x _ => by simp only [norm_mul, norm_star, mul_pow]
  simp_rw [hrow, ← mul_sum]
  rw [sum_comm]
  have hinner (x : F2) : (∑ u : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) = ‖ψ x‖ ^ 2 := by
    rw [← sum_mul]
    have hsh : (∑ u : F2, ‖ψ (x + u)‖ ^ 2) = 1 :=
      (Fintype.sum_equiv (Equiv.addLeft x) _ (fun y => ‖ψ y‖ ^ 2) fun _ => rfl).trans hn
    rw [hsh, one_mul]
  simp_rw [hinner]
  rw [show ∑ x : F2, ‖ψ x‖ ^ 2 = 1 from hn, mul_one]

private lemma purity_eq_weylPow (ψ : F2 → ℂ) :
    25 * ((1 / 25 : ℝ) * ∑ u : F2, ∑ v : F2,
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2) =
    ∑ a : F4, weylPow ψ a ^ 2 := by
  rw [Fintype.sum_prod_type]
  unfold weylPow
  ring

private lemma sideA_eq_cutPurity (ψ : F2 → ℂ) :
    (∑ p : ZMod 5 × ZMod 5, weylPow ψ (![p.1, 0], ![p.2, 0])) = 5 * cutPurity ψ := by
  rw [Fintype.sum_prod_type]
  have hrow (u0 : ZMod 5) :
      (∑ v0 : ZMod 5, weylPow ψ (![u0, 0], ![v0, 0])) =
        5 * ∑ x0 : ZMod 5, ‖∑ x1 : ZMod 5, star (ψ ![x0 + u0, x1]) * ψ ![x0, x1]‖ ^ 2 := by
    have hmatch (v0 : ZMod 5) : weylPow ψ (![u0, 0], ![v0, 0]) =
        ‖∑ x0 : ZMod 5, (∑ x1 : ZMod 5, star (ψ ![x0 + u0, x1]) * ψ ![x0, x1]) * χ (v0 * x0)‖ ^ 2 := by
      unfold weylPow χ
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
      refine sum_congr rfl fun x0 _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun x1 _ => by ring
    simp_rw [hmatch]
    exact parseval1D _
  simp_rw [hrow, ← mul_sum]
  congr 1
  unfold cutPurity
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j => ?_
  have hs : ‖∑ k : ZMod 5, star (ψ ![i + j, k]) * ψ ![i, k]‖ =
      ‖∑ k : ZMod 5, star (ψ ![i, k]) * ψ ![i + j, k]‖ := by
    rw [← norm_star, star_sum]
    congr 1
    exact sum_congr rfl fun k _ => by rw [star_mul, star_star]
  rw [hs]
  rfl

private lemma sideB_eq_cutPurity (ψ : F2 → ℂ) :
    (∑ p : ZMod 5 × ZMod 5, weylPow ψ (![0, p.1], ![0, p.2])) = 5 * cutPurity ψ := by
  have hre_sq (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
    have h := congrArg Complex.re (show ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def])
    simpa only [Complex.ofReal_re] using h
  have hcutB : cutPurity (fun x => ψ ![x 1, x 0]) = cutPurity ψ := by
    have hswap (i j : ZMod 5) : ψ ![![i, j] 1, ![i, j] 0] = ψ ![j, i] := rfl
    unfold cutPurity
    simp_rw [hswap]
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
  rw [← hcutB, ← sideA_eq_cutPurity (fun x => ψ ![x 1, x 0])]
  refine sum_congr rfl fun p _ => ?_
  unfold weylPow
  congr 2
  let sw : F2 ≃ F2 :=
    { toFun := fun x => ![x 1, x 0]
      invFun := fun x => ![x 1, x 0]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun x => by funext i; fin_cases i <;> rfl }
  refine Fintype.sum_equiv sw _ _ fun x => ?_
  have h1 : x + ![0, p.1] = ![x 0, x 1 + p.1] := by funext i; fin_cases i <;> simp
  have h2 : dot ![0, p.2] x = dot ![p.2, 0] (sw x) := by simp [dot, sw, Fin.sum_univ_two]
  rw [h1, h2]
  dsimp only [sw, Equiv.coe_fn_mk]
  have h3 : ![x 1, x 0] + ![p.1, 0] = ![x 1 + p.1, x 0] := by funext i; fin_cases i <;> simp
  rw [h3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, f2_eta x]

private lemma bipartition_lower (φ : F2 → ℂ) (hn : IsNormalized φ) :
    25 / 13 + 13 / 144 * (5 * cutPurity φ - 25 / 13) ^ 2 ≤ ∑ a : F4, weylPow φ a ^ 2 := by
  let SA : Finset F4 := ((univ : Finset (ZMod 5 × ZMod 5)).erase 0).image fun p => (![p.1, 0], ![p.2, 0])
  let SB : Finset F4 := ((univ : Finset (ZMod 5 × ZMod 5)).erase 0).image fun p => (![0, p.1], ![0, p.2])
  let S0 : Finset F4 := {0}
  let SAB : Finset F4 := univ \ (S0 ∪ SA ∪ SB)
  have hinjA : Function.Injective (fun p : ZMod 5 × ZMod 5 => ((![p.1, 0], ![p.2, 0]) : F4)) := by
    intro p q h
    exact Prod.ext (congrFun (congrArg Prod.fst h) 0) (congrFun (congrArg Prod.snd h) 0)
  have hinjB : Function.Injective (fun p : ZMod 5 × ZMod 5 => ((![0, p.1], ![0, p.2]) : F4)) := by
    intro p q h
    exact Prod.ext (congrFun (congrArg Prod.fst h) 1) (congrFun (congrArg Prod.snd h) 1)
  have hdisj0A : Disjoint S0 SA := by
    rw [disjoint_singleton_left]
    simp only [SA, mem_image, mem_erase, mem_univ, and_true, not_exists, not_and]
    intro p hp he
    exact hp (Prod.ext (congrFun (congrArg Prod.fst he) 0) (congrFun (congrArg Prod.snd he) 0))
  have hdisj0B : Disjoint S0 SB := by
    rw [disjoint_singleton_left]
    simp only [SB, mem_image, mem_erase, mem_univ, and_true, not_exists, not_and]
    intro p hp he
    exact hp (Prod.ext (congrFun (congrArg Prod.fst he) 1) (congrFun (congrArg Prod.snd he) 1))
  have hdisjAB : Disjoint SA SB := by
    rw [disjoint_left]
    intro a ha hb
    simp only [SA, SB, mem_image, mem_erase, mem_univ, and_true] at ha hb
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, _, hq⟩ := hb
    exact hp (Prod.ext (congrFun (congrArg Prod.fst hq) 0).symm (congrFun (congrArg Prod.snd hq) 0).symm)
  have hcardA : SA.card = 24 := by
    rw [card_image_of_injective _ hinjA, card_erase_of_mem (mem_univ _), card_univ]; simp [ZMod.card]
  have hcardB : SB.card = 24 := by
    rw [card_image_of_injective _ hinjB, card_erase_of_mem (mem_univ _), card_univ]; simp [ZMod.card]
  have hcardU : (S0 ∪ SA ∪ SB).card = 49 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj0B, hdisjAB⟩),
      card_union_of_disjoint hdisj0A, card_singleton, hcardA, hcardB]
  have hcardAB : SAB.card = 576 := by
    rw [show SAB = univ \ (S0 ∪ SA ∪ SB) from rfl, card_sdiff, inter_univ, card_univ,
      show Fintype.card F4 = 625 by simp [F4, F2, ZMod.card], hcardU]
  have hsumA : ∑ a ∈ SA, weylPow φ a = 5 * cutPurity φ - 1 := by
    rw [sum_image fun x _ y _ h => hinjA h, sum_erase_eq_sub (mem_univ _),
      show (![(0 : ZMod 5 × ZMod 5).1, 0], ![(0 : ZMod 5 × ZMod 5).2, 0]) = (0 : F4) by
        ext i <;> fin_cases i <;> rfl,
      weylPow_zero φ hn, sideA_eq_cutPurity]
  have hsumB : ∑ a ∈ SB, weylPow φ a = 5 * cutPurity φ - 1 := by
    rw [sum_image fun x _ y _ h => hinjB h, sum_erase_eq_sub (mem_univ _),
      show (![0, (0 : ZMod 5 × ZMod 5).1], ![0, (0 : ZMod 5 × ZMod 5).2]) = (0 : F4) by
        ext i <;> fin_cases i <;> rfl,
      weylPow_zero φ hn, sideB_eq_cutPurity]
  have hsplit (f : F4 → ℝ) :
      (∑ a : F4, f a) = f 0 + (∑ a ∈ SA, f a) + (∑ a ∈ SB, f a) + ∑ a ∈ SAB, f a := by
    have hunion : (S0 ∪ SA ∪ SB) ∪ SAB = univ := union_sdiff_of_subset (subset_univ _)
    have hdisj : Disjoint (S0 ∪ SA ∪ SB) SAB := disjoint_sdiff_self_right
    have := sum_union hdisj (f := f)
    rw [hunion] at this
    rw [this, sum_union (disjoint_union_left.mpr ⟨hdisj0B, hdisjAB⟩),
      sum_union hdisj0A, sum_singleton]
  have hsumAB : ∑ a ∈ SAB, weylPow φ a = 26 - 10 * cutPurity φ := by
    have ht := hsplit (weylPow φ)
    rw [weylPow_sum φ hn, weylPow_zero φ hn, hsumA, hsumB] at ht
    linarith only [ht]
  have hcsA := sq_sum_le_card_mul_sum_sq (s := SA) (f := weylPow φ)
  have hcsB := sq_sum_le_card_mul_sum_sq (s := SB) (f := weylPow φ)
  have hcsAB := sq_sum_le_card_mul_sum_sq (s := SAB) (f := weylPow φ)
  rw [hcardA, hsumA] at hcsA
  rw [hcardB, hsumB] at hcsB
  rw [hcardAB, hsumAB] at hcsAB
  push_cast at hcsA hcsB hcsAB
  have hp := hsplit (fun a => weylPow φ a ^ 2)
  rw [weylPow_zero φ hn, one_pow] at hp
  linarith only [hp, hcsA, hcsB, hcsAB]

/-- Linear symplectic shear `M(s, d) = (s + d, s - d)` on `(ℤ/5ℤ)²`. -/
private def diagEquiv : F2 ≃ F2 where
  toFun x := ![x 0 + x 1, x 0 - x 1]
  invFun y := ![3 * (y 0 + y 1), 3 * (y 0 - y 1)]
  left_inv x := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    funext i; fin_cases i
    · change 3 * (x 0 + x 1 + (x 0 - x 1)) = x 0; linear_combination x 0 * h5
    · change 3 * (x 0 + x 1 - (x 0 - x 1)) = x 1; linear_combination x 1 * h5
  right_inv y := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    funext i; fin_cases i
    · change 3 * (y 0 + y 1) + 3 * (y 0 - y 1) = y 0; linear_combination y 0 * h5
    · change 3 * (y 0 + y 1) - 3 * (y 0 - y 1) = y 1; linear_combination y 1 * h5

private lemma diagEquiv_add (x u : F2) : diagEquiv (x + u) = diagEquiv x + diagEquiv u := by
  funext i; fin_cases i
  · change (x 0 + u 0) + (x 1 + u 1) = (x 0 + x 1) + (u 0 + u 1); ring
  · change (x 0 + u 0) - (x 1 + u 1) = (x 0 - x 1) + (u 0 - u 1); ring

/-- Contragredient map `M⁻ᵀ(v) = (3(v₀ + v₁), 3(v₀ - v₁))` satisfying `dot (M⁻ᵀ v) (M x) = dot v x`. -/
private def dualDiagEquiv : F2 ≃ F2 := diagEquiv.symm

private lemma dot_dual_diag (v x : F2) : dot (dualDiagEquiv v) (diagEquiv x) = dot v x := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  simp only [dot, Fin.sum_univ_two, dualDiagEquiv, diagEquiv, Equiv.coe_fn_symm_mk,
    Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (v 0 * x 0 + v 1 * x 1) * h5

private lemma sum_weylPow_diagEquiv (ψ : F2 → ℂ) :
    (∑ a : F4, weylPow (fun x => ψ (diagEquiv x)) a ^ 2) = ∑ a : F4, weylPow ψ a ^ 2 := by
  let e4 : F4 ≃ F4 := Equiv.prodCongr diagEquiv dualDiagEquiv
  refine Fintype.sum_equiv e4 _ _ fun ⟨u, v⟩ => ?_
  dsimp only [e4, weylPow]
  simp only [Equiv.prodCongr_apply, Prod.map_apply]
  congr 3
  refine Fintype.sum_equiv diagEquiv _ _ fun x => ?_
  rw [diagEquiv_add, dot_dual_diag]

theorem proof_H2 : OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1_H3_R1.H2 := by
  intro ψ hn γ₃ hγ
  let φ : F2 → ℂ := fun x => ψ (diagEquiv x)
  have hφn : IsNormalized φ :=
    (Fintype.sum_equiv diagEquiv (fun x => ‖φ x‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl).trans hn
  have hγ_eq : γ₃ = cutPurity φ := by
    dsimp only [γ₃, cutPurity, φ, diagEquiv]
    rfl
  have hb := bipartition_lower φ hφn
  rw [sum_weylPow_diagEquiv ψ, ← purity_eq_weylPow ψ, ← hγ_eq] at hb
  rcases hγ with h1 | h2
  · nlinarith only [hb, h1]
  · nlinarith only [hb, h2]

end OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1_H3_R1.H2 :=
  OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1_H3_R1_H2.proof_H2
