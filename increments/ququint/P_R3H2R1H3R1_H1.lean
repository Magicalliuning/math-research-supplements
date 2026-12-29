import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H3_R1
import Mathlib

/-!
# Proof of R3.H2.R1.H3.R1.H1: coupled dual-bipartition ellipsoid cutoff on the 3-direction core
Credit: Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh).

Proves `OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H3_R1.H1`:
for any normalized two-ququint state `ψ` with `∑_{v ≠ 0} (r ψ 0 v - 1/26)^2 < 6/4225`,
if the standard and diagonal bipartite reduced purities `(γ, γ₃)` satisfy
`121 / 5000 ≤ (5 / 2) * (γ - 127 / 325)^2 + (5 / 4) * (γ₃ - 127 / 325)^2`,
then `12 / 15625 ≤ V_A + E_A`.

Method:
1. Convert `25 * (V_A + E_A) = ∑ u ∈ A, ∑ v, (r ψ u v - 1/25)^2` via 2D Parseval (`row_dev_eq`).
2. Partition the 60 symplectic bipartition labels inside `A × F₂` into the disjoint subsets
   `B₁ ∪ B₂ = (L₁ ×ˢ V_{v₀}) ∪ (L₂ ×ˢ V_{v₁})` (40 labels, sum `10 * γ - 5 * (M_row + M_col)`)
   and `B₃ = L₃ ×ˢ V_diag` (20 labels, sum `5 * (γ₃ - M_anti)`).
3. On the vertical axis `S = F₂ \ {0}`, the three 4-element lines `L₁, L₂, L₃` are pairwise
   disjoint, giving `a^2 / 8 + d₃^2 / 4 < 6 / 4225` where
   `a = 5 * (M_row + M_col) - 30 / 13` and `d₃ = 5 * M_anti - 15 / 13`.
4. Cauchy–Schwarz on `B₁ ∪ B₂` (40) and `B₃` (20) plus the exact SOS identity
   `(5/2)*(x - a/10)^2 + (5/4)*(y - d₃/5)^2 + (8/5)*(a^2/8 + d₃^2/4)
     = (8/9)*((5/2)*x^2 + (5/4)*y^2) + (5/18)*(x - 9*a/10)^2 + (5/36)*(y - 9*d₃/5)^2`
   closes `12 / 625 ≤ 25 * (V_A + E_A)` in one step.
-/

namespace OMA.P_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H3_R1_H1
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
    intro h0; rw [h0, zero_mul] at h2; exact zero_ne_one h2
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma chi_ne_one {a : ZMod 5} (ha : a ≠ 0) : χ a ≠ 1 := by
  intro h1
  unfold χ ω at h1
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero (by norm_num)
      exact_mod_cast Real.pi_ne_zero
    · exact Complex.I_ne_zero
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
    · change 3 * (x 0 + x 1) + 3 * (x 0 - x 1) = x 0
      linear_combination (x 0) * h5
    · change 3 * (x 0 + x 1) - 3 * (x 0 - x 1) = x 1
      linear_combination (x 1) * h5
  right_inv p := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    ext
    · change 3 * ((p.1 + p.2) + (p.1 - p.2)) = p.1
      linear_combination p.1 * h5
    · change 3 * ((p.1 + p.2) - (p.1 - p.2)) = p.2
      linear_combination p.2 * h5

private def mulTwoEquiv : ZMod 5 ≃ ZMod 5 where
  toFun a := 2 * a
  invFun a := 3 * a
  left_inv a := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    linear_combination a * h5
  right_inv a := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    linear_combination a * h5

private lemma f2_eta (x : F2) : ![x 0, x 1] = x := by
  funext i; fin_cases i <;> rfl

private lemma parseval1D (f : ZMod 5 → ℂ) :
    (∑ k : ZMod 5, ‖∑ x : ZMod 5, f x * χ (k * x)‖ ^ 2) = 5 * ∑ x : ZMod 5, ‖f x‖ ^ 2 := by
  have htot : ((∑ k : ZMod 5, ‖∑ x : ZMod 5, f x * χ (k * x)‖ ^ 2 : ℝ) : ℂ) =
      ((5 * ∑ x : ZMod 5, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    calc
      ((∑ k : ZMod 5, ‖∑ x : ZMod 5, f x * χ (k * x)‖ ^ 2 : ℝ) : ℂ)
          = ∑ k : ZMod 5, (∑ x : ZMod 5, f x * χ (k * x)) * star (∑ x : ZMod 5, f x * χ (k * x)) := by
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
          = ∑ p : ZMod 5 × ZMod 5, χ (z 0 * p.1) * χ (z 1 * p.2) :=
            Fintype.sum_equiv f2Equiv _ _ fun v => by
              change χ (dot v z) = χ (z 0 * v 0) * χ (z 1 * v 1)
              simp only [dot, Fin.sum_univ_two]
              rw [← chi_add]; congr 1; ring
      _ = ∑ v0 : ZMod 5, ∑ v1 : ZMod 5, χ (z 0 * v0) * χ (z 1 * v1) := Fintype.sum_prod_type _
      _ = (∑ v0 : ZMod 5, χ (z 0 * v0)) * (∑ v1 : ZMod 5, χ (z 1 * v1)) := by
            rw [sum_mul]; exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
  rw [hsplit, sum_chi_zmod, sum_chi_zmod]
  by_cases hz : z = 0
  · subst hz; simp; norm_num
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

private lemma row_sq (ψ : F2 → ℂ) (u : F2) :
    (∑ v : F2, rVal ψ u v ^ 2) =
      25 * (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 +
      25 * ∑ w ∈ (univ : Finset F2).erase 0,
        ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
  let g : F2 → ℂ := fun w =>
    ∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))
  have hft (v : F2) : ((rVal ψ u v : ℝ) : ℂ) = ∑ w : F2, g w * χ (dot v w) := by
    unfold rVal
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, mul_comm, star_sum, sum_mul]
    have h1 :
        (∑ x : F2, star (star (ψ (x + u)) * ω ^ (dot v x).val * ψ x) *
          ∑ y : F2, star (ψ (y + u)) * ω ^ (dot v y).val * ψ y) =
        ∑ x : F2, ∑ y : F2,
          (star (ψ (y + u)) * ψ y * (ψ (x + u) * star (ψ x))) * χ (dot v (y - x)) := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [star_mul, star_mul, star_star]
      change star (ψ x) * (star (χ (dot v x)) * ψ (x + u)) *
          (star (ψ (y + u)) * χ (dot v y) * ψ y) = _
      rw [star_chi, dot_sub_right, sub_eq_add_neg, chi_add]; ring
    rw [h1]
    have hreidx (x : F2) :
        (∑ y : F2, (star (ψ (y + u)) * ψ y * (ψ (x + u) * star (ψ x))) * χ (dot v (y - x))) =
        ∑ w : F2, (star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))) * χ (dot v w) :=
      (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun w => by
        simp only [Equiv.coe_addLeft, add_sub_cancel_left]).symm
    simp_rw [hreidx]
    rw [sum_comm]
    exact sum_congr rfl fun w _ => (sum_mul _ _ _).symm
  have hnorm (v : F2) : rVal ψ u v ^ 2 = ‖∑ w : F2, g w * χ (dot v w)‖ ^ 2 := by
    rw [← hft v, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm, parseval2D g]
  have hg0 : ‖g 0‖ ^ 2 = (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 := by
    have hin : g 0 = ((∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [g]
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [add_zero]
      have hsq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      calc
        star (ψ (x + u)) * ψ x * (ψ (x + u) * star (ψ x))
            = (star (ψ (x + u)) * ψ (x + u)) * (star (ψ x) * ψ x) := by ring
        _ = ((‖ψ (x + u)‖ ^ 2 : ℝ) : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, hsq]
        _ = ((‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hin, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← add_sum_erase _ _ (mem_univ (0 : F2)), hg0]
  ring

private lemma row_dev_eq (ψ : F2 → ℂ) (u : F2) :
    (∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2) =
      25 * ((∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) - 1 / 25) ^ 2 +
      25 * ∑ w ∈ (univ : Finset F2).erase 0,
        ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
  have hexp : (∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2) =
      (∑ v : F2, rVal ψ u v ^ 2) - (2 / 25 : ℝ) * (∑ v : F2, rVal ψ u v) +
        ∑ _v : F2, (1 / 625 : ℝ) := by
    have hpt (v : F2) : (rVal ψ u v - 1 / 25) ^ 2 =
        rVal ψ u v ^ 2 - (2 / 25 : ℝ) * rVal ψ u v + (1 / 625 : ℝ) := by ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hexp, row_sq ψ u, row_sum ψ u]
  simp only [sum_const, card_univ, show Fintype.card F2 = 25 by simp [F2, ZMod.card], nsmul_eq_mul]
  ring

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

theorem proof_H1 : OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H3_R1.H1 := by
  intro ψ hn hax C V_A E_A γ γ₃ hell
  let S : Finset F2 := (univ : Finset F2).erase 0
  let A : Finset F2 := S.filter fun u => u 0 = 0 ∨ u 1 = 0 ∨ u 0 = u 1
  -- Exact 3-direction Parseval conversion: ∑_{u ∈ A, v} (r - 1/25)^2 = 25 * (V_A + E_A)
  have hA_eq : (∑ u ∈ A, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2) = 25 * (V_A + E_A) := by
    have hpt (u : F2) : (∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2) =
        25 * (C u - 1 / 25) ^ 2 +
        25 * ∑ w ∈ S, ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 :=
      row_dev_eq ψ u
    simp_rw [hpt, sum_add_distrib, ← mul_sum]
    dsimp only [V_A, E_A]; ring
  let Z0 : Finset (ZMod 5) := (univ : Finset (ZMod 5)).erase 0
  let L1 : Finset F2 := Z0.image fun t => ![0, t]
  let L2 : Finset F2 := Z0.image fun t => ![t, 0]
  let L3 : Finset F2 := Z0.image fun t => ![t, t]
  have hinj1 : Function.Injective (fun t : ZMod 5 => (![0, t] : F2)) := fun _ _ h => congrFun h 1
  have hinj2 : Function.Injective (fun t : ZMod 5 => (![t, 0] : F2)) := fun _ _ h => congrFun h 0
  have hinj3 : Function.Injective (fun t : ZMod 5 => (![t, t] : F2)) := fun _ _ h => congrFun h 0
  have hL1_sub : L1 ⊆ A := by
    intro u hu
    simp only [L1, mem_image, Z0, mem_erase, mem_univ, and_true] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h0 => ht (by simpa using congrFun h0 1), mem_univ _⟩,
      Or.inl rfl⟩
  have hL2_sub : L2 ⊆ A := by
    intro u hu
    simp only [L2, mem_image, Z0, mem_erase, mem_univ, and_true] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h0 => ht (by simpa using congrFun h0 0), mem_univ _⟩,
      Or.inr (Or.inl rfl)⟩
  have hL3_sub : L3 ⊆ A := by
    intro u hu
    simp only [L3, mem_image, Z0, mem_erase, mem_univ, and_true] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h0 => ht (by simpa using congrFun h0 0), mem_univ _⟩,
      Or.inr (Or.inr rfl)⟩
  have hdisj12 : Disjoint L1 L2 := by
    rw [disjoint_left]
    intro u h1 h2
    simp only [L1, L2, mem_image, Z0, mem_erase, mem_univ, and_true] at h1 h2
    obtain ⟨t1, ht1, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
    exact ht1 (by simpa using (congrFun heq 1).symm)
  have hdisj13 : Disjoint L1 L3 := by
    rw [disjoint_left]
    intro u h1 h3
    simp only [L1, L3, mem_image, Z0, mem_erase, mem_univ, and_true] at h1 h3
    obtain ⟨t1, ht1, rfl⟩ := h1; obtain ⟨t3, ht3, heq⟩ := h3
    have h0 : (0 : ZMod 5) = t3 := by simpa using (congrFun heq 0).symm
    exact ht3 h0.symm
  have hdisj23 : Disjoint L2 L3 := by
    rw [disjoint_left]
    intro u h2 h3
    simp only [L2, L3, mem_image, Z0, mem_erase, mem_univ, and_true] at h2 h3
    obtain ⟨t2, ht2, rfl⟩ := h2; obtain ⟨t3, ht3, heq⟩ := h3
    have h1 : (0 : ZMod 5) = t3 := by simpa using (congrFun heq 1).symm
    exact ht3 h1.symm
  have hdisj12_3 : Disjoint (L1 ∪ L2) L3 := disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
  have hcardZ0 : Z0.card = 4 := by simp [Z0, ZMod.card]
  have hcardL1 : L1.card = 4 := by rw [card_image_of_injective _ hinj1, hcardZ0]
  have hcardL2 : L2.card = 4 := by rw [card_image_of_injective _ hinj2, hcardZ0]
  have hcardL3 : L3.card = 4 := by rw [card_image_of_injective _ hinj3, hcardZ0]
  let S12 : Finset F2 := L1 ∪ L2
  have hcardS12 : S12.card = 8 := by rw [card_union_of_disjoint hdisj12, hcardL1, hcardL2]
  have h123_subS : S12 ∪ L3 ⊆ S :=
    union_subset (union_subset (hL1_sub.trans (filter_subset _ _)) (hL2_sub.trans (filter_subset _ _)))
      (hL3_sub.trans (filter_subset _ _))
  -- Vertical axis sums on the three disjoint lines L1, L2, L3
  let M_row := ∑ a : ZMod 5, (∑ b : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2
  let M_col := ∑ b : ZMod 5, (∑ a : ZMod 5, ‖ψ ![a, b]‖ ^ 2) ^ 2
  let M_anti := ∑ s : ZMod 5, (∑ d : ZMod 5, ‖ψ ![s + d, s - d]‖ ^ 2) ^ 2
  have h00 : rVal ψ 0 0 = 1 := rVal_zero_zero ψ hn
  have hsum_L1_r0 : ∑ v ∈ L1, rVal ψ 0 v = 5 * M_col - 1 := by
    rw [sum_image fun _ _ _ _ h => hinj1 h, sum_erase_eq_sub (mem_univ (0 : ZMod 5)),
      show (![0, 0] : F2) = 0 by funext i; fin_cases i <;> rfl, h00, sum_r0_col]
  have hsum_L2_r0 : ∑ v ∈ L2, rVal ψ 0 v = 5 * M_row - 1 := by
    rw [sum_image fun _ _ _ _ h => hinj2 h, sum_erase_eq_sub (mem_univ (0 : ZMod 5)),
      show (![0, 0] : F2) = 0 by funext i; fin_cases i <;> rfl, h00, sum_r0_row]
  have hsum_L3_r0 : ∑ v ∈ L3, rVal ψ 0 v = 5 * M_anti - 1 := by
    rw [sum_image fun _ _ _ _ h => hinj3 h, sum_erase_eq_sub (mem_univ (0 : ZMod 5)),
      show (![0, 0] : F2) = 0 by funext i; fin_cases i <;> rfl, h00, sum_r0_antidiag]
  let a : ℝ := ∑ v ∈ S12, (rVal ψ 0 v - 1 / 26)
  let d3 : ℝ := ∑ v ∈ L3, (rVal ψ 0 v - 1 / 26)
  have ha_eq : a = 5 * M_row + 5 * M_col - 30 / 13 := by
    dsimp only [a, S12]
    rw [sum_sub_distrib, sum_union hdisj12, hsum_L1_r0, hsum_L2_r0, sum_const,
      card_union_of_disjoint hdisj12, hcardL1, hcardL2, nsmul_eq_mul]
    norm_num; ring
  have hd3_eq : d3 = 5 * M_anti - 15 / 13 := by
    dsimp only [d3]
    rw [sum_sub_distrib, hsum_L3_r0, sum_const, hcardL3, nsmul_eq_mul]
    norm_num; ring
  have hax_bound : a ^ 2 / 8 + d3 ^ 2 / 4 < 6 / 4225 := by
    have hcs12 := sq_sum_le_card_mul_sum_sq (s := S12) (f := fun v => rVal ψ 0 v - 1 / 26)
    have hcs3 := sq_sum_le_card_mul_sum_sq (s := L3) (f := fun v => rVal ψ 0 v - 1 / 26)
    rw [hcardS12] at hcs12; rw [hcardL3] at hcs3; push_cast at hcs12 hcs3
    have hsub : (∑ v ∈ S12, (rVal ψ 0 v - 1 / 26) ^ 2) + (∑ v ∈ L3, (rVal ψ 0 v - 1 / 26) ^ 2) ≤
        ∑ v ∈ S, (rVal ψ 0 v - 1 / 26) ^ 2 := by
      rw [← sum_union hdisj12_3]
      exact sum_le_sum_of_subset_of_nonneg h123_subS fun _ _ _ => sq_nonneg _
    have hax' : ∑ v ∈ S, (rVal ψ 0 v - 1 / 26) ^ 2 < 6 / 4225 := hax
    change a ^ 2 ≤ 8 * _ at hcs12
    change d3 ^ 2 ≤ 4 * _ at hcs3
    linarith
  -- Disjoint bipartition label blocks B1 (20), B2 (20), B3 (20) inside A × F2
  let V0 : Finset F2 := (univ : Finset (ZMod 5)).image fun t => ![0, t]
  let V1 : Finset F2 := (univ : Finset (ZMod 5)).image fun t => ![t, 0]
  let Vd : Finset F2 := (univ : Finset (ZMod 5)).image fun t => ![t, t]
  have hcardV0 : V0.card = 5 := by rw [card_image_of_injective _ hinj1, card_univ]; simp [ZMod.card]
  have hcardV1 : V1.card = 5 := by rw [card_image_of_injective _ hinj2, card_univ]; simp [ZMod.card]
  have hcardVd : Vd.card = 5 := by rw [card_image_of_injective _ hinj3, card_univ]; simp [ZMod.card]
  let B1 : Finset (F2 × F2) := L1 ×ˢ V0
  let B2 : Finset (F2 × F2) := L2 ×ˢ V1
  let B3 : Finset (F2 × F2) := L3 ×ˢ Vd
  have hdisjB12 : Disjoint B1 B2 := by
    rw [disjoint_left]
    intro p h1 h2
    simp only [B1, B2, mem_product] at h1 h2
    exact Finset.disjoint_left.mp hdisj12 h1.1 h2.1
  have hcardB1 : B1.card = 20 := by rw [card_product, hcardL1, hcardV0]
  have hcardB2 : B2.card = 20 := by rw [card_product, hcardL2, hcardV1]
  have hcardB12 : (B1 ∪ B2).card = 40 := by rw [card_union_of_disjoint hdisjB12, hcardB1, hcardB2]
  have hcardB3 : B3.card = 20 := by rw [card_product, hcardL3, hcardVd]
  have hsum_B1 : ∑ p ∈ B1, rVal ψ p.1 p.2 = 5 * (γ - M_col) := by
    dsimp only [B1, L1, V0, Z0]
    rw [sum_product, sum_image fun _ _ _ _ h => hinj1 h]
    simp_rw [sum_image fun _ _ _ _ h => hinj1 h]
    rw [sum_erase_eq_sub (mem_univ (0 : ZMod 5)),
      show (![0, 0] : F2) = 0 by funext i; fin_cases i <;> rfl, sum_r0_col, sum_sideB]
    ring
  have hsum_B2 : ∑ p ∈ B2, rVal ψ p.1 p.2 = 5 * (γ - M_row) := by
    dsimp only [B2, L2, V1, Z0]
    rw [sum_product, sum_image fun _ _ _ _ h => hinj2 h]
    simp_rw [sum_image fun _ _ _ _ h => hinj2 h]
    rw [sum_erase_eq_sub (mem_univ (0 : ZMod 5)),
      show (![0, 0] : F2) = 0 by funext i; fin_cases i <;> rfl, sum_r0_row, sum_sideA]
    ring
  have hsum_B3 : ∑ p ∈ B3, rVal ψ p.1 p.2 = 5 * (γ₃ - M_anti) := by
    dsimp only [B3, L3, Vd, Z0]
    rw [sum_product, sum_image fun _ _ _ _ h => hinj3 h]
    simp_rw [sum_image fun _ _ _ _ h => hinj3 h]
    rw [sum_erase_eq_sub (mem_univ (0 : ZMod 5)),
      show (![0, 0] : F2) = 0 by funext i; fin_cases i <;> rfl, sum_r0_antidiag, sum_V3]
    ring
  -- Lower bound 25 * (V_A + E_A) by the disjoint sums on B1 ∪ B2 (40) and B3 (20)
  have hsub1 : (∑ p ∈ B1, (rVal ψ p.1 p.2 - 1 / 25) ^ 2) ≤
      ∑ u ∈ L1, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2 := by
    rw [sum_product]
    exact sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg (subset_univ V0) fun _ _ _ => sq_nonneg _
  have hsub2 : (∑ p ∈ B2, (rVal ψ p.1 p.2 - 1 / 25) ^ 2) ≤
      ∑ u ∈ L2, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2 := by
    rw [sum_product]
    exact sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg (subset_univ V1) fun _ _ _ => sq_nonneg _
  have hsub3 : (∑ p ∈ B3, (rVal ψ p.1 p.2 - 1 / 25) ^ 2) ≤
      ∑ u ∈ L3, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2 := by
    rw [sum_product]
    exact sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg (subset_univ Vd) fun _ _ _ => sq_nonneg _
  have hA_ge : (∑ p ∈ B1 ∪ B2, (rVal ψ p.1 p.2 - 1 / 25) ^ 2) +
      (∑ p ∈ B3, (rVal ψ p.1 p.2 - 1 / 25) ^ 2) ≤
      ∑ u ∈ A, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2 := by
    rw [sum_union hdisjB12]
    have hL_ge : (∑ u ∈ L1, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2) +
        (∑ u ∈ L2, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2) +
        (∑ u ∈ L3, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2) ≤
        ∑ u ∈ A, ∑ v : F2, (rVal ψ u v - 1 / 25) ^ 2 := by
      rw [← sum_union hdisj12, ← sum_union hdisj12_3]
      exact sum_le_sum_of_subset_of_nonneg
        (union_subset (union_subset hL1_sub hL2_sub) hL3_sub) fun _ _ _ =>
        sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hcsB12 := sq_sum_le_card_mul_sum_sq (s := B1 ∪ B2) (f := fun p : F2 × F2 => rVal ψ p.1 p.2 - 1 / 25)
  have hcsB3 := sq_sum_le_card_mul_sum_sq (s := B3) (f := fun p : F2 × F2 => rVal ψ p.1 p.2 - 1 / 25)
  rw [hcardB12] at hcsB12; rw [hcardB3] at hcsB3; push_cast at hcsB12 hcsB3
  have hdB12 : ∑ p ∈ B1 ∪ B2, (rVal ψ p.1 p.2 - 1 / 25) = 10 * (γ - 127 / 325 - a / 10) := by
    rw [sum_sub_distrib, sum_union hdisjB12, hsum_B1, hsum_B2, sum_const, hcardB12, nsmul_eq_mul, ha_eq]
    ring
  have hdB3 : ∑ p ∈ B3, (rVal ψ p.1 p.2 - 1 / 25) = 5 * (γ₃ - 127 / 325 - d3 / 5) := by
    rw [sum_sub_distrib, hsum_B3, sum_const, hcardB3, nsmul_eq_mul, hd3_eq]
    ring
  rw [hdB12] at hcsB12; rw [hdB3] at hcsB3
  have hLB : (5 / 2 : ℝ) * (γ - 127 / 325 - a / 10) ^ 2 +
      (5 / 4 : ℝ) * (γ₃ - 127 / 325 - d3 / 5) ^ 2 ≤ 25 * (V_A + E_A) := by
    linarith
  -- Exact SOS identity closing the coupled ellipsoid cutoff!
  have hsos : (5 / 2 : ℝ) * (γ - 127 / 325 - a / 10) ^ 2 +
      (5 / 4 : ℝ) * (γ₃ - 127 / 325 - d3 / 5) ^ 2 + (8 / 5 : ℝ) * (a ^ 2 / 8 + d3 ^ 2 / 4) =
      (8 / 9 : ℝ) * ((5 / 2 : ℝ) * (γ - 127 / 325) ^ 2 + (5 / 4 : ℝ) * (γ₃ - 127 / 325) ^ 2) +
      (5 / 18 : ℝ) * (γ - 127 / 325 - 9 * a / 10) ^ 2 +
      (5 / 36 : ℝ) * (γ₃ - 127 / 325 - 9 * d3 / 5) ^ 2 := by ring
  have h25 : 12 / 625 ≤ 25 * (V_A + E_A) := by
    linarith only [hLB, hsos, hax_bound, hell,
      sq_nonneg (γ - 127 / 325 - 9 * a / 10),
      sq_nonneg (γ₃ - 127 / 325 - 9 * d3 / 5)]
  linarith

end OMA.P_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H3_R1.H1 :=
  OMA.P_two_ququint_maximal_stabilizer_entropy_R3_H2_R1_H3_R1_H1.proof_H1
