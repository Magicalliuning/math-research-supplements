import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1
import Mathlib


/-!
# Odd-dimensional double-copy parity and Wigner-negativity window on `(ℤ/5ℤ)²`
Liuning Peng (@Magicalliuning), with Antigravity.

For any normalized pure state `ψ : (ℤ/5ℤ)² → ℂ`, let `B(x, y) = ψ(x + y) ψ(x - y)` and
`K = Bᴴ B`. Decomposing `ψ = ψ₊ + ψ₋` into parity eigenstates (`s = ‖ψ₊‖²`, parity expectation
`⟨P⟩ = 2s - 1`) splits `B = B₊₊ + B₋₋ + Bₒ`, where `B₋₋` is skew-symmetric and preserves the
`13`-dimensional even subspace `H₊ = {v | v(-y) = v(y)}`. Because `13` is odd, the pullback
`B₋₋,13` on `H₊` is a `13 × 13` skew-symmetric complex matrix, so `det B₋₋,13 = 0`. A unit null
vector `u₀ ∈ H₊` of `B₋₋` satisfies `⟨u₀, K u₀⟩ ≤ 2s - s²`, and decomposing `K13` by the
orthogonal projections `P = u₀ u₀ᴴ` and `Q = I - P` (with `Tr Q = 12`) yields
`x² + (1 - x)² / 12 ≤ purity ψ` for `x = ⟨u₀, K13 u₀⟩ ∈ [0, 2s - s²]`.

Consequently:
1. Odd-parity states (`ψ(-x) = -ψ(x)`) satisfy `purity ψ ≥ 1/12`.
2. Any displaced parity expectation (discrete Wigner value) `wignerVal ψ r ≤ 1 - 2√(24/25)`
   (in particular `≤ -24/25`) forces `purity ψ ≥ 49/625`.
3. Every strict violation `purity ψ < 49/625` has all 625 Wigner values strictly above
   `1 - 2√(24/25) ≈ -0.95959`.
4. Achieving `wignerVal ψ r = -1` forces `purity ψ ≥ 1/12`.
-/

open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
open scoped Matrix
namespace OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1_H1
noncomputable section

private abbrev F4 := F2 × F2

private def weylPow (ψ : F2 → ℂ) (a : F4) : ℝ :=
  ‖∑ x : F2, star (ψ (x + a.1)) * ω ^ (dot a.2 x).val * ψ x‖ ^ 2

private lemma purity_eq_weylPow (ψ : F2 → ℂ) :
    25 * purity ψ = ∑ a : F4, weylPow ψ a ^ 2 := by
  rw [Fintype.sum_prod_type]
  unfold purity weylPow
  have h1 : ∑ u : F2, ∑ v : F2,
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2 =
      ∑ u : F2, ∑ v : F2, ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4 :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [← pow_mul]
  rw [h1]; ring

/-- Additive character `χ(a) = ω^{a.val}` on `ℤ/5ℤ`. -/
def χ (a : ZMod 5) : ℂ := ω ^ a.val

private lemma omega_pow_five : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma norm_omega : ‖ω‖ = 1 := by
  unfold ω
  rw [show (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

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
    rw [hsub, chi_add]
    ring
  have htot := congrArg Complex.re <| calc
    ((∑ v : ZMod 5, ‖∑ x : ZMod 5, f x * χ (v * x)‖ ^ 2 : ℝ) : ℂ)
        = ∑ v : ZMod 5, ∑ x : ZMod 5, ∑ y : ZMod 5, f x * star (f y) * χ (v * (x - y)) := by
          rw [Complex.ofReal_sum]
          exact sum_congr rfl fun v _ => hmul v
    _ = ∑ x : ZMod 5, ∑ y : ZMod 5, f x * star (f y) * (∑ v : ZMod 5, χ ((x - y) * v)) := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun v _ => by congr 1; congr 1; ring
    _ = ∑ x : ZMod 5, f x * star (f x) * 5 := by
          refine sum_congr rfl fun x _ => ?_
          simp_rw [sum_chi_zmod, sub_eq_zero]
          simp
    _ = ((5 * ∑ x : ZMod 5, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
          ring
  simpa only [Complex.ofReal_re] using htot

private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 :=
  { toFun := fun x => (x 0, x 1)
    invFun := fun p => ![p.1, p.2]
    left_inv := fun x => by funext i; fin_cases i <;> rfl
    right_inv := fun p => rfl }

private lemma f2_eta (x : F2) : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl

private lemma parseval2D (f : F2 → ℂ) :
    (∑ v : F2, ‖∑ x : F2, f x * χ (dot v x)‖ ^ 2) = 25 * ∑ x : F2, ‖f x‖ ^ 2 := by
  have hv (v : F2) : (∑ x : F2, f x * χ (dot v x)) =
      ∑ x0 : ZMod 5, (∑ x1 : ZMod 5, f ![x0, x1] * χ (v 1 * x1)) * χ (v 0 * x0) := by
    rw [Fintype.sum_equiv f2Equiv (fun x => f x * χ (dot v x))
      (fun p => f ![p.1, p.2] * χ (v 0 * p.1 + v 1 * p.2))
      fun x => by
        change f x * χ (dot v x) = f ![x 0, x 1] * χ (v 0 * x 0 + v 1 * x 1)
        rw [f2_eta x]; simp [dot, Fin.sum_univ_two]]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x0 _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun x1 _ => by rw [chi_add]; ring
  simp_rw [hv]
  rw [Fintype.sum_equiv f2Equiv
    (fun v => ‖∑ x0 : ZMod 5, (∑ x1 : ZMod 5, f ![x0, x1] * χ (v 1 * x1)) * χ (v 0 * x0)‖ ^ 2)
    (fun p => ‖∑ x0 : ZMod 5, (∑ x1 : ZMod 5, f ![x0, x1] * χ (p.2 * x1)) * χ (p.1 * x0)‖ ^ 2)
    fun _ => rfl, Fintype.sum_prod_type_right]
  simp_rw [parseval1D]
  rw [← mul_sum, sum_comm]
  simp_rw [parseval1D]
  rw [← mul_sum, ← mul_assoc]
  norm_num
  rw [← Fintype.sum_prod_type (fun p : ZMod 5 × ZMod 5 => ‖f ![p.1, p.2]‖ ^ 2)]
  exact (Fintype.sum_equiv f2Equiv (fun x => ‖f x‖ ^ 2) (fun p => ‖f ![p.1, p.2]‖ ^ 2)
    fun x => by change ‖f x‖ ^ 2 = ‖f ![x 0, x 1]‖ ^ 2; rw [f2_eta x]).symm

private lemma zmod5_three_mul_two : (3 : ZMod 5) * 2 = 1 := by decide

private lemma f2_three_two (x : F2) : (3 : ZMod 5) • ((2 : ZMod 5) • x) = x := by
  funext i
  change (3 : ZMod 5) * ((2 : ZMod 5) * x i) = x i
  rw [← mul_assoc, zmod5_three_mul_two, one_mul]

private lemma f2_two_smul (x : F2) : (2 : ZMod 5) • x = x + x := by
  funext i; change (2 : ZMod 5) * x i = x i + x i; ring

private lemma dot_add_left (u v x : F2) : dot (u + v) x = dot u x + dot v x := by
  simp [dot, Fin.sum_univ_two]; ring

private lemma dot_add_right (v x y : F2) : dot v (x + y) = dot v x + dot v y := by
  simp [dot, Fin.sum_univ_two]; ring

private lemma dot_neg_left (v x : F2) : dot (-v) x = -dot v x := by
  simp [dot, Fin.sum_univ_two]

private lemma dot_neg_right (v x : F2) : dot v (-x) = -dot v x := by
  simp [dot, Fin.sum_univ_two]

private lemma dot_sub_right (v x y : F2) : dot v (x - y) = dot v x - dot v y := by
  simp [dot, Fin.sum_univ_two]; ring

private lemma complex_norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  have h : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
  simpa only [Complex.ofReal_re] using congrArg Complex.re h

private lemma complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

/-- The bijection `(x, y) ↦ (x + y, x - y)` on `(ℤ/5ℤ)² × (ℤ/5ℤ)²`. -/
private def doubleEquiv : F2 × F2 ≃ F2 × F2 :=
  { toFun := fun p => (p.1 + p.2, p.1 - p.2)
    invFun := fun q => ((3 : ZMod 5) • (q.1 + q.2), (3 : ZMod 5) • (q.1 - q.2))
    left_inv := fun p => by
      apply Prod.ext
      · change (3 : ZMod 5) • ((p.1 + p.2) + (p.1 - p.2)) = p.1
        rw [show (p.1 + p.2) + (p.1 - p.2) = (2 : ZMod 5) • p.1 by rw [f2_two_smul]; abel,
          f2_three_two]
      · change (3 : ZMod 5) • ((p.1 + p.2) - (p.1 - p.2)) = p.2
        rw [show (p.1 + p.2) - (p.1 - p.2) = (2 : ZMod 5) • p.2 by rw [f2_two_smul]; abel,
          f2_three_two]
    right_inv := fun q => by
      apply Prod.ext
      · change (3 : ZMod 5) • (q.1 + q.2) + (3 : ZMod 5) • (q.1 - q.2) = q.1
        rw [← smul_add, show (q.1 + q.2) + (q.1 - q.2) = (2 : ZMod 5) • q.1 by
          rw [f2_two_smul]; abel, f2_three_two]
      · change (3 : ZMod 5) • (q.1 + q.2) - (3 : ZMod 5) • (q.1 - q.2) = q.2
        rw [← smul_sub, show (q.1 + q.2) - (q.1 - q.2) = (2 : ZMod 5) • q.2 by
          rw [f2_two_smul]; abel, f2_three_two] }

/-! ### 1. Displaced parity expectations (discrete Wigner values) -/

/-- Parity operator `(P ψ)(x) = ψ(-x)`. -/
def parityOp (ψ : F2 → ℂ) : F2 → ℂ := fun x => ψ (-x)

/-- Parity expectation `⟨ψ, P ψ⟩ = Re ∑ₓ ψ(x)* ψ(-x)`. -/
def parityExp (ψ : F2 → ℂ) : ℝ := (∑ x : F2, star (ψ x) * ψ (-x)).re

/-- Phase-space displacement `(D(u, v) ψ)(x) = χ(-v · x) ψ(x + u)` (matching `D(u,v)†` up to phase). -/
def displace (r : F4) (ψ : F2 → ℂ) : F2 → ℂ := fun x => χ (dot (-r.2) x) * ψ (x + r.1)

/-- Scaled discrete Gross Wigner value `25 W_ψ(r) = ⟨D(r) ψ, P D(r) ψ⟩`. -/
def wignerVal (ψ : F2 → ℂ) (r : F4) : ℝ := parityExp (displace r ψ)

lemma isNormalized_displace (r : F4) (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    IsNormalized (displace r ψ) := by
  unfold IsNormalized displace
  calc
    ∑ x : F2, ‖χ (dot (-r.2) x) * ψ (x + r.1)‖ ^ 2
        = ∑ x : F2, ‖ψ (x + r.1)‖ ^ 2 :=
          sum_congr rfl fun x _ => by rw [norm_mul, norm_chi, one_mul]
    _ = ∑ y : F2, ‖ψ y‖ ^ 2 :=
          Fintype.sum_equiv (Equiv.addRight r.1) _ _ fun _ => rfl
    _ = 1 := hn

lemma purity_displace (r : F4) (ψ : F2 → ℂ) : purity (displace r ψ) = purity ψ := by
  have hweyl (a : F4) : weylPow (displace r ψ) a = weylPow ψ a := by
    unfold weylPow displace
    change ‖∑ x : F2, star (χ (dot (-r.2) (x + a.1)) * ψ (x + a.1 + r.1)) *
        χ (dot a.2 x) * (χ (dot (-r.2) x) * ψ (x + r.1))‖ ^ 2 =
      ‖∑ y : F2, star (ψ (y + a.1)) * χ (dot a.2 y) * ψ y‖ ^ 2
    have hsum :
        (∑ x : F2, star (χ (dot (-r.2) (x + a.1)) * ψ (x + a.1 + r.1)) *
          χ (dot a.2 x) * (χ (dot (-r.2) x) * ψ (x + r.1))) =
        χ (dot r.2 a.1 - dot a.2 r.1) *
          ∑ y : F2, star (ψ (y + a.1)) * χ (dot a.2 y) * ψ y := by
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight r.1) _ _ fun x => ?_
      simp only [Equiv.coe_addRight, star_mul, star_chi]
      rw [show x + a.1 + r.1 = x + r.1 + a.1 by abel]
      have hphase : χ (-dot (-r.2) (x + a.1)) * χ (dot a.2 x) * χ (dot (-r.2) x) =
          χ (dot r.2 a.1 - dot a.2 r.1) * χ (dot a.2 (x + r.1)) := by
        rw [← chi_add, ← chi_add, ← chi_add]
        congr 1
        simp only [dot_neg_left, dot_add_right]
        ring
      calc
        star (ψ (x + r.1 + a.1)) * χ (-dot (-r.2) (x + a.1)) * χ (dot a.2 x) *
            (χ (dot (-r.2) x) * ψ (x + r.1))
            = (χ (-dot (-r.2) (x + a.1)) * χ (dot a.2 x) * χ (dot (-r.2) x)) *
                (star (ψ (x + r.1 + a.1)) * ψ (x + r.1)) := by ring
        _ = (χ (dot r.2 a.1 - dot a.2 r.1) * χ (dot a.2 (x + r.1))) *
                (star (ψ (x + r.1 + a.1)) * ψ (x + r.1)) := by rw [hphase]
        _ = χ (dot r.2 a.1 - dot a.2 r.1) *
                (star (ψ (x + r.1 + a.1)) * χ (dot a.2 (x + r.1)) * ψ (x + r.1)) := by ring
    rw [hsum, norm_mul, norm_chi, one_mul]
  have h1 := purity_eq_weylPow (displace r ψ)
  have h2 := purity_eq_weylPow ψ
  have heq : (∑ a : F4, weylPow (displace r ψ) a ^ 2) = ∑ a : F4, weylPow ψ a ^ 2 :=
    sum_congr rfl fun a _ => by rw [hweyl a]
  linarith

theorem wignerVal_eq_explicit (ψ : F2 → ℂ) (u v : F2) :
    wignerVal ψ (u, v) =
      (∑ x : F2, star (ψ x) * χ (dot (2 • v) (x - u)) * ψ (2 • u - x)).re := by
  unfold wignerVal parityExp displace
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun x => ?_
  simp only [Equiv.coe_addRight, star_mul, star_chi]
  have hphase : χ (-dot (-v) x) * χ (dot (-v) (-x)) = χ (dot (2 • v) ((x + u) - u)) := by
    rw [← chi_add]
    congr 1
    simp only [dot_neg_left, dot_neg_right, add_sub_cancel_right, two_nsmul, dot_add_left]
    ring
  have harg : -x + u = 2 • u - (x + u) := by rw [two_nsmul]; abel
  rw [harg]
  calc
    star (ψ (x + u)) * χ (-dot (-v) x) * (χ (dot (-v) (-x)) * ψ (2 • u - (x + u)))
        = star (ψ (x + u)) * (χ (-dot (-v) x) * χ (dot (-v) (-x))) * ψ (2 • u - (x + u)) := by ring
    _ = star (ψ (x + u)) * χ (dot (2 • v) ((x + u) - u)) * ψ (2 • u - (x + u)) := by rw [hphase]

/-- Even part `ψ₊(x) = (ψ(x) + ψ(-x)) / 2`. -/
def ψp (ψ : F2 → ℂ) : F2 → ℂ := fun x => (ψ x + ψ (-x)) / 2

/-- Odd part `ψ₋(x) = (ψ(x) - ψ(-x)) / 2`. -/
def ψm (ψ : F2 → ℂ) : F2 → ℂ := fun x => (ψ x - ψ (-x)) / 2

private lemma ψp_neg (ψ : F2 → ℂ) (x : F2) : ψp ψ (-x) = ψp ψ x := by
  unfold ψp; rw [neg_neg, add_comm]

private lemma ψm_neg (ψ : F2 → ℂ) (x : F2) : ψm ψ (-x) = -ψm ψ x := by
  unfold ψm; rw [neg_neg]; ring

private lemma ψ_eq_add (ψ : F2 → ℂ) (x : F2) : ψ x = ψp ψ x + ψm ψ x := by
  unfold ψp ψm; ring

private lemma ψ_neg_eq_sub (ψ : F2 → ℂ) (x : F2) : ψ (-x) = ψp ψ x - ψm ψ x := by
  unfold ψp ψm; ring

theorem parity_decomp (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    let s := ∑ x : F2, ‖ψp ψ x‖ ^ 2
    0 ≤ s ∧ s ≤ 1 ∧ (∑ x : F2, ‖ψm ψ x‖ ^ 2) = 1 - s ∧ parityExp ψ = 2 * s - 1 := by
  intro s
  have hnorm_add (a b : ℂ) : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    simp only [complex_norm_sq_eq_re_mul_star, star_add, star_sub]
    have h1 := congrArg Complex.re (show (a + b) * (star a + star b) + (a - b) * (star a - star b) =
        2 * (a * star a + b * star b) by ring)
    simpa [Complex.add_re, Complex.mul_re] using h1
  have hsum_pm : s + ∑ x : F2, ‖ψm ψ x‖ ^ 2 = 1 := by
    have h1 : ∑ x : F2, (‖ψ x‖ ^ 2 + ‖ψ (-x)‖ ^ 2) =
        2 * (s + ∑ x : F2, ‖ψm ψ x‖ ^ 2) := by
      rw [show 2 * (s + ∑ x : F2, ‖ψm ψ x‖ ^ 2) =
          ∑ x : F2, 2 * (‖ψp ψ x‖ ^ 2 + ‖ψm ψ x‖ ^ 2) by
        rw [← mul_sum, sum_add_distrib]]
      refine sum_congr rfl fun x _ => ?_
      rw [ψ_eq_add ψ x, ψ_neg_eq_sub ψ x]
      exact hnorm_add (ψp ψ x) (ψm ψ x)
    have h2 : ∑ x : F2, (‖ψ x‖ ^ 2 + ‖ψ (-x)‖ ^ 2) = 2 := by
      rw [sum_add_distrib,
        Fintype.sum_equiv (Equiv.neg F2) (fun x => ‖ψ (-x)‖ ^ 2) (fun x => ‖ψ x‖ ^ 2) fun _ => rfl,
        hn]
      norm_num
    linarith
  have hs0 : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have hm0 : 0 ≤ ∑ x : F2, ‖ψm ψ x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hs1 : s ≤ 1 := by linarith
  have hms : ∑ x : F2, ‖ψm ψ x‖ ^ 2 = 1 - s := by linarith
  have hexp : parityExp ψ = 2 * s - 1 := by
    unfold parityExp
    rw [Complex.re_sum]
    have hpt (x : F2) : (star (ψ x) * ψ (-x)).re = ‖ψp ψ x‖ ^ 2 - ‖ψm ψ x‖ ^ 2 := by
      rw [ψ_eq_add ψ x, ψ_neg_eq_sub ψ x]
      have hre : (star (ψp ψ x + ψm ψ x) * (ψp ψ x - ψm ψ x)).re =
          (star (ψp ψ x) * ψp ψ x).re - (star (ψm ψ x) * ψm ψ x).re +
          ((star (ψm ψ x) * ψp ψ x).re - (star (ψp ψ x) * ψm ψ x).re) := by
        rw [star_add]
        have := congrArg Complex.re (show (star (ψp ψ x) + star (ψm ψ x)) * (ψp ψ x - ψm ψ x) =
            star (ψp ψ x) * ψp ψ x - star (ψm ψ x) * ψm ψ x +
            (star (ψm ψ x) * ψp ψ x - star (ψp ψ x) * ψm ψ x) by ring)
        simpa only [Complex.add_re, Complex.sub_re] using this
      have hcancel : (star (ψp ψ x) * ψm ψ x).re = (star (ψm ψ x) * ψp ψ x).re := by
        have := Complex.conj_re (star (ψp ψ x) * ψm ψ x)
        rw [← Complex.star_def, star_mul, star_star] at this
        linarith
      rw [hre, hcancel, sub_self, add_zero, complex_star_mul_self, complex_star_mul_self,
        Complex.ofReal_re, Complex.ofReal_re]
    simp_rw [hpt, sum_sub_distrib]
    change s - ∑ x : F2, ‖ψm ψ x‖ ^ 2 = 2 * s - 1
    linarith
  exact ⟨hs0, hs1, hms, hexp⟩

/-! ### 2. Double-copy matrix `B(x, y) = ψ(x + y) ψ(x - y)` and `K = Bᴴ B` -/

/-- Double-copy matrix `B(x, y) = ψ(x + y) ψ(x - y)`. -/
def Bmat (ψ : F2 → ℂ) : Matrix F2 F2 ℂ := fun x y => ψ (x + y) * ψ (x - y)

/-- Gram matrix `K = Bᴴ B`. -/
def Kmat (ψ : F2 → ℂ) : Matrix F2 F2 ℂ := (Bmat ψ)ᴴ * Bmat ψ

/-- Even–even component `B₊₊(x, y) = ψ₊(x + y) ψ₊(x - y)`. -/
def Bpp (ψ : F2 → ℂ) : Matrix F2 F2 ℂ := fun x y => ψp ψ (x + y) * ψp ψ (x - y)

/-- Odd–odd component `B₋₋(x, y) = ψ₋(x + y) ψ₋(x - y)`. -/
def Bmm (ψ : F2 → ℂ) : Matrix F2 F2 ℂ := fun x y => ψm ψ (x + y) * ψm ψ (x - y)

/-- Mixed component `Bₒ(x, y) = ψ₊(x + y) ψ₋(x - y) + ψ₋(x + y) ψ₊(x - y)`. -/
def Bo (ψ : F2 → ℂ) : Matrix F2 F2 ℂ :=
  fun x y => ψp ψ (x + y) * ψm ψ (x - y) + ψm ψ (x + y) * ψp ψ (x - y)

lemma Bmat_decomp (ψ : F2 → ℂ) : Bmat ψ = Bpp ψ + Bmm ψ + Bo ψ := by
  ext x y
  simp only [Bmat, Bpp, Bmm, Bo, Matrix.add_apply]
  rw [ψ_eq_add ψ (x + y), ψ_eq_add ψ (x - y)]
  ring

lemma Bpp_even_y (ψ : F2 → ℂ) (x y : F2) : Bpp ψ x (-y) = Bpp ψ x y := by
  simp only [Bpp, ← sub_eq_add_neg, sub_neg_eq_add, mul_comm]

lemma Bmm_even_y (ψ : F2 → ℂ) (x y : F2) : Bmm ψ x (-y) = Bmm ψ x y := by
  simp only [Bmm, ← sub_eq_add_neg, sub_neg_eq_add, mul_comm]

lemma Bo_even_y (ψ : F2 → ℂ) (x y : F2) : Bo ψ x (-y) = Bo ψ x y := by
  simp only [Bo, ← sub_eq_add_neg, sub_neg_eq_add]; ring

lemma Bmat_even_y (ψ : F2 → ℂ) (x y : F2) : Bmat ψ x (-y) = Bmat ψ x y := by
  simp only [Bmat, ← sub_eq_add_neg, sub_neg_eq_add, mul_comm]

lemma Bpp_even_x (ψ : F2 → ℂ) (x y : F2) : Bpp ψ (-x) y = Bpp ψ x y := by
  unfold Bpp
  rw [show -x + y = -(x - y) by abel, show -x - y = -(x + y) by abel, ψp_neg, ψp_neg, mul_comm]

lemma Bmm_even_x (ψ : F2 → ℂ) (x y : F2) : Bmm ψ (-x) y = Bmm ψ x y := by
  unfold Bmm
  rw [show -x + y = -(x - y) by abel, show -x - y = -(x + y) by abel, ψm_neg, ψm_neg]
  ring

lemma Bo_odd_x (ψ : F2 → ℂ) (x y : F2) : Bo ψ (-x) y = -Bo ψ x y := by
  unfold Bo
  rw [show -x + y = -(x - y) by abel, show -x - y = -(x + y) by abel,
    ψp_neg, ψp_neg, ψm_neg, ψm_neg]
  ring

lemma Bmm_skew (ψ : F2 → ℂ) (x y : F2) : Bmm ψ y x = -Bmm ψ x y := by
  unfold Bmm
  rw [add_comm y x, show y - x = -(x - y) by abel, ψm_neg]
  ring

private lemma sum_prod_norm_sq (f g : F2 → ℂ) :
    (∑ x : F2, ∑ y : F2, ‖f (x + y) * g (x - y)‖ ^ 2) =
      (∑ a : F2, ‖f a‖ ^ 2) * (∑ b : F2, ‖g b‖ ^ 2) := by
  rw [← Fintype.sum_prod_type (fun p : F2 × F2 => ‖f (p.1 + p.2) * g (p.1 - p.2)‖ ^ 2)]
  rw [Fintype.sum_equiv doubleEquiv
    (fun p : F2 × F2 => ‖f (p.1 + p.2) * g (p.1 - p.2)‖ ^ 2)
    (fun q : F2 × F2 => ‖f q.1‖ ^ 2 * ‖g q.2‖ ^ 2)
    fun p => by simp only [doubleEquiv, Equiv.coe_fn_mk, norm_mul, mul_pow]]
  rw [Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun a _ => by dsimp only; rw [← mul_sum]

theorem Kmat_trace (ψ : F2 → ℂ) (hn : IsNormalized ψ) : ((Kmat ψ).trace).re = 1 := by
  have htr : ((Kmat ψ).trace).re = ∑ y : F2, ∑ x : F2, ‖Bmat ψ x y‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Kmat, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [complex_star_mul_self, Complex.ofReal_re]
  rw [htr, sum_comm]
  have h := sum_prod_norm_sq ψ ψ
  rw [hn, one_mul] at h
  exact h

theorem Bpp_norm_sq (ψ : F2 → ℂ) :
    (∑ x : F2, ∑ y : F2, ‖Bpp ψ x y‖ ^ 2) = (∑ x : F2, ‖ψp ψ x‖ ^ 2) ^ 2 := by
  rw [sq]; exact sum_prod_norm_sq (ψp ψ) (ψp ψ)

theorem Bmm_norm_sq (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ x : F2, ∑ y : F2, ‖Bmm ψ x y‖ ^ 2) = (1 - ∑ x : F2, ‖ψp ψ x‖ ^ 2) ^ 2 := by
  have hms := (parity_decomp ψ hn).2.2.1
  have h := sum_prod_norm_sq (ψm ψ) (ψm ψ)
  rw [hms, ← sq] at h
  exact h

theorem Bo_norm_sq (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ x : F2, ∑ y : F2, ‖Bo ψ x y‖ ^ 2) =
      2 * (∑ x : F2, ‖ψp ψ x‖ ^ 2) * (1 - ∑ x : F2, ‖ψp ψ x‖ ^ 2) := by
  set s := ∑ x : F2, ‖ψp ψ x‖ ^ 2
  have hms : ∑ x : F2, ‖ψm ψ x‖ ^ 2 = 1 - s := (parity_decomp ψ hn).2.2.1
  have horth : (∑ a : F2, ψp ψ a * star (ψm ψ a)) = 0 := by
    have hneg : (∑ a : F2, ψp ψ a * star (ψm ψ a)) = -(∑ a : F2, ψp ψ a * star (ψm ψ a)) := by
      rw [← sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.neg F2) _ _ fun a => ?_
      simp only [Equiv.neg_apply, ψp_neg, ψm_neg, star_neg, mul_neg, neg_neg]
    exact (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by linear_combination hneg)).resolve_left two_ne_zero
  rw [← Fintype.sum_prod_type (fun p : F2 × F2 => ‖Bo ψ p.1 p.2‖ ^ 2)]
  rw [Fintype.sum_equiv doubleEquiv
    (fun p : F2 × F2 => ‖Bo ψ p.1 p.2‖ ^ 2)
    (fun q : F2 × F2 => ‖ψp ψ q.1 * ψm ψ q.2 + ψm ψ q.1 * ψp ψ q.2‖ ^ 2)
    fun _ => rfl]
  rw [Fintype.sum_prod_type]
  have hpt (a b : F2) :
      ‖ψp ψ a * ψm ψ b + ψm ψ a * ψp ψ b‖ ^ 2 =
        ‖ψp ψ a * ψm ψ b‖ ^ 2 + ‖ψm ψ a * ψp ψ b‖ ^ 2 +
        2 * ((ψp ψ a * star (ψm ψ a)) * (ψm ψ b * star (ψp ψ b))).re := by
    rw [complex_norm_sq_eq_re_mul_star, complex_norm_sq_eq_re_mul_star,
      complex_norm_sq_eq_re_mul_star, star_add]
    have h1 := congrArg Complex.re (show
        (ψp ψ a * ψm ψ b + ψm ψ a * ψp ψ b) *
          (star (ψp ψ a * ψm ψ b) + star (ψm ψ a * ψp ψ b)) =
        (ψp ψ a * ψm ψ b) * star (ψp ψ a * ψm ψ b) +
        (ψm ψ a * ψp ψ b) * star (ψm ψ a * ψp ψ b) +
        ((ψp ψ a * star (ψm ψ a)) * (ψm ψ b * star (ψp ψ b)) +
         star ((ψp ψ a * star (ψm ψ a)) * (ψm ψ b * star (ψp ψ b)))) by
      simp only [star_mul, star_star]; ring)
    have hconj : (star ((ψp ψ a * star (ψm ψ a)) * (ψm ψ b * star (ψp ψ b)))).re =
        ((ψp ψ a * star (ψm ψ a)) * (ψm ψ b * star (ψp ψ b))).re := by
      rw [Complex.star_def, Complex.conj_re]
    simp only [Complex.add_re] at h1
    linarith
  have hcross : (∑ a : F2, ∑ b : F2,
      ((ψp ψ a * star (ψm ψ a)) * (ψm ψ b * star (ψp ψ b))).re) = 0 := by
    simp_rw [← Complex.re_sum, ← mul_sum, ← sum_mul, horth, zero_mul, Complex.zero_re]
  simp_rw [hpt, sum_add_distrib, ← mul_sum, hcross, mul_zero, add_zero]
  have ht1 : (∑ a : F2, ∑ b : F2, ‖ψp ψ a * ψm ψ b‖ ^ 2) = s * (1 - s) := by
    simp_rw [norm_mul, mul_pow, ← mul_sum, ← sum_mul, hms]; rfl
  have ht2 : (∑ a : F2, ∑ b : F2, ‖ψm ψ a * ψp ψ b‖ ^ 2) = (1 - s) * s := by
    simp_rw [norm_mul, mul_pow, ← mul_sum, ← sum_mul, hms]; rfl
  linarith

private lemma Kmat_hermitian (ψ : F2 → ℂ) : (Kmat ψ)ᴴ = Kmat ψ := by
  simp [Kmat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private def kmEquiv : F2 × F2 ≃ F2 × F2 :=
  { toFun := fun p => ((3 : ZMod 5) • (p.2 + p.1), (3 : ZMod 5) • (p.2 - p.1))
    invFun := fun q => (q.1 - q.2, q.1 + q.2)
    left_inv := fun p => by
      apply Prod.ext
      · change (3 : ZMod 5) • (p.2 + p.1) - (3 : ZMod 5) • (p.2 - p.1) = p.1
        rw [← smul_sub, show (p.2 + p.1) - (p.2 - p.1) = (2 : ZMod 5) • p.1 by
          rw [f2_two_smul]; abel, f2_three_two]
      · change (3 : ZMod 5) • (p.2 + p.1) + (3 : ZMod 5) • (p.2 - p.1) = p.2
        rw [← smul_add, show (p.2 + p.1) + (p.2 - p.1) = (2 : ZMod 5) • p.2 by
          rw [f2_two_smul]; abel, f2_three_two]
    right_inv := fun q => by
      apply Prod.ext
      · change (3 : ZMod 5) • ((q.1 + q.2) + (q.1 - q.2)) = q.1
        rw [show (q.1 + q.2) + (q.1 - q.2) = (2 : ZMod 5) • q.1 by
          rw [f2_two_smul]; abel, f2_three_two]
      · change (3 : ZMod 5) • ((q.1 + q.2) - (q.1 - q.2)) = q.2
        rw [show (q.1 + q.2) - (q.1 - q.2) = (2 : ZMod 5) • q.2 by
          rw [f2_two_smul]; abel, f2_three_two] }

theorem Kmat_trace_sq (ψ : F2 → ℂ) : (((Kmat ψ) ^ 2).trace).re = purity ψ := by
  have htr : (((Kmat ψ) ^ 2).trace).re = ∑ y : F2, ∑ z : F2, ‖Kmat ψ y z‖ ^ 2 := by
    rw [sq]
    have h1 : (Kmat ψ * Kmat ψ).trace = ∑ y : F2, ∑ z : F2, Kmat ψ y z * star (Kmat ψ y z) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      have hh : Kmat ψ z y = star (Kmat ψ y z) := by
        have := congrFun (congrFun (Kmat_hermitian ψ) z) y
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hh]
    rw [h1, Complex.re_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [Complex.re_sum]
    exact sum_congr rfl fun z _ => (complex_norm_sq_eq_re_mul_star _).symm
  rw [htr]
  have hp := purity_eq_weylPow ψ
  suffices h25 : (∑ a : F4, weylPow ψ a ^ 2) = 25 * ∑ y : F2, ∑ z : F2, ‖Kmat ψ y z‖ ^ 2 by
    linarith
  have hF (u v : F2) :
      ((weylPow ψ (u, v) : ℝ) : ℂ) =
        ∑ c : F2, Kmat ψ ((3 : ZMod 5) • (c + u)) ((3 : ZMod 5) • (c - u)) * χ (dot v c) := by
    let g : F2 → ℂ := fun a => star (ψ (a + u)) * ψ a
    have hw : ((weylPow ψ (u, v) : ℝ) : ℂ) =
        (∑ a : F2, g a * χ (dot v a)) * star (∑ b : F2, g b * χ (dot v b)) := by
      unfold weylPow
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
      refine congrArg₂ (· * ·)
        (sum_congr rfl fun a _ => by dsimp only [g, χ]; ring)
        (congrArg star (sum_congr rfl fun b _ => by dsimp only [g, χ]; ring))
    rw [hw, star_sum, sum_mul]
    calc
      ∑ a : F2, g a * χ (dot v a) * ∑ b : F2, star (g b * χ (dot v b))
          = ∑ a : F2, ∑ b : F2, g a * star (g b) * χ (dot v (a - b)) := by
            refine sum_congr rfl fun a _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun b _ => ?_
            rw [star_mul, star_chi, dot_sub_right, sub_eq_add_neg, chi_add]
            ring
      _ = ∑ a : F2, ∑ c : F2, g a * star (g (a - c)) * χ (dot v c) := by
            refine sum_congr rfl fun a _ => ?_
            exact Fintype.sum_equiv (Equiv.subLeft a) _ _ fun b => by
              simp only [Equiv.subLeft_apply, sub_sub_cancel]
      _ = ∑ c : F2, (∑ a : F2, g a * star (g (a - c))) * χ (dot v c) := by
            rw [sum_comm]
            exact sum_congr rfl fun c _ => (sum_mul _ _ _).symm
      _ = ∑ c : F2, Kmat ψ ((3 : ZMod 5) • (c + u)) ((3 : ZMod 5) • (c - u)) * χ (dot v c) := by
            refine sum_congr rfl fun c _ => ?_
            congr 1
            let y := (3 : ZMod 5) • (c + u)
            let z := (3 : ZMod 5) • (c - u)
            have hyz_sub : y - z = u := by
              change (3 : ZMod 5) • (c + u) - (3 : ZMod 5) • (c - u) = u
              rw [← smul_sub, show (c + u) - (c - u) = (2 : ZMod 5) • u by
                rw [f2_two_smul]; abel, f2_three_two]
            have hyz_add : y + z = c := by
              change (3 : ZMod 5) • (c + u) + (3 : ZMod 5) • (c - u) = c
              rw [← smul_add, show (c + u) + (c - u) = (2 : ZMod 5) • c by
                rw [f2_two_smul]; abel, f2_three_two]
            show (∑ a : F2, g a * star (g (a - c))) =
              ∑ x : F2, star (Bmat ψ x y) * Bmat ψ x z
            refine Fintype.sum_equiv (Equiv.addRight (-z)) _ _ fun a => ?_
            simp only [Equiv.coe_addRight, Bmat, g, star_mul, star_star]
            have h1 : a + -z + y = a + u := by rw [← hyz_sub]; abel
            have h2 : a + -z - y = a - c := by rw [← hyz_add]; abel
            have h3 : a + -z + z = a := by abel
            have h4 : a + -z - z = a - c + u := by
              rw [← hyz_add, ← hyz_sub]; abel
            rw [h1, h2, h3, h4]
            ring
  have hrow (u : F2) :
      (∑ v : F2, weylPow ψ (u, v) ^ 2) =
        25 * ∑ c : F2, ‖Kmat ψ ((3 : ZMod 5) • (c + u)) ((3 : ZMod 5) • (c - u))‖ ^ 2 := by
    have hm (v : F2) : weylPow ψ (u, v) ^ 2 =
        ‖∑ c : F2, Kmat ψ ((3 : ZMod 5) • (c + u)) ((3 : ZMod 5) • (c - u)) * χ (dot v c)‖ ^ 2 := by
      rw [← hF u v, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hm]
    exact parseval2D _
  rw [Fintype.sum_prod_type]
  simp_rw [hrow, ← mul_sum]
  congr 1
  rw [← Fintype.sum_prod_type (fun p : F2 × F2 =>
      ‖Kmat ψ ((3 : ZMod 5) • (p.2 + p.1)) ((3 : ZMod 5) • (p.2 - p.1))‖ ^ 2),
    ← Fintype.sum_prod_type (fun q : F2 × F2 => ‖Kmat ψ q.1 q.2‖ ^ 2)]
  exact Fintype.sum_equiv kmEquiv _ _ fun _ => rfl

/-! ### 3. Explicit 13-dimensional isometric embedding onto `H₊ = {v | v(-y) = v(y)}` -/

/-- Representatives of `0` and the 12 opposite pairs `{y, -y}` in `(ℤ/5ℤ)²`. -/
def reps : Fin 13 → F2 :=
  ![ ![0, 0],
     ![0, 1], ![0, 2],
     ![1, 0], ![1, 1], ![1, 2], ![1, 3], ![1, 4],
     ![2, 0], ![2, 1], ![2, 2], ![2, 3], ![2, 4] ]

/-- Map each `y ∈ (ℤ/5ℤ)²` to the index of its `{y, -y}` representative. -/
def repIdx (y : F2) : Fin 13 :=
  match (y 0).val, (y 1).val with
  | 0, 0 => 0
  | 0, 1 => 1 | 0, 4 => 1
  | 0, 2 => 2 | 0, 3 => 2
  | 1, 0 => 3 | 4, 0 => 3
  | 1, 1 => 4 | 4, 4 => 4
  | 1, 2 => 5 | 4, 3 => 5
  | 1, 3 => 6 | 4, 2 => 6
  | 1, 4 => 7 | 4, 1 => 7
  | 2, 0 => 8 | 3, 0 => 8
  | 2, 1 => 9 | 3, 4 => 9
  | 2, 2 => 10 | 3, 3 => 10
  | 2, 3 => 11 | 3, 2 => 11
  | 2, 4 => 12 | 3, 1 => 12
  | _, _ => 0

private lemma repIdx_neg_aux : ∀ a b : ZMod 5, repIdx ![-a, -b] = repIdx ![a, b] := by decide

private lemma repIdx_neg (y : F2) : repIdx (-y) = repIdx y := by
  have hy := f2_eta y
  rw [← hy]
  simpa only [show -![y 0, y 1] = ![-y 0, -y 1] by funext i; fin_cases i <;> rfl] using
    repIdx_neg_aux (y 0) (y 1)

private lemma repIdx_reps : ∀ i : Fin 13, repIdx (reps i) = i := by decide

private lemma repIdx_cases_aux :
    ∀ a b : ZMod 5, ![a, b] = reps (repIdx ![a, b]) ∨ ![a, b] = -reps (repIdx ![a, b]) := by
  decide

private lemma repIdx_cases (y : F2) : y = reps (repIdx y) ∨ y = -reps (repIdx y) := by
  rw [← f2_eta y]
  exact repIdx_cases_aux (y 0) (y 1)

/-- Isometry weights `1` at `0` and `1/√2` on the 12 opposite pairs. -/
def wt (i : Fin 13) : ℝ := if i = 0 then 1 else 1 / Real.sqrt 2

/-- Inverse weights `1` at `0` and `√2` on the 12 opposite pairs. -/
def cw (i : Fin 13) : ℝ := if i = 0 then 1 else Real.sqrt 2

private lemma cw_mul_wt (i : Fin 13) : cw i * wt i = 1 := by
  unfold cw wt
  split_ifs
  · norm_num
  · have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]

private lemma cw_sq (i : Fin 13) : cw i ^ 2 = if i = 0 then 1 else 2 := by
  unfold cw
  split_ifs
  · norm_num
  · exact Real.sq_sqrt (by norm_num)

private lemma cw_ne_zero (i : Fin 13) : cw i ≠ 0 := by
  unfold cw
  split_ifs
  · norm_num
  · positivity

private lemma sum_even_eq_13_real (f : F2 → ℝ) (heven : ∀ y : F2, f (-y) = f y) :
    (∑ y : F2, f y) = ∑ i : Fin 13, cw i ^ 2 * f (reps i) := by
  have hL : (∑ y : F2, f y) = ∑ a : ZMod 5, ∑ b : ZMod 5, f ![a, b] := by
    rw [Fintype.sum_equiv f2Equiv f (fun p => f ![p.1, p.2]) fun x => by
      change f x = f ![x 0, x 1]; rw [f2_eta x]]
    exact Fintype.sum_prod_type _
  have hpair (a b : ZMod 5) : f ![-a, -b] = f ![a, b] := by
    simpa only [show -![a, b] = ![-a, -b] by funext i; fin_cases i <;> rfl] using heven ![a, b]
  have hn1 : -(1 : ZMod 5) = 4 := by decide
  have hn2 : -(2 : ZMod 5) = 3 := by decide
  have hn3 : -(3 : ZMod 5) = 2 := by decide
  have hn4 : -(4 : ZMod 5) = 1 := by decide
  have hsum5 (g : ZMod 5 → ℝ) : (∑ a : ZMod 5, g a) = g 0 + g 1 + g 2 + g 3 + g 4 := by
    have hu : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hL, hsum5]
  simp_rw [hsum5]
  simp only [cw_sq, Fin.sum_univ_succ, Fin.sum_univ_zero, reps,
    Matrix.cons_val_zero, Matrix.cons_val_succ, ↓reduceIte, Fin.isValue, Fin.succ_ne_zero,
    one_mul, add_zero]
  have e04 : f ![0, 4] = f ![0, 1] := by simpa [hn1] using hpair 0 1
  have e03 : f ![0, 3] = f ![0, 2] := by simpa [hn2] using hpair 0 2
  have e40 : f ![4, 0] = f ![1, 0] := by simpa [hn1] using hpair 1 0
  have e44 : f ![4, 4] = f ![1, 1] := by simpa [hn1] using hpair 1 1
  have e43 : f ![4, 3] = f ![1, 2] := by simpa [hn1, hn2] using hpair 1 2
  have e42 : f ![4, 2] = f ![1, 3] := by simpa [hn1, hn3] using hpair 1 3
  have e41 : f ![4, 1] = f ![1, 4] := by simpa [hn1, hn4] using hpair 1 4
  have e30 : f ![3, 0] = f ![2, 0] := by simpa [hn2] using hpair 2 0
  have e34 : f ![3, 4] = f ![2, 1] := by simpa [hn2, hn1] using hpair 2 1
  have e33 : f ![3, 3] = f ![2, 2] := by simpa [hn2] using hpair 2 2
  have e32 : f ![3, 2] = f ![2, 3] := by simpa [hn2, hn3] using hpair 2 3
  have e31 : f ![3, 1] = f ![2, 4] := by simpa [hn2, hn4] using hpair 2 4
  rw [e04, e03, e40, e44, e43, e42, e41, e30, e34, e33, e32, e31]
  ring

private lemma sum_even_eq_13_complex (f : F2 → ℂ) (heven : ∀ y : F2, f (-y) = f y) :
    (∑ y : F2, f y) = ∑ i : Fin 13, ((cw i ^ 2 : ℝ) : ℂ) * f (reps i) := by
  have hre := sum_even_eq_13_real (fun y => (f y).re) fun y => by rw [heven]
  have him := sum_even_eq_13_real (fun y => (f y).im) fun y => by rw [heven]
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact hre
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact him

/-- Isometric linear embedding `ι : (Fin 13 → ℂ) →ₗ[ℂ] (F2 → ℂ)` onto the even subspace `H₊`. -/
def ι : (Fin 13 → ℂ) →ₗ[ℂ] (F2 → ℂ) where
  toFun v y := ((wt (repIdx y) : ℝ) : ℂ) * v (repIdx y)
  map_add' u v := by funext y; simp [mul_add]
  map_smul' c v := by funext y; simp [mul_left_comm]

lemma ι_even (v : Fin 13 → ℂ) (y : F2) : ι v (-y) = ι v y := by
  change ((wt (repIdx (-y)) : ℝ) : ℂ) * v (repIdx (-y)) =
    ((wt (repIdx y) : ℝ) : ℂ) * v (repIdx y)
  rw [repIdx_neg]

lemma ι_reps (v : Fin 13 → ℂ) (i : Fin 13) : ι v (reps i) = ((wt i : ℝ) : ℂ) * v i := by
  change ((wt (repIdx (reps i)) : ℝ) : ℂ) * v (repIdx (reps i)) = ((wt i : ℝ) : ℂ) * v i
  rw [repIdx_reps]

lemma ι_norm_sq (v : Fin 13 → ℂ) : (∑ y : F2, ‖ι v y‖ ^ 2) = ∑ i : Fin 13, ‖v i‖ ^ 2 := by
  rw [sum_even_eq_13_real (fun y => ‖ι v y‖ ^ 2) fun y => by rw [ι_even]]
  refine sum_congr rfl fun i _ => ?_
  rw [ι_reps, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 : cw i ^ 2 * wt i ^ 2 = 1 := by
    rw [← mul_pow, cw_mul_wt, one_pow]
  rw [← mul_assoc, h1, one_mul]

/-- Pullback of `Bmat ψ` along `ι`. -/
def B13 (ψ : F2 → ℂ) : Matrix F2 (Fin 13) ℂ :=
  fun x j => ((cw j : ℝ) : ℂ) * Bmat ψ x (reps j)

/-- `13 × 13` pullback of `Bmm ψ` on `H₊`. -/
def Bmm13 (ψ : F2 → ℂ) : Matrix (Fin 13) (Fin 13) ℂ :=
  fun i j => ((cw i * cw j : ℝ) : ℂ) * Bmm ψ (reps i) (reps j)

/-- `13 × 13` pullback `K13 = B13ᴴ * B13` of `Kmat ψ` on `H₊`. -/
def K13 (ψ : F2 → ℂ) : Matrix (Fin 13) (Fin 13) ℂ := (B13 ψ)ᴴ * B13 ψ

lemma Bmm13_transpose (ψ : F2 → ℂ) : (Bmm13 ψ)ᵀ = -Bmm13 ψ := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Bmm13, Bmm_skew ψ (reps j) (reps i)]
  push_cast; ring

lemma Bmm13_det_zero (ψ : F2 → ℂ) : (Bmm13 ψ).det = 0 := by
  have h := Matrix.det_transpose (Bmm13 ψ)
  rw [Bmm13_transpose, Matrix.det_neg, Fintype.card_fin] at h
  have hneg : ((-1 : ℂ) ^ 13) = -1 := by norm_num
  rw [hneg, neg_one_mul] at h
  exact (mul_eq_zero.mp (show (2 : ℂ) * (Bmm13 ψ).det = 0 by linear_combination -h)).resolve_left
    two_ne_zero

lemma exists_unit_ker_Bmm13 (ψ : F2 → ℂ) :
    ∃ v : Fin 13 → ℂ, (∑ i : Fin 13, ‖v i‖ ^ 2 = 1) ∧ (Bmm13 ψ).mulVec v = 0 := by
  obtain ⟨w, hw0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (Bmm13_det_zero ψ)
  have hpos : 0 < ∑ i : Fin 13, ‖w i‖ ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := Function.ne_iff.mp hw0
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ j, by positivity⟩
  let r : ℝ := 1 / Real.sqrt (∑ i : Fin 13, ‖w i‖ ^ 2)
  refine ⟨fun i => (r : ℂ) * w i, ?_, ?_⟩
  · have hr2 : r ^ 2 * (∑ i : Fin 13, ‖w i‖ ^ 2) = 1 := by
      simp only [r, div_pow, one_pow, Real.sq_sqrt hpos.le]
      field_simp [hpos.ne']
    calc
      ∑ i : Fin 13, ‖(r : ℂ) * w i‖ ^ 2
          = r ^ 2 * ∑ i : Fin 13, ‖w i‖ ^ 2 := by
            rw [mul_sum]
            exact sum_congr rfl fun i _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      _ = 1 := hr2
  · have hsmul : (fun i => (r : ℂ) * w i) = (r : ℂ) • w := rfl
    rw [hsmul, Matrix.mulVec_smul, hker, smul_zero]

private lemma mulVec_even_eq_13 (M : Matrix F2 F2 ℂ) (heven : ∀ x y, M x (-y) = M x y)
    (v : Fin 13 → ℂ) (x : F2) :
    M.mulVec (ι v) x = ∑ j : Fin 13, ((cw j : ℝ) : ℂ) * M x (reps j) * v j := by
  change (∑ y : F2, M x y * ι v y) = _
  rw [sum_even_eq_13_complex (fun y => M x y * ι v y) fun y => by rw [heven, ι_even]]
  refine sum_congr rfl fun j _ => ?_
  rw [ι_reps]
  have hcw : cw j ^ 2 * wt j = cw j := by
    calc cw j ^ 2 * wt j = cw j * (cw j * wt j) := by ring
      _ = cw j * 1 := by rw [cw_mul_wt]
      _ = cw j := mul_one _
  calc
    ((cw j ^ 2 : ℝ) : ℂ) * (M x (reps j) * (((wt j : ℝ) : ℂ) * v j))
        = ((cw j ^ 2 * wt j : ℝ) : ℂ) * M x (reps j) * v j := by push_cast; ring
    _ = ((cw j : ℝ) : ℂ) * M x (reps j) * v j := by rw [hcw]

lemma B13_mulVec_eq (ψ : F2 → ℂ) (v : Fin 13 → ℂ) :
    (B13 ψ).mulVec v = (Bmat ψ).mulVec (ι v) := by
  funext x
  exact (mulVec_even_eq_13 (Bmat ψ) (Bmat_even_y ψ) v x).symm

lemma Bmm_mulVec_eq_zero_of_Bmm13 (ψ : F2 → ℂ) (v : Fin 13 → ℂ)
    (h : (Bmm13 ψ).mulVec v = 0) : (Bmm ψ).mulVec (ι v) = 0 := by
  have hev (x : F2) : (Bmm ψ).mulVec (ι v) (-x) = (Bmm ψ).mulVec (ι v) x := by
    change (∑ y : F2, Bmm ψ (-x) y * ι v y) = ∑ y : F2, Bmm ψ x y * ι v y
    exact sum_congr rfl fun y _ => by rw [Bmm_even_x]
  have hrep (i : Fin 13) : (Bmm ψ).mulVec (ι v) (reps i) = 0 := by
    have hi := congrFun h i
    simp only [Pi.zero_apply] at hi
    have hmul : ((cw i : ℝ) : ℂ) * (Bmm ψ).mulVec (ι v) (reps i) = (Bmm13 ψ).mulVec v i := by
      rw [mulVec_even_eq_13 (Bmm ψ) (Bmm_even_y ψ) v (reps i), mul_sum]
      simp only [Matrix.mulVec, dotProduct, Bmm13]
      refine sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [← hmul] at hi
    have hne : ((cw i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cw_ne_zero i)
    exact (mul_eq_zero.mp hi).resolve_left hne
  funext x
  rcases repIdx_cases x with hx | hx
  · rw [hx]; exact hrep _
  · rw [hx, hev]; exact hrep _

private lemma K13_entry (ψ : F2 → ℂ) (i j : Fin 13) :
    K13 ψ i j = ((cw i * cw j : ℝ) : ℂ) * Kmat ψ (reps i) (reps j) := by
  simp only [K13, Kmat, Matrix.mul_apply, Matrix.conjTranspose_apply, B13, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

private lemma Kmat_even_left (ψ : F2 → ℂ) (y z : F2) : Kmat ψ (-y) z = Kmat ψ y z := by
  simp only [Kmat, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact sum_congr rfl fun x _ => by rw [Bmat_even_y]

private lemma Kmat_even_right (ψ : F2 → ℂ) (y z : F2) : Kmat ψ y (-z) = Kmat ψ y z := by
  simp only [Kmat, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact sum_congr rfl fun x _ => by rw [Bmat_even_y]

lemma K13_trace (ψ : F2 → ℂ) (hn : IsNormalized ψ) : ((K13 ψ).trace).re = 1 := by
  have htr : (K13 ψ).trace = (Kmat ψ).trace := by
    simp only [Matrix.trace, Matrix.diag, K13_entry]
    rw [sum_even_eq_13_complex (fun y => Kmat ψ y y) fun y => by
      rw [Kmat_even_left, Kmat_even_right]]
    exact sum_congr rfl fun i _ => by push_cast; ring
  rw [htr]
  exact Kmat_trace ψ hn

lemma K13_trace_sq (ψ : F2 → ℂ) : (((K13 ψ) ^ 2).trace).re = purity ψ := by
  have htr : ((K13 ψ) ^ 2).trace = ((Kmat ψ) ^ 2).trace := by
    simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, K13_entry]
    have hL : (∑ y : F2, ∑ z : F2, Kmat ψ y z * Kmat ψ z y) =
        ∑ i : Fin 13, ((cw i ^ 2 : ℝ) : ℂ) *
          ∑ j : Fin 13, ((cw j ^ 2 : ℝ) : ℂ) *
            (Kmat ψ (reps i) (reps j) * Kmat ψ (reps j) (reps i)) := by
      rw [sum_even_eq_13_complex (fun y => ∑ z : F2, Kmat ψ y z * Kmat ψ z y) fun y =>
        sum_congr rfl fun z _ => by rw [Kmat_even_left, Kmat_even_right]]
      refine sum_congr rfl fun i _ => ?_
      congr 1
      exact sum_even_eq_13_complex (fun z => Kmat ψ (reps i) z * Kmat ψ z (reps i)) fun z => by
        rw [Kmat_even_left, Kmat_even_right]
    rw [hL]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by push_cast; ring
  rw [htr]
  exact Kmat_trace_sq ψ

private lemma K13_hermitian (ψ : F2 → ℂ) : (K13 ψ)ᴴ = K13 ψ := by
  simp [K13, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma K13_quad_nonneg (ψ : F2 → ℂ) (v : Fin 13 → ℂ) :
    (star v ⬝ᵥ (K13 ψ).mulVec v).re = ∑ y : F2, ‖(Bmat ψ).mulVec (ι v) y‖ ^ 2 := by
  have hq : star v ⬝ᵥ (K13 ψ).mulVec v =
      ∑ y : F2, star ((B13 ψ).mulVec v y) * (B13 ψ).mulVec v y := by
    calc
      star v ⬝ᵥ (K13 ψ).mulVec v
          = ∑ i : Fin 13, ∑ j : Fin 13, ∑ y : F2,
              star (B13 ψ y i * v i) * (B13 ψ y j * v j) := by
            simp only [K13, dotProduct, Matrix.mulVec, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Pi.star_apply, sum_mul, mul_sum, star_mul]
            exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
              sum_congr rfl fun y _ => by ring
      _ = ∑ i : Fin 13, ∑ y : F2, ∑ j : Fin 13,
              star (B13 ψ y i * v i) * (B13 ψ y j * v j) :=
            sum_congr rfl fun _ _ => sum_comm
      _ = ∑ y : F2, ∑ i : Fin 13, ∑ j : Fin 13,
              star (B13 ψ y i * v i) * (B13 ψ y j * v j) := sum_comm
      _ = ∑ y : F2, star ((B13 ψ).mulVec v y) * (B13 ψ).mulVec v y := by
            refine sum_congr rfl fun y _ => ?_
            simp only [Matrix.mulVec, dotProduct, star_sum, sum_mul, mul_sum]
            exact sum_comm
  rw [hq, B13_mulVec_eq, Complex.re_sum]
  exact sum_congr rfl fun y _ => by rw [complex_star_mul_self, Complex.ofReal_re]

/-- Elementary projection bound: for any `13 × 13` Hermitian matrix `K` with `Tr K = 1` and any
unit vector `v`, writing `x = Re ⟨v, K v⟩`, we have `x² + (1 - x)² / 12 ≤ Re Tr(K²)`. -/
lemma hermitian13_quad_lower (K : Matrix (Fin 13) (Fin 13) ℂ) (hH : Kᴴ = K)
    (htr : (K.trace).re = 1) (v : Fin 13 → ℂ) (hv : ∑ i : Fin 13, ‖v i‖ ^ 2 = 1) :
    let x := (star v ⬝ᵥ K.mulVec v).re
    x ^ 2 + (1 - x) ^ 2 / 12 ≤ ((K ^ 2).trace).re := by
  intro x
  let P : Matrix (Fin 13) (Fin 13) ℂ := Matrix.of fun i j => v i * star (v j)
  let Q : Matrix (Fin 13) (Fin 13) ℂ := 1 - P
  have hv_dot : (∑ i : Fin 13, star (v i) * v i) = 1 := by
    rw [show (∑ i : Fin 13, star (v i) * v i) = ((∑ i : Fin 13, ‖v i‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.ofReal_sum]; exact sum_congr rfl fun i _ => complex_star_mul_self (v i), hv]
    simp
  have hP_herm : Pᴴ = P := by
    ext i j; simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply, star_mul, star_star]
  have hQ_herm : Qᴴ = Q := by
    simp [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm]
  have hPP : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.of_apply]
    calc
      ∑ k : Fin 13, v i * star (v k) * (v k * star (v j))
          = v i * (∑ k : Fin 13, star (v k) * v k) * star (v j) := by
            rw [mul_sum, sum_mul]; exact sum_congr rfl fun k _ => by ring
      _ = v i * star (v j) := by rw [hv_dot, mul_one]
  have hPQ : P * Q = 0 := by simp [Q, mul_sub, hPP]
  have hQP : Q * P = 0 := by simp [Q, sub_mul, hPP]
  have hQQ : Q * Q = Q := by simp [Q, sub_mul, mul_sub, hPP]
  have hP_tr : P.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, P, Matrix.of_apply]
    calc ∑ i : Fin 13, v i * star (v i) = ∑ i : Fin 13, star (v i) * v i :=
          sum_congr rfl fun i _ => mul_comm _ _
      _ = 1 := hv_dot
  have hQ_tr : Q.trace = 12 := by
    rw [show Q = 1 - P from rfl, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hP_tr]
    norm_num
  have hK_real : star v ⬝ᵥ K.mulVec v = (x : ℂ) := by
    have hconj : star (star v ⬝ᵥ K.mulVec v) = star v ⬝ᵥ K.mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
        mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have hij : star (K j i) = K i j := by
        have := congrFun (congrFun hH i) j
        simpa [Matrix.conjTranspose_apply] using this
      rw [hij]; ring
    apply Complex.ext
    · simp [x]
    · have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith
  have hPKP : P * K * P = (x : ℂ) • P := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, P, Matrix.of_apply]
    have hsum : ∑ a : Fin 13, (∑ b : Fin 13, v i * star (v b) * K b a) * (v a * star (v j)) =
        (∑ a : Fin 13, ∑ b : Fin 13, star (v b) * K b a * v a) * (v i * star (v j)) := by
      rw [sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul, sum_mul]
      exact sum_congr rfl fun b _ => by ring
    rw [hsum]
    congr 1
    rw [sum_comm]
    have heq : (∑ b : Fin 13, ∑ a : Fin 13, star (v b) * K b a * v a) = star v ⬝ᵥ K.mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, mul_sum]
      exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring
    rw [heq, hK_real]
  let A := P * K * P
  let B := Q * K * P
  let Bh := P * K * Q
  let C := Q * K * Q
  have hB_herm : Bᴴ = Bh := by
    simp [B, Bh, Matrix.conjTranspose_mul, hP_herm, hQ_herm, hH, Matrix.mul_assoc]
  have hC_herm : Cᴴ = C := by
    simp [C, Matrix.conjTranspose_mul, hQ_herm, hH, Matrix.mul_assoc]
  have hK_split : K = A + B + Bh + C := by
    calc K = (P + Q) * K * (P + Q) := by simp [Q]
      _ = P * K * P + Q * K * P + P * K * Q + Q * K * Q := by
          simp only [add_mul, mul_add]; abel
  have htr_sq : (K ^ 2).trace = (A * A).trace + (B * Bh).trace + (Bh * B).trace + (C * C).trace := by
    have hPQ' (X : Matrix (Fin 13) (Fin 13) ℂ) : P * (Q * X) = 0 := by
      rw [← Matrix.mul_assoc, hPQ, Matrix.zero_mul]
    have hQP' (X : Matrix (Fin 13) (Fin 13) ℂ) : Q * (P * X) = 0 := by
      rw [← Matrix.mul_assoc, hQP, Matrix.zero_mul]
    have hAB : A * B = 0 := by simp [A, B, Matrix.mul_assoc, hPQ']
    have hABh : (A * Bh).trace = 0 := by
      rw [Matrix.trace_mul_comm]; simp [A, Bh, Matrix.mul_assoc, hQP']
    have hAC : A * C = 0 := by simp [A, C, Matrix.mul_assoc, hPQ']
    have hBA : (B * A).trace = 0 := by
      rw [Matrix.trace_mul_comm, hAB, Matrix.trace_zero]
    have hBB : (B * B).trace = 0 := by simp [B, Matrix.mul_assoc, hPQ']
    have hBC : B * C = 0 := by simp [B, C, Matrix.mul_assoc, hPQ']
    have hBhA : Bh * A = 0 := by simp [Bh, A, Matrix.mul_assoc, hQP']
    have hBhBh : (Bh * Bh).trace = 0 := by simp [Bh, Matrix.mul_assoc, hQP']
    have hBhC : (Bh * C).trace = 0 := by
      rw [Matrix.trace_mul_comm]; simp [Bh, C, Matrix.mul_assoc, hQP']
    have hCA : C * A = 0 := by simp [C, A, Matrix.mul_assoc, hQP']
    have hCB : (C * B).trace = 0 := by
      rw [Matrix.trace_mul_comm, hBC, Matrix.trace_zero]
    have hCBh : C * Bh = 0 := by simp [C, Bh, Matrix.mul_assoc, hQP']
    rw [sq, hK_split]
    simp only [add_mul, mul_add, Matrix.trace_add, hAB, hABh, hAC, hBA, hBB, hBC, hBhA, hBhBh,
      hBhC, hCA, hCB, hCBh, Matrix.trace_zero]
    ring
  have hAA_tr : ((A * A).trace).re = x ^ 2 := by
    have : A * A = ((x : ℂ) * (x : ℂ)) • P := by
      change (P * K * P) * (P * K * P) = _
      rw [hPKP, Matrix.smul_mul, Matrix.mul_smul, hPP, smul_smul]
    rw [this, Matrix.trace_smul, hP_tr, smul_eq_mul, mul_one, ← Complex.ofReal_mul,
      Complex.ofReal_re, sq]
  have hfrob (M : Matrix (Fin 13) (Fin 13) ℂ) :
      (Mᴴ * M).trace.re = ∑ i : Fin 13, ∑ j : Fin 13, ‖M i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [complex_star_mul_self, Complex.ofReal_re]
  have hBBh_nn : 0 ≤ ((B * Bh).trace).re := by
    rw [← hB_herm, Matrix.trace_mul_comm, hfrob]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hBhB_nn : 0 ≤ ((Bh * B).trace).re := by
    rw [← hB_herm, hfrob]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hCC_frob : ((C * C).trace).re = ∑ p : Fin 13 × Fin 13, ‖C p.1 p.2‖ ^ 2 := by
    rw [show (C * C).trace = (Cᴴ * C).trace by rw [hC_herm], hfrob, Fintype.sum_prod_type]
  have hQ_frob : (∑ p : Fin 13 × Fin 13, ‖Q p.1 p.2‖ ^ 2) = 12 := by
    rw [Fintype.sum_prod_type, ← hfrob Q, hQ_herm, hQQ, hQ_tr]
    norm_num
  have hQC_tr : (∑ p : Fin 13 × Fin 13, star (Q p.1 p.2) * C p.1 p.2).re = 1 - x := by
    have h1 : (∑ p : Fin 13 × Fin 13, star (Q p.1 p.2) * C p.1 p.2) = (Qᴴ * C).trace := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [sum_comm]
    rw [h1, hQ_herm]
    have h2 : Q * C = Q * K * Q := by simp [C, ← Matrix.mul_assoc, hQQ]
    have h3 : (Q * K * Q).trace = (Q * K).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQ]
    have h4 : (Q * K).trace = K.trace - (P * K).trace := by
      simp [Q, sub_mul, Matrix.trace_sub]
    have hPK_tr : ((P * K).trace).re = x := by
      have : (P * K).trace = (P * K * P).trace :=
        (by rw [Matrix.trace_mul_comm (P * K) P, ← Matrix.mul_assoc, hPP] :
          (P * K * P).trace = (P * K).trace).symm
      rw [this, hPKP, Matrix.trace_smul, hP_tr, smul_eq_mul, mul_one, Complex.ofReal_re]
    rw [h2, h3, h4, Complex.sub_re, htr, hPK_tr]
  have hcs1 : |1 - x| ≤ ∑ p : Fin 13 × Fin 13, ‖Q p.1 p.2‖ * ‖C p.1 p.2‖ := by
    rw [← hQC_tr]
    calc |(∑ p : Fin 13 × Fin 13, star (Q p.1 p.2) * C p.1 p.2).re|
        ≤ ‖∑ p : Fin 13 × Fin 13, star (Q p.1 p.2) * C p.1 p.2‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ p : Fin 13 × Fin 13, ‖star (Q p.1 p.2) * C p.1 p.2‖ := norm_sum_le _ _
      _ = ∑ p : Fin 13 × Fin 13, ‖Q p.1 p.2‖ * ‖C p.1 p.2‖ :=
          sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun p : Fin 13 × Fin 13 => ‖Q p.1 p.2‖)
    (fun p : Fin 13 × Fin 13 => ‖C p.1 p.2‖)
  rw [hQ_frob, ← hCC_frob] at hcs2
  have hsq1 : (1 - x) ^ 2 ≤ (∑ p : Fin 13 × Fin 13, ‖Q p.1 p.2‖ * ‖C p.1 p.2‖) ^ 2 := by
    rw [← sq_abs (1 - x)]
    nlinarith [abs_nonneg (1 - x)]
  have hCC_lb : (1 - x) ^ 2 / 12 ≤ ((C * C).trace).re := by linarith
  have htot := congrArg Complex.re htr_sq
  simp only [Complex.add_re] at htot
  linarith

/-- Master spectral-free lower bound from the `13 × 13` skew-symmetric double-copy kernel. -/
theorem exists_parity_param (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    let s := ∑ x : F2, ‖ψp ψ x‖ ^ 2
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 2 * s - s ^ 2 ∧ x ^ 2 + (1 - x) ^ 2 / 12 ≤ purity ψ := by
  intro s
  obtain ⟨v, hv_unit, hv_ker⟩ := exists_unit_ker_Bmm13 ψ
  let x : ℝ := (star v ⬝ᵥ (K13 ψ).mulVec v).re
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [show x = ∑ y : F2, ‖(Bmat ψ).mulVec (ι v) y‖ ^ 2 from K13_quad_nonneg ψ v]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · have hbm0 : (Bmm ψ).mulVec (ι v) = 0 := Bmm_mulVec_eq_zero_of_Bmm13 ψ v hv_ker
    have hsplit (y : F2) : (Bmat ψ).mulVec (ι v) y =
        (Bpp ψ).mulVec (ι v) y + (Bo ψ).mulVec (ι v) y := by
      have : (Bmat ψ).mulVec (ι v) =
          (Bpp ψ).mulVec (ι v) + (Bmm ψ).mulVec (ι v) + (Bo ψ).mulVec (ι v) := by
        rw [Bmat_decomp, Matrix.add_mulVec, Matrix.add_mulVec]
      have hy := congrFun this y
      rw [hbm0] at hy
      simpa using hy
    have hpp_ev (y : F2) : (Bpp ψ).mulVec (ι v) (-y) = (Bpp ψ).mulVec (ι v) y := by
      change (∑ z : F2, Bpp ψ (-y) z * ι v z) = ∑ z : F2, Bpp ψ y z * ι v z
      exact sum_congr rfl fun z _ => by rw [Bpp_even_x]
    have ho_odd (y : F2) : (Bo ψ).mulVec (ι v) (-y) = -(Bo ψ).mulVec (ι v) y := by
      change (∑ z : F2, Bo ψ (-y) z * ι v z) = -(∑ z : F2, Bo ψ y z * ι v z)
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun z _ => by rw [Bo_odd_x, neg_mul]
    have horth : (∑ y : F2, star ((Bpp ψ).mulVec (ι v) y) * (Bo ψ).mulVec (ι v) y) = 0 := by
      have hneg : (∑ y : F2, star ((Bpp ψ).mulVec (ι v) y) * (Bo ψ).mulVec (ι v) y) =
          -(∑ y : F2, star ((Bpp ψ).mulVec (ι v) y) * (Bo ψ).mulVec (ι v) y) := by
        rw [← sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.neg F2) _ _ fun y => ?_
        simp only [Equiv.neg_apply, hpp_ev, ho_odd, mul_neg, neg_neg]
      exact (mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by linear_combination hneg)).resolve_left two_ne_zero
    have hpyth : x =
        (∑ y : F2, ‖(Bpp ψ).mulVec (ι v) y‖ ^ 2) +
        (∑ y : F2, ‖(Bo ψ).mulVec (ι v) y‖ ^ 2) := by
      rw [show x = ∑ y : F2, ‖(Bmat ψ).mulVec (ι v) y‖ ^ 2 from K13_quad_nonneg ψ v]
      rw [← sum_add_distrib]
      have hpt (y : F2) : ‖(Bmat ψ).mulVec (ι v) y‖ ^ 2 =
          ‖(Bpp ψ).mulVec (ι v) y‖ ^ 2 + ‖(Bo ψ).mulVec (ι v) y‖ ^ 2 +
          2 * (star ((Bpp ψ).mulVec (ι v) y) * (Bo ψ).mulVec (ι v) y).re := by
        rw [hsplit y, complex_norm_sq_eq_re_mul_star, complex_norm_sq_eq_re_mul_star,
          complex_norm_sq_eq_re_mul_star, star_add]
        set a := (Bpp ψ).mulVec (ι v) y
        set b := (Bo ψ).mulVec (ι v) y
        have h1 := congrArg Complex.re (show (a + b) * (star a + star b) =
            a * star a + b * star b + (star a * b + star (star a * b)) by
          rw [star_mul, star_star]; ring)
        have hconj : (star (star a * b)).re = (star a * b).re := by
          rw [Complex.star_def, Complex.conj_re]
        simp only [Complex.add_re] at h1
        linarith
      simp_rw [hpt, sum_add_distrib, ← mul_sum, ← Complex.re_sum, horth, Complex.zero_re,
        mul_zero, add_zero]
    have hcs_row (M : Matrix F2 F2 ℂ) (y : F2) :
        ‖M.mulVec (ι v) y‖ ^ 2 ≤ ∑ z : F2, ‖M y z‖ ^ 2 := by
      have h1 : ‖M.mulVec (ι v) y‖ ≤ ∑ z : F2, ‖M y z‖ * ‖ι v z‖ := by
        calc ‖∑ z : F2, M y z * ι v z‖
            ≤ ∑ z : F2, ‖M y z * ι v z‖ := norm_sum_le _ _
          _ = ∑ z : F2, ‖M y z‖ * ‖ι v z‖ := sum_congr rfl fun z _ => norm_mul _ _
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun z : F2 => ‖M y z‖) (fun z : F2 => ‖ι v z‖)
      rw [ι_norm_sq, hv_unit, mul_one] at h2
      nlinarith [norm_nonneg (M.mulVec (ι v) y)]
    have hpp_ub : (∑ y : F2, ‖(Bpp ψ).mulVec (ι v) y‖ ^ 2) ≤ s ^ 2 := by
      calc (∑ y : F2, ‖(Bpp ψ).mulVec (ι v) y‖ ^ 2)
          ≤ ∑ y : F2, ∑ z : F2, ‖Bpp ψ y z‖ ^ 2 := sum_le_sum fun y _ => hcs_row (Bpp ψ) y
        _ = s ^ 2 := Bpp_norm_sq ψ
    have ho_ub : (∑ y : F2, ‖(Bo ψ).mulVec (ι v) y‖ ^ 2) ≤ 2 * s * (1 - s) := by
      calc (∑ y : F2, ‖(Bo ψ).mulVec (ι v) y‖ ^ 2)
          ≤ ∑ y : F2, ∑ z : F2, ‖Bo ψ y z‖ ^ 2 := sum_le_sum fun y _ => hcs_row (Bo ψ) y
        _ = 2 * s * (1 - s) := Bo_norm_sq ψ hn
    linarith
  · have hlb := hermitian13_quad_lower (K13 ψ) (K13_hermitian ψ) (K13_trace ψ hn) v hv_unit
    rw [K13_trace_sq ψ] at hlb
    exact hlb

/-! ### 4. Headline parity and Wigner-negativity bounds -/

/-- Every odd-parity normalized state on `(ℤ/5ℤ)²` satisfies `purity ψ ≥ 1/12`. -/
theorem odd_parity_lower (ψ : F2 → ℂ) (hn : IsNormalized ψ) (hodd : ∀ x, ψ (-x) = -ψ x) :
    1 / 12 ≤ purity ψ := by
  have hs0 : (∑ x : F2, ‖ψp ψ x‖ ^ 2) = 0 := by
    have : ∀ x, ψp ψ x = 0 := fun x => by unfold ψp; rw [hodd x]; ring
    simp [this]
  obtain ⟨x, hx0, hx_ub, hlb⟩ := exists_parity_param ψ hn
  rw [hs0] at hx_ub
  have hx : x = 0 := by linarith
  rw [hx] at hlb
  linarith

/-- Parity expectation `≤ 1 - 2√(24/25) ≈ -0.95959` forces `purity ψ ≥ 49/625`. -/
theorem parity_exp_lower (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : parityExp ψ ≤ 1 - 2 * Real.sqrt (24 / 25)) :
    49 / 625 ≤ purity ψ := by
  obtain ⟨hs0, hs1, _, hpe⟩ := parity_decomp ψ hn
  set s := ∑ x : F2, ‖ψp ψ x‖ ^ 2
  have hsr : Real.sqrt (24 / 25) ≤ 1 - s := by linarith
  have hsq : 24 / 25 ≤ (1 - s) ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24 / 25), Real.sqrt_nonneg (24 / 25)]
  obtain ⟨x, _, hx_ub, hlb⟩ := exists_parity_param ψ hn
  have hx_le : x ≤ 1 / 25 := by linarith
  have hfac : x ^ 2 + (1 - x) ^ 2 / 12 - 49 / 625 =
      (13 / 12) * (x - 1 / 25) * (x - 37 / 325) := by ring
  nlinarith

/-- Rational corollary: parity expectation `≤ -24/25` forces `purity ψ ≥ 49/625`. -/
theorem parity_exp_neg24_25 (ψ : F2 → ℂ) (hn : IsNormalized ψ) (h : parityExp ψ ≤ -24 / 25) :
    49 / 625 ≤ purity ψ := by
  apply parity_exp_lower ψ hn
  have hcmp : (-24 / 25 : ℝ) ≤ 1 - 2 * Real.sqrt (24 / 25) := by
    have : 2 * Real.sqrt (24 / 25) ≤ 49 / 25 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24 / 25), Real.sqrt_nonneg (24 / 25)]
    linarith
  linarith

/-- Any discrete Wigner value `≤ 1 - 2√(24/25)` forces `purity ψ ≥ 49/625`. -/
theorem wigner_lower_bound (ψ : F2 → ℂ) (hn : IsNormalized ψ) (r : F4)
    (h : wignerVal ψ r ≤ 1 - 2 * Real.sqrt (24 / 25)) :
    49 / 625 ≤ purity ψ := by
  have := parity_exp_lower (displace r ψ) (isNormalized_displace r ψ hn) h
  rwa [purity_displace] at this

/-- Every strict violation `purity ψ < 49/625` has all 625 Wigner values strictly above
`1 - 2√(24/25)`. -/
theorem wigner_min_gt (ψ : F2 → ℂ) (hn : IsNormalized ψ) (h : purity ψ < 49 / 625) :
    ∀ r : F4, 1 - 2 * Real.sqrt (24 / 25) < wignerVal ψ r := by
  intro r
  by_contra hc
  have := wigner_lower_bound ψ hn r (le_of_not_gt hc)
  linarith

/-- Achieving Wigner value `-1` at any phase-space point forces `purity ψ ≥ 1/12`. -/
theorem wigner_eq_neg_one_lower (ψ : F2 → ℂ) (hn : IsNormalized ψ) (r : F4)
    (h : wignerVal ψ r = -1) :
    1 / 12 ≤ purity ψ := by
  let φ := displace r ψ
  have hφn : IsNormalized φ := isNormalized_displace r ψ hn
  have hpe := (parity_decomp φ hφn).2.2.2
  change parityExp φ = -1 at h
  have hs0 : (∑ x : F2, ‖ψp φ x‖ ^ 2) = 0 := by linarith
  have hodd : ∀ x : F2, φ (-x) = -φ x := by
    intro x
    have hx : ‖ψp φ x‖ ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hs0 x (mem_univ x)
    have hpx : ψp φ x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    unfold ψp at hpx
    have : φ x + φ (-x) = 0 := by
      have h2 := congrArg (· * (2 : ℂ)) hpx
      simpa only [div_mul_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0), zero_mul] using h2
    exact eq_neg_of_add_eq_zero_right this
  have := odd_parity_lower φ hφn hodd
  rwa [purity_displace] at this

private lemma purity_eq_energy (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    let S := (univ : Finset F2).erase 0
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let V := 2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2)
    let D := 13 / 12 * (c - 1 / 25) * (37 / 325 - c)
    let E := ∑ u ∈ S, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) *
        (ψ (x + u) * star (ψ x))‖ ^ 2
    purity ψ = 49 / 625 + E + V - D := by
  intro S C c V D E
  have hrow4 (u : F2) :
      (∑ v : F2, weylPow ψ (u, v) ^ 2) =
        25 * ∑ w : F2, ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
    let g : F2 → ℂ := fun w =>
      ∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))
    have hft (v : F2) : ((weylPow ψ (u, v) : ℝ) : ℂ) = ∑ w : F2, g w * χ (dot v w) := by
      unfold weylPow χ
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
    have hnorm (v : F2) : weylPow ψ (u, v) ^ 2 = ‖∑ w : F2, g w * χ (dot v w)‖ ^ 2 := by
      rw [← hft v, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm]
    exact parseval2D g
  have hterm_u0 (w : F2) :
      ‖∑ x : F2, star (ψ (x + w + 0)) * ψ (x + w) * (ψ (x + 0) * star (ψ x))‖ ^ 2 = C w ^ 2 := by
    have hin : (∑ x : F2, star (ψ (x + w + 0)) * ψ (x + w) * (ψ (x + 0) * star (ψ x))) =
        ((C w : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [add_zero]
      have h1 (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      calc
        star (ψ (x + w)) * ψ (x + w) * (ψ x * star (ψ x))
            = (star (ψ (x + w)) * ψ (x + w)) * (star (ψ x) * ψ x) := by ring
        _ = ((‖ψ (x + w)‖ ^ 2 : ℝ) : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by rw [h1, h1]
        _ = ((‖ψ (x + w)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hin, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hterm_w0 (u : F2) :
      ‖∑ x : F2, star (ψ (x + 0 + u)) * ψ (x + 0) * (ψ (x + u) * star (ψ x))‖ ^ 2 = C u ^ 2 := by
    have hin : (∑ x : F2, star (ψ (x + 0 + u)) * ψ (x + 0) * (ψ (x + u) * star (ψ x))) =
        ((C u : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [add_zero]
      have h1 (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      calc
        star (ψ (x + u)) * ψ x * (ψ (x + u) * star (ψ x))
            = (star (ψ (x + u)) * ψ (x + u)) * (star (ψ x) * ψ x) := by ring
        _ = ((‖ψ (x + u)‖ ^ 2 : ℝ) : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by rw [h1, h1]
        _ = ((‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hin, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hp_decomp : purity ψ = c ^ 2 + 2 * (∑ u ∈ S, C u ^ 2) + E := by
    have hp1 : 25 * purity ψ = 25 * ∑ u : F2, ∑ w : F2,
        ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
      rw [purity_eq_weylPow, Fintype.sum_prod_type]
      simp_rw [hrow4, ← mul_sum]
    have hp2 : purity ψ = ∑ u : F2, ∑ w : F2,
        ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
      linarith only [hp1]
    have hu0 : (∑ w : F2, ‖∑ x : F2, star (ψ (x + w + 0)) * ψ (x + w) * (ψ (x + 0) * star (ψ x))‖ ^ 2) =
        c ^ 2 + ∑ w ∈ S, C w ^ 2 := by
      rw [← add_sum_erase _ _ (mem_univ (0 : F2))]
      simp_rw [hterm_u0]; rfl
    have huS : (∑ u ∈ S, ∑ w : F2,
        ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2) =
        (∑ u ∈ S, C u ^ 2) + E := by
      have hstep (u : F2) (_ : u ∈ S) :
          (∑ w : F2, ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2) =
            C u ^ 2 + ∑ w ∈ S,
              ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
        rw [← add_sum_erase _ _ (mem_univ (0 : F2)), hterm_w0]
      rw [sum_congr rfl hstep, sum_add_distrib]
    rw [hp2, ← add_sum_erase _ _ (mem_univ (0 : F2)), hu0, huS]
    ring
  have hC_sum : ∑ u ∈ S, C u = 1 - c := by
    have hall : ∑ u : F2, C u = 1 := by
      change (∑ u : F2, ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) = 1
      rw [sum_comm]
      have hin (x : F2) : (∑ u : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) = ‖ψ x‖ ^ 2 := by
        rw [← sum_mul]
        have hsh : (∑ u : F2, ‖ψ (x + u)‖ ^ 2) = 1 :=
          (Fintype.sum_equiv (Equiv.addLeft x) _ (fun y => ‖ψ y‖ ^ 2) fun _ => rfl).trans hn
        rw [hsh, one_mul]
      simp_rw [hin]; exact hn
    have hsp := add_sum_erase (univ : Finset F2) C (mem_univ (0 : F2))
    linarith only [hsp, hall]
  have hV_eq : 2 * (∑ u ∈ S, C u ^ 2) = (1 - c) ^ 2 / 12 + V := by
    have hScard : (S.card : ℝ) = 24 := by
      have : S.card = 24 := by simp [S, F2, ZMod.card]
      exact_mod_cast this
    have hexp (u : F2) : (C u - (1 - c) / 24) ^ 2 =
        C u ^ 2 - 2 * ((1 - c) / 24) * C u + ((1 - c) / 24) ^ 2 := by ring
    dsimp only [V]
    simp_rw [hexp]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hC_sum, sum_const, nsmul_eq_mul, hScard]
    ring
  rw [hp_decomp, hV_eq]
  dsimp only [D]
  ring

private lemma wignerVal_match (ψ : F2 → ℂ) (r₀ r₁ : F2) :
    wignerVal ψ (3 • r₀, -r₁) =
      (∑ x : F2, star (ψ (r₀ - x)) * ω ^ (dot r₁ (2 • x - r₀)).val * ψ x).re := by
  rw [wignerVal_eq_explicit]
  congr 1
  have h23 : 2 • (3 • r₀) = r₀ := by
    funext i
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    have : ∀ a : ZMod 5, (2 : ZMod 5) * (3 * a) = a := by decide
    exact this (r₀ i)
  refine (Fintype.sum_equiv (Equiv.subLeft r₀) _ _ fun x => ?_).symm
  simp only [Equiv.subLeft_apply, h23, sub_sub_cancel]
  have hph : dot r₁ (2 • x - r₀) = dot (2 • -r₁) (r₀ - x - 3 • r₀) := by
    simp only [dot, Fin.sum_univ_two, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    have ht : ∀ a b c : ZMod 5, a * (2 * b - c) = 2 * -a * (c - b - 3 * c) := by decide
    rw [ht (r₁ 0) (x 0) (r₀ 0), ht (r₁ 1) (x 1) (r₀ 1)]
  change star (ψ (r₀ - x)) * χ (dot r₁ (2 • x - r₀)) * ψ x =
    star (ψ (r₀ - x)) * χ (dot (2 • -r₁) (r₀ - x - 3 • r₀)) * ψ x
  rw [hph]

theorem proof_H1 : OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1.H1 := by
  intro ψ hn S C c V D E ⟨r₀, r₁, hr⟩
  have hw : wignerVal ψ (3 • r₀, -r₁) ≤ 1 - 2 * Real.sqrt (24 / 25) := by
    rw [wignerVal_match]; exact hr
  have hp : 49 / 625 ≤ purity ψ := wigner_lower_bound ψ hn (3 • r₀, -r₁) hw
  have he : purity ψ = 49 / 625 + E + V - D := purity_eq_energy ψ hn
  linarith only [hp, he]

end
end OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1.H1 :=
  OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1_H1.proof_H1
