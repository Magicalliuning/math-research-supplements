import Bipartite

/-!
# Symplectic reduced-state Fourier bound, `Sp(4,5)` transitivity, and 156 Lagrangians
Liuning Peng (@Magicalliuning), with Antigravity.

Extends `Bipartite.lean` with:
1. Symplectic form `symp` on `F4 = F2 × F2` and the exact reduced-state symplectic Fourier
   identity relating marginal sums `fA, fB` to the 25-point Weyl distributions `pA, pB`,
   yielding the strictly tighter fiberwise Fourier lower bound `bipartition_fourier_lower`,
   its symmetric version `bipartition_fourier_lower_B`, `bipartition_fourier_max`, and the
   exact variance excess identity `bipartition_fourier_strict_excess`.
2. Four elementary `Sp(4,5)` generators (`swap`, linear shear, quadratic phase shear, and
   partial 1D Fourier transform) realized on pure states `ψ : F2 → ℂ`.
3. Constructive transitivity of `Realizes` on all 325 nondegenerate symplectic bipartitions
   and all 156 Lagrangian subspaces, giving coordinate-free bounds
   `bipartition_fourier_lower_symp`, `bipartition_window_symp`,
   `exists_lagrangian_c_le_inv13`, and `all_lagrangians_c_window`.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintBipartite
namespace QuquintSymplectic
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### Character and 1D/2D Parseval helpers -/

private def χ (a : ZMod 5) : ℂ := ω ^ a.val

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

private lemma chi_sub (a b : ZMod 5) : χ (a - b) = χ a * star (χ b) := by
  rw [sub_eq_add_neg, chi_add, star_chi]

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

private lemma weylPow_nonneg (ψ : F2 → ℂ) (a : F4) : 0 ≤ weylPow ψ a := sq_nonneg _

private lemma norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]

private lemma parseval2D_prod (f : ZMod 5 × ZMod 5 → ℂ) :
    (∑ b : ZMod 5 × ZMod 5,
      ‖∑ a : ZMod 5 × ZMod 5, f a * χ (b.1 * a.1 + b.2 * a.2)‖ ^ 2) =
      25 * ∑ a : ZMod 5 × ZMod 5, ‖f a‖ ^ 2 := by
  have hinner (b : ZMod 5 × ZMod 5) :
      (∑ a : ZMod 5 × ZMod 5, f a * χ (b.1 * a.1 + b.2 * a.2)) =
        ∑ a1 : ZMod 5, (∑ a2 : ZMod 5, f (a1, a2) * χ (b.2 * a2)) * χ (b.1 * a1) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a1 _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun a2 _ => by rw [chi_add]; ring
  simp_rw [hinner]
  rw [Fintype.sum_prod_type_right]
  simp_rw [parseval1D]
  rw [← mul_sum, sum_comm]
  simp_rw [parseval1D]
  rw [← mul_sum, ← mul_assoc]
  norm_num
  rw [Fintype.sum_prod_type]

private lemma parseval2D_f2 (f : F2 → ℂ) :
    (∑ v : F2, ‖∑ x : F2, f x * χ (dot v x)‖ ^ 2) = 25 * ∑ x : F2, ‖f x‖ ^ 2 := by
  have h1 := parseval2D_prod (fun p => f ![p.1, p.2])
  have hl : (∑ v : F2, ‖∑ x : F2, f x * χ (dot v x)‖ ^ 2) =
      ∑ b : ZMod 5 × ZMod 5,
        ‖∑ a : ZMod 5 × ZMod 5, f ![a.1, a.2] * χ (b.1 * a.1 + b.2 * a.2)‖ ^ 2 := by
    refine Fintype.sum_equiv f2Equiv _ _ fun v => ?_
    congr 2
    exact Fintype.sum_equiv f2Equiv _ _ fun x => by
      change f x * χ (dot v x) = f ![x 0, x 1] * χ (v 0 * x 0 + v 1 * x 1)
      rw [f2_eta x]; simp [dot, Fin.sum_univ_two]
  have hr : (∑ a : ZMod 5 × ZMod 5, ‖f ![a.1, a.2]‖ ^ 2) = ∑ x : F2, ‖f x‖ ^ 2 := by
    exact (Fintype.sum_equiv f2Equiv _ _ fun x => by
      change ‖f x‖ ^ 2 = ‖f ![x 0, x 1]‖ ^ 2; rw [f2_eta x]).symm
  rw [hl, h1, hr]

private lemma pair_zero_eq : (![(0 : ZMod 5), 0], ![(0 : ZMod 5), 0]) = (0 : F4) := by
  ext i <;> fin_cases i <;> rfl

/-! ### 1. Symplectic form and exact reduced-state Fourier identity -/

def symp (a b : F4) : ZMod 5 := dot a.1 b.2 - dot a.2 b.1

def pA (ψ : F2 → ℂ) (a : ZMod 5 × ZMod 5) : ℝ := weylPow ψ (![a.1, 0], ![a.2, 0])

def pB (ψ : F2 → ℂ) (c : ZMod 5 × ZMod 5) : ℝ := weylPow ψ (![0, c.1], ![0, c.2])

def fA (ψ : F2 → ℂ) (b : ZMod 5 × ZMod 5) : ℝ :=
  ∑ c : ZMod 5 × ZMod 5, weylPow ψ (![b.1, c.1], ![b.2, c.2])

def fB (ψ : F2 → ℂ) (d : ZMod 5 × ZMod 5) : ℝ :=
  ∑ a : ZMod 5 × ZMod 5, weylPow ψ (![a.1, d.1], ![a.2, d.2])

def S2 : Finset (ZMod 5 × ZMod 5) := (univ : Finset (ZMod 5 × ZMod 5)).erase 0

lemma symp_self (a : F4) : symp a a = 0 := by
  simp only [symp, dot, Fin.sum_univ_two]; ring

lemma symp_antisymm (a b : F4) : symp a b = -symp b a := by
  simp only [symp, dot, Fin.sum_univ_two]; ring

lemma symp_add_left (a b c : F4) : symp (a + b) c = symp a c + symp b c := by
  simp only [symp, dot, Fin.sum_univ_two, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

lemma symp_add_right (a b c : F4) : symp a (b + c) = symp a b + symp a c := by
  simp only [symp, dot, Fin.sum_univ_two, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

lemma symp_smul_left (t : ZMod 5) (a b : F4) : symp (t • a) b = t * symp a b := by
  simp only [symp, dot, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

lemma symp_smul_right (t : ZMod 5) (a b : F4) : symp a (t • b) = t * symp a b := by
  simp only [symp, dot, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

private lemma fA_eq_sympFT_complex (ψ : F2 → ℂ) (b : ZMod 5 × ZMod 5) :
    ((fA ψ b : ℝ) : ℂ) =
      ∑ a : ZMod 5 × ZMod 5, χ (b.1 * a.2 - b.2 * a.1) * ((pA ψ a : ℝ) : ℂ) := by
  have hlhs : fA ψ b = 5 * ∑ x1 : ZMod 5, ∑ y1 : ZMod 5,
      ‖∑ x0 : ZMod 5, star (ψ ![x0 + b.1, y1]) * χ (b.2 * x0) * ψ ![x0, x1]‖ ^ 2 := by
    unfold fA
    rw [Fintype.sum_prod_type]
    have hrow (c1 : ZMod 5) :
        (∑ c2 : ZMod 5, weylPow ψ (![b.1, c1], ![b.2, c2])) =
          5 * ∑ x1 : ZMod 5,
            ‖∑ x0 : ZMod 5, star (ψ ![x0 + b.1, x1 + c1]) * χ (b.2 * x0) * ψ ![x0, x1]‖ ^ 2 := by
      have hmatch (c2 : ZMod 5) : weylPow ψ (![b.1, c1], ![b.2, c2]) =
          ‖∑ x1 : ZMod 5,
            (∑ x0 : ZMod 5, star (ψ ![x0 + b.1, x1 + c1]) * χ (b.2 * x0) * ψ ![x0, x1]) *
              χ (c2 * x1)‖ ^ 2 := by
        unfold weylPow
        change ‖∑ x : F2, star (ψ (x + ![b.1, c1])) * χ (dot ![b.2, c2] x) * ψ x‖ ^ 2 = _
        congr 2
        rw [Fintype.sum_equiv f2Equiv _
          (fun p : ZMod 5 × ZMod 5 =>
            star (ψ ![p.1 + b.1, p.2 + c1]) * χ (b.2 * p.1 + c2 * p.2) * ψ ![p.1, p.2])
          fun x => by
            change star (ψ (x + ![b.1, c1])) * χ (dot ![b.2, c2] x) * ψ x =
              star (ψ ![x 0 + b.1, x 1 + c1]) * χ (b.2 * x 0 + c2 * x 1) * ψ ![x 0, x 1]
            have hadd : x + ![b.1, c1] = ![x 0 + b.1, x 1 + c1] := by
              funext i; fin_cases i <;> simp
            have hdot : dot ![b.2, c2] x = b.2 * x 0 + c2 * x 1 := by
              simp [dot, Fin.sum_univ_two]
            rw [hadd, hdot, f2_eta x]]
        rw [Fintype.sum_prod_type_right]
        refine sum_congr rfl fun x1 _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun x0 _ => by rw [chi_add]; ring
      simp_rw [hmatch]
      exact parseval1D _
    simp_rw [hrow, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun x1 _ => ?_
    exact Fintype.sum_equiv (Equiv.addLeft x1) _ _ fun _ => rfl
  have hpA_exp (a : ZMod 5 × ZMod 5) :
      ((pA ψ a : ℝ) : ℂ) =
        ∑ x0 : ZMod 5, ∑ x1 : ZMod 5, ∑ y0 : ZMod 5, ∑ y1 : ZMod 5,
          star (ψ ![x0 + a.1, x1]) * ψ ![x0, x1] *
            ψ ![y0 + a.1, y1] * star (ψ ![y0, y1]) * χ (a.2 * (x0 - y0)) := by
    have hinner :
        (∑ x : F2, star (ψ (x + ![a.1, 0])) * ω ^ (dot ![a.2, 0] x).val * ψ x) =
          ∑ x0 : ZMod 5, ∑ x1 : ZMod 5,
            star (ψ ![x0 + a.1, x1]) * ψ ![x0, x1] * χ (a.2 * x0) := by
      rw [Fintype.sum_equiv f2Equiv _
        (fun p : ZMod 5 × ZMod 5 =>
          star (ψ ![p.1 + a.1, p.2]) * ψ ![p.1, p.2] * χ (a.2 * p.1))
        fun x => by
          change star (ψ (x + ![a.1, 0])) * χ (dot ![a.2, 0] x) * ψ x =
            star (ψ ![x 0 + a.1, x 1]) * ψ ![x 0, x 1] * χ (a.2 * x 0)
          have hadd : x + ![a.1, 0] = ![x 0 + a.1, x 1] := by
            funext i; fin_cases i <;> simp
          have hdot : dot ![a.2, 0] x = a.2 * x 0 := by simp [dot, Fin.sum_univ_two]
          rw [hadd, hdot, f2_eta x]; ring]
      exact Fintype.sum_prod_type _
    unfold pA weylPow
    rw [norm_sq_eq_mul_star, hinner, star_sum, sum_mul]
    refine sum_congr rfl fun x0 _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun x1 _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y0 _ => ?_
    rw [star_sum, mul_sum]
    refine sum_congr rfl fun y1 _ => ?_
    rw [star_mul, star_mul, star_star, star_chi]
    have hsub : a.2 * (x0 - y0) = a.2 * x0 + -(a.2 * y0) := by ring
    rw [hsub, chi_add]
    ring
  have hrhs :
      (∑ a : ZMod 5 × ZMod 5, χ (b.1 * a.2 - b.2 * a.1) * ((pA ψ a : ℝ) : ℂ)) =
        5 * ∑ x1 : ZMod 5, ∑ y1 : ZMod 5,
          ((‖∑ x0 : ZMod 5, star (ψ ![x0 + b.1, y1]) * χ (b.2 * x0) * ψ ![x0, x1]‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hpA_exp]
    rw [Fintype.sum_prod_type]
    have ha1 (a1 : ZMod 5) :
        (∑ a2 : ZMod 5, χ (b.1 * a2 - b.2 * a1) *
          ∑ x0 : ZMod 5, ∑ x1 : ZMod 5, ∑ y0 : ZMod 5, ∑ y1 : ZMod 5,
            star (ψ ![x0 + a1, x1]) * ψ ![x0, x1] *
              ψ ![y0 + a1, y1] * star (ψ ![y0, y1]) * χ (a2 * (x0 - y0))) =
        5 * ∑ x0 : ZMod 5, ∑ x1 : ZMod 5, ∑ y1 : ZMod 5,
          star (ψ ![x0 + a1, x1]) * ψ ![x0, x1] *
            ψ ![x0 + b.1 + a1, y1] * star (ψ ![x0 + b.1, y1]) * χ (-(b.2 * a1)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      have hx0 (x0 : ZMod 5) :
          (∑ a2 : ZMod 5, ∑ x1 : ZMod 5, ∑ y0 : ZMod 5, ∑ y1 : ZMod 5,
            χ (b.1 * a2 - b.2 * a1) *
              (star (ψ ![x0 + a1, x1]) * ψ ![x0, x1] *
                ψ ![y0 + a1, y1] * star (ψ ![y0, y1]) * χ (a2 * (x0 - y0)))) =
          5 * ∑ x1 : ZMod 5, ∑ y1 : ZMod 5,
            star (ψ ![x0 + a1, x1]) * ψ ![x0, x1] *
              ψ ![x0 + b.1 + a1, y1] * star (ψ ![x0 + b.1, y1]) * χ (-(b.2 * a1)) := by
        rw [sum_comm]
        conv_lhs =>
          arg 2; ext x1; rw [sum_comm]
          arg 2; ext y0; rw [sum_comm]
        conv_lhs => arg 2; ext x1; rw [sum_comm]
        rw [mul_sum]
        refine sum_congr rfl fun x1 _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y1 _ => ?_
        have hterm (y0 a2 : ZMod 5) :
            χ (b.1 * a2 - b.2 * a1) *
              (star (ψ ![x0 + a1, x1]) * ψ ![x0, x1] *
                ψ ![y0 + a1, y1] * star (ψ ![y0, y1]) * χ (a2 * (x0 - y0))) =
            (star (ψ ![x0 + a1, x1]) * ψ ![x0, x1] *
              ψ ![y0 + a1, y1] * star (ψ ![y0, y1]) * χ (-(b.2 * a1))) *
              χ ((x0 + b.1 - y0) * a2) := by
          have h1 : b.1 * a2 - b.2 * a1 = -(b.2 * a1) + b.1 * a2 := by ring
          have h2 : (x0 + b.1 - y0) * a2 = b.1 * a2 + a2 * (x0 - y0) := by ring
          rw [h1, h2, chi_add, chi_add]; ring
        simp_rw [hterm, ← mul_sum, sum_chi_zmod]
        have heq (y0 : ZMod 5) : x0 + b.1 - y0 = 0 ↔ y0 = x0 + b.1 := sub_eq_zero.trans eq_comm
        simp_rw [heq, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
        ring
      simp_rw [hx0, ← mul_sum]
    simp_rw [ha1, ← mul_sum]
    congr 1
    rw [sum_comm]
    conv_lhs => arg 2; ext x0; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun x1 _ => ?_
    conv_lhs => arg 2; ext x0; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun y1 _ => ?_
    rw [norm_sq_eq_mul_star, star_sum, sum_mul]
    refine sum_congr rfl fun x0 _ => ?_
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft x0) _ _ fun a1 => ?_
    simp only [Equiv.coe_addLeft, star_mul, star_star, star_chi]
    have hph : -(b.2 * a1) = b.2 * x0 + -(b.2 * (x0 + a1)) := by ring
    rw [hph, chi_add]
    have harg : x0 + b.1 + a1 = x0 + a1 + b.1 := by ring
    rw [harg]
    ring
  rw [hlhs, hrhs]
  push_cast
  rfl

theorem fA_eq_sympFT (ψ : F2 → ℂ) (b : ZMod 5 × ZMod 5) :
    fA ψ b = ∑ a : ZMod 5 × ZMod 5, (ω ^ ((b.1 * a.2 - b.2 * a.1).val)).re * pA ψ a := by
  have h := congrArg Complex.re (fA_eq_sympFT_complex ψ b)
  simp only [Complex.ofReal_re, Complex.re_sum] at h
  refine h.trans (sum_congr rfl fun a _ => ?_)
  simp [χ, Complex.mul_re]

theorem fA_zero (ψ : F2 → ℂ) : fA ψ 0 = 5 * cutPurity ψ := by
  unfold fA
  simpa using sideB_eq_cutPurity ψ

theorem fB_zero (ψ : F2 → ℂ) : fB ψ 0 = 5 * cutPurity ψ := by
  unfold fB
  simpa using sideA_eq_cutPurity ψ

private def f4ProdEquiv : (ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5) ≃ F4 :=
  { toFun := fun p => (![p.1.1, p.2.1], ![p.1.2, p.2.2])
    invFun := fun x => ((x.1 0, x.2 0), (x.1 1, x.2 1))
    left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
    right_inv := fun ⟨u, v⟩ => Prod.ext (f2_eta u) (f2_eta v) }

theorem fA_sum (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∑ b : ZMod 5 × ZMod 5, fA ψ b = 25 := by
  unfold fA
  rw [← Fintype.sum_prod_type (f := fun p : (ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5) =>
    weylPow ψ (![p.1.1, p.2.1], ![p.1.2, p.2.2]))]
  exact (Fintype.sum_equiv f4ProdEquiv _ (weylPow ψ) fun _ => rfl).trans (weylPow_sum ψ hn)

theorem fB_sum (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∑ d : ZMod 5 × ZMod 5, fB ψ d = 25 := by
  unfold fB
  rw [sum_comm, ← Fintype.sum_prod_type (f := fun p : (ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5) =>
    weylPow ψ (![p.1.1, p.2.1], ![p.1.2, p.2.2]))]
  exact (Fintype.sum_equiv f4ProdEquiv _ (weylPow ψ) fun _ => rfl).trans (weylPow_sum ψ hn)

theorem pA_le_fA (ψ : F2 → ℂ) (b : ZMod 5 × ZMod 5) : pA ψ b ≤ fA ψ b := by
  let g : ZMod 5 × ZMod 5 → ℝ := fun c => weylPow ψ (![b.1, c.1], ![b.2, c.2])
  change g (0, 0) ≤ ∑ c : ZMod 5 × ZMod 5, g c
  exact Finset.single_le_sum (f := g) (fun c _ => weylPow_nonneg ψ (![b.1, c.1], ![b.2, c.2]))
    (mem_univ ((0, 0) : ZMod 5 × ZMod 5))

theorem pB_le_fB (ψ : F2 → ℂ) (d : ZMod 5 × ZMod 5) : pB ψ d ≤ fB ψ d := by
  let g : ZMod 5 × ZMod 5 → ℝ := fun a => weylPow ψ (![a.1, d.1], ![a.2, d.2])
  change g (0, 0) ≤ ∑ a : ZMod 5 × ZMod 5, g a
  exact Finset.single_le_sum (f := g) (fun a _ => weylPow_nonneg ψ (![a.1, d.1], ![a.2, d.2]))
    (mem_univ ((0, 0) : ZMod 5 × ZMod 5))

theorem fA_parseval (ψ : F2 → ℂ) :
    ∑ b : ZMod 5 × ZMod 5, fA ψ b ^ 2 = 25 * ∑ a : ZMod 5 × ZMod 5, pA ψ a ^ 2 := by
  have hnorm (b : ZMod 5 × ZMod 5) :
      fA ψ b ^ 2 =
        ‖∑ a : ZMod 5 × ZMod 5, ((pA ψ a : ℝ) : ℂ) * χ (b.1 * a.2 + (-b.2) * a.1)‖ ^ 2 := by
    have hc := fA_eq_sympFT_complex ψ b
    have hsum :
        (∑ a : ZMod 5 × ZMod 5, χ (b.1 * a.2 - b.2 * a.1) * ((pA ψ a : ℝ) : ℂ)) =
          ∑ a : ZMod 5 × ZMod 5, ((pA ψ a : ℝ) : ℂ) * χ (b.1 * a.2 + (-b.2) * a.1) :=
      sum_congr rfl fun a _ => by rw [show b.1 * a.2 - b.2 * a.1 = b.1 * a.2 + (-b.2) * a.1 by ring]; ring
    rw [← hsum, ← hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  let sw : (ZMod 5 × ZMod 5) ≃ (ZMod 5 × ZMod 5) :=
    { toFun := fun p => (p.2, p.1)
      invFun := fun p => (p.2, p.1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let neg2 : (ZMod 5 × ZMod 5) ≃ (ZMod 5 × ZMod 5) :=
    { toFun := fun b => (b.1, -b.2)
      invFun := fun b => (b.1, -b.2)
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp }
  calc
    ∑ b : ZMod 5 × ZMod 5,
        ‖∑ a : ZMod 5 × ZMod 5, ((pA ψ a : ℝ) : ℂ) * χ (b.1 * a.2 + (-b.2) * a.1)‖ ^ 2
        = ∑ b : ZMod 5 × ZMod 5,
            ‖∑ a : ZMod 5 × ZMod 5, ((pA ψ (sw a) : ℝ) : ℂ) * χ (b.1 * a.1 + b.2 * a.2)‖ ^ 2 := by
          refine Fintype.sum_equiv neg2 _ _ fun b => ?_
          congr 2
          exact Fintype.sum_equiv sw _ _ fun _ => rfl
    _ = 25 * ∑ a : ZMod 5 × ZMod 5, ‖((pA ψ (sw a) : ℝ) : ℂ)‖ ^ 2 := parseval2D_prod _
    _ = 25 * ∑ a : ZMod 5 × ZMod 5, pA ψ a ^ 2 := by
          congr 1
          refine Fintype.sum_equiv sw _ _ fun a => ?_
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem fA_parseval_S2 (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∑ b ∈ S2, fA ψ b ^ 2 = 25 * (1 + ∑ a ∈ S2, pA ψ a ^ 2) - 25 * cutPurity ψ ^ 2 := by
  have hf : ∑ b ∈ S2, fA ψ b ^ 2 = (∑ b : ZMod 5 × ZMod 5, fA ψ b ^ 2) - fA ψ 0 ^ 2 :=
    sum_erase_eq_sub (mem_univ _)
  have hp : ∑ a ∈ S2, pA ψ a ^ 2 = (∑ a : ZMod 5 × ZMod 5, pA ψ a ^ 2) - pA ψ 0 ^ 2 :=
    sum_erase_eq_sub (mem_univ _)
  have hp0 : pA ψ 0 = 1 := by
    unfold pA; rw [show (![(0 : ZMod 5 × ZMod 5).1, 0], ![(0 : ZMod 5 × ZMod 5).2, 0]) = (0 : F4) from pair_zero_eq]
    exact weylPow_zero ψ hn
  rw [hf, fA_parseval, fA_zero]
  rw [hp0, one_pow] at hp
  linarith only [hp]

private lemma card_S2 : S2.card = 24 := by
  unfold S2
  rw [card_erase_of_mem (mem_univ _), card_univ]
  simp [ZMod.card]

private lemma sum_pA_S2 (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∑ a ∈ S2, pA ψ a = 5 * cutPurity ψ - 1 := by
  have hp0 : pA ψ 0 = 1 := by
    simp only [pA, Prod.fst_zero, Prod.snd_zero]; rw [pair_zero_eq]; exact weylPow_zero ψ hn
  rw [S2, sum_erase_eq_sub (mem_univ _), hp0]
  unfold pA
  rw [sideA_eq_cutPurity]

private lemma sum_pB_S2 (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∑ c ∈ S2, pB ψ c = 5 * cutPurity ψ - 1 := by
  have hp0 : pB ψ 0 = 1 := by
    simp only [pB, Prod.fst_zero, Prod.snd_zero]; rw [pair_zero_eq]; exact weylPow_zero ψ hn
  rw [S2, sum_erase_eq_sub (mem_univ _), hp0]
  unfold pB
  rw [sideB_eq_cutPurity]

private lemma purity_split_S2 (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    25 * purity ψ =
      1 + (∑ a ∈ S2, pA ψ a ^ 2) + (∑ c ∈ S2, pB ψ c ^ 2) +
        ∑ b ∈ S2, ∑ c ∈ S2, weylPow ψ (![b.1, c.1], ![b.2, c.2]) ^ 2 := by
  rw [purity_eq_weylPow]
  rw [← Fintype.sum_equiv f4ProdEquiv (fun p => weylPow ψ (f4ProdEquiv p) ^ 2)
    (fun a => weylPow ψ a ^ 2) (fun _ => rfl)]
  change (∑ p : (ZMod 5 × ZMod 5) × (ZMod 5 × ZMod 5),
      weylPow ψ (![p.1.1, p.2.1], ![p.1.2, p.2.2]) ^ 2) = _
  rw [Fintype.sum_prod_type]
  have hsplit_zero (g : ZMod 5 × ZMod 5 → ℝ) :
      (∑ x : ZMod 5 × ZMod 5, g x) = g 0 + ∑ x ∈ S2, g x := by
    rw [S2, sum_erase_eq_sub (mem_univ _)]; ring
  rw [hsplit_zero]
  simp_rw [hsplit_zero]
  rw [sum_add_distrib]
  have h00 : weylPow ψ (![0, 0], ![0, 0]) ^ 2 = 1 := by
    rw [pair_zero_eq, weylPow_zero ψ hn, one_pow]
  have hpA (a : ZMod 5 × ZMod 5) : weylPow ψ (![a.1, 0], ![a.2, 0]) ^ 2 = pA ψ a ^ 2 := rfl
  have hpB (c : ZMod 5 × ZMod 5) : weylPow ψ (![0, c.1], ![0, c.2]) ^ 2 = pB ψ c ^ 2 := rfl
  simp only [Prod.fst_zero, Prod.snd_zero, h00, hpA, hpB]
  ring

theorem bipartition_fourier_lower (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    1 + (∑ a ∈ S2, pA ψ a ^ 2) + (∑ c ∈ S2, pB ψ c ^ 2) +
      (1 / 24 : ℝ) * ∑ b ∈ S2, (fA ψ b - pA ψ b) ^ 2 ≤ 25 * purity ψ := by
  rw [purity_split_S2 ψ hn]
  have hfiber (b : ZMod 5 × ZMod 5) :
      (fA ψ b - pA ψ b) ^ 2 ≤ 24 * ∑ c ∈ S2, weylPow ψ (![b.1, c.1], ![b.2, c.2]) ^ 2 := by
    have hf : fA ψ b - pA ψ b = ∑ c ∈ S2, weylPow ψ (![b.1, c.1], ![b.2, c.2]) := by
      unfold fA pA
      exact (sum_erase_eq_sub (mem_univ (0 : ZMod 5 × ZMod 5))).symm
    rw [hf]
    have hcs := sq_sum_le_card_mul_sum_sq (s := S2)
      (f := fun c => weylPow ψ (![b.1, c.1], ![b.2, c.2]))
    rw [card_S2] at hcs
    push_cast at hcs
    exact hcs
  have hsum : (∑ b ∈ S2, (fA ψ b - pA ψ b) ^ 2) ≤
      24 * ∑ b ∈ S2, ∑ c ∈ S2, weylPow ψ (![b.1, c.1], ![b.2, c.2]) ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun b _ => hfiber b
  linarith only [hsum]

theorem bipartition_fourier_strict_excess (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    1 + (∑ a ∈ S2, pA ψ a ^ 2) + (∑ c ∈ S2, pB ψ c ^ 2) +
      (1 / 24 : ℝ) * ∑ b ∈ S2, (fA ψ b - pA ψ b) ^ 2 =
      (25 / 13 + 13 / 144 * (5 * cutPurity ψ - 25 / 13) ^ 2) +
      (∑ a ∈ S2, (pA ψ a - (5 * cutPurity ψ - 1) / 24) ^ 2) +
      (∑ c ∈ S2, (pB ψ c - (5 * cutPurity ψ - 1) / 24) ^ 2) +
      (1 / 24 : ℝ) * ∑ b ∈ S2, ((fA ψ b - pA ψ b) - (26 - 10 * cutPurity ψ) / 24) ^ 2 := by
  have hvar (g : ZMod 5 × ZMod 5 → ℝ) (m : ℝ) (hm : ∑ x ∈ S2, g x = m) :
      ∑ x ∈ S2, (g x - m / 24) ^ 2 = (∑ x ∈ S2, g x ^ 2) - m ^ 2 / 24 := by
    have hexp (x : ZMod 5 × ZMod 5) :
        (g x - m / 24) ^ 2 = g x ^ 2 - (m / 12) * g x + m ^ 2 / 576 := by ring
    simp_rw [hexp]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hm, sum_const, card_S2, nsmul_eq_mul]
    push_cast; ring
  have hsF : ∑ b ∈ S2, (fA ψ b - pA ψ b) = 26 - 10 * cutPurity ψ := by
    rw [sum_sub_distrib, sum_pA_S2 ψ hn, S2, sum_erase_eq_sub (mem_univ _),
      fA_sum ψ hn, fA_zero ψ]
    ring
  rw [hvar (pA ψ) (5 * cutPurity ψ - 1) (sum_pA_S2 ψ hn),
      hvar (pB ψ) (5 * cutPurity ψ - 1) (sum_pB_S2 ψ hn),
      hvar (fun b => fA ψ b - pA ψ b) (26 - 10 * cutPurity ψ) hsF]
  ring

/-! ### 2. `Sp(4,5)` symplectic group generators acting on `weylPow` -/

def Realizes (ψ : F2 → ℂ) (g : F4 ≃ F4) : Prop :=
  (∀ x y, symp (g x) (g y) = symp x y) ∧
  (∀ x y, g (x + y) = g x + g y) ∧
  ∃ φ : F2 → ℂ, IsNormalized φ ∧ ∀ x, weylPow φ x = weylPow ψ (g x)

lemma Realizes.refl (ψ : F2 → ℂ) (hn : IsNormalized ψ) : Realizes ψ (Equiv.refl F4) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, ψ, hn, fun _ => rfl⟩

lemma Realizes.comp {ψ : F2 → ℂ} {g₁ g₂ : F4 ≃ F4}
    (h₁ : Realizes ψ g₁) (h₂ : ∀ φ, IsNormalized φ → Realizes φ g₂) :
    Realizes ψ (g₂.trans g₁) := by
  obtain ⟨hs₁, ha₁, φ₁, hn₁, hw₁⟩ := h₁
  obtain ⟨hs₂, ha₂, φ₂, hn₂, hw₂⟩ := h₂ φ₁ hn₁
  exact ⟨fun x y => (hs₁ _ _).trans (hs₂ x y),
    fun x y => by show g₁ (g₂ (x + y)) = g₁ (g₂ x) + g₁ (g₂ y); rw [ha₂, ha₁],
    φ₂, hn₂, fun x => (hw₂ x).trans (hw₁ (g₂ x))⟩

lemma Realizes.purity_eq {ψ φ : F2 → ℂ} {g : F4 ≃ F4}
    (hw : ∀ x, weylPow φ x = weylPow ψ (g x)) : purity φ = purity ψ := by
  have h : 25 * purity φ = 25 * purity ψ := by
    rw [purity_eq_weylPow, purity_eq_weylPow]
    exact Fintype.sum_equiv g (fun x => weylPow φ x ^ 2) (fun y => weylPow ψ y ^ 2)
      fun x => by rw [hw x]
  linarith only [h]

private lemma add_map_zero {g : F4 → F4} (ha : ∀ x y, g (x + y) = g x + g y) : g 0 = 0 := by
  have h := ha 0 0
  rw [add_zero] at h
  exact add_left_cancel (a := g 0) (by rw [add_zero]; exact h.symm)

private lemma add_map_smul {g : F4 → F4} (ha : ∀ x y, g (x + y) = g x + g y)
    (t : ZMod 5) (x : F4) : g (t • x) = t • g x := by
  have hnat : ∀ n : ℕ, g (n • x) = n • g x := by
    intro n; induction n with
    | zero => simp [add_map_zero ha]
    | succ n ih => rw [succ_nsmul, ha, ih, succ_nsmul]
  have hcast (n : ℕ) (z : F4) : n • z = (n : ZMod 5) • z := by
    ext i <;> simp [nsmul_eq_mul, smul_eq_mul]
  simpa only [hcast, ZMod.natCast_zmod_val] using hnat t.val

private lemma add_map_symm {g : F4 ≃ F4} (ha : ∀ x y, g (x + y) = g x + g y)
    (x y : F4) : g.symm (x + y) = g.symm x + g.symm y := by
  apply g.injective
  rw [g.apply_symm_apply, ha, g.apply_symm_apply, g.apply_symm_apply]

def swapEquiv : F4 ≃ F4 :=
  { toFun := fun p => (![p.1 1, p.1 0], ![p.2 1, p.2 0])
    invFun := fun p => (![p.1 1, p.1 0], ![p.2 1, p.2 0])
    left_inv := fun ⟨u, v⟩ => Prod.ext (by funext i; fin_cases i <;> rfl)
      (by funext i; fin_cases i <;> rfl)
    right_inv := fun ⟨u, v⟩ => Prod.ext (by funext i; fin_cases i <;> rfl)
      (by funext i; fin_cases i <;> rfl) }

theorem realizes_swap (ψ : F2 → ℂ) (hn : IsNormalized ψ) : Realizes ψ swapEquiv := by
  let sw2 : F2 ≃ F2 :=
    { toFun := fun x => ![x 1, x 0]
      invFun := fun x => ![x 1, x 0]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun x => by funext i; fin_cases i <;> rfl }
  refine ⟨fun x y => ?_, fun x y => ?_, fun x => ψ (sw2 x), ?_, fun ⟨u, v⟩ => ?_⟩
  · simp [symp, swapEquiv, dot, Fin.sum_univ_two]; ring
  · ext i <;> fin_cases i <;> rfl
  · exact (Fintype.sum_equiv sw2 (fun x => ‖ψ (sw2 x)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2)
      fun _ => rfl).trans hn
  · unfold weylPow
    congr 2
    refine Fintype.sum_equiv sw2 _ _ fun x => ?_
    have h1 : sw2 (x + u) = sw2 x + ![u 1, u 0] := by funext i; fin_cases i <;> rfl
    have h2 : dot v x = dot ![v 1, v 0] (sw2 x) := by
      simp [dot, sw2, Fin.sum_univ_two]; ring
    dsimp only [swapEquiv, Equiv.coe_fn_mk]
    rw [h1, h2]

theorem fB_eq_sympFT (ψ : F2 → ℂ) (d : ZMod 5 × ZMod 5) :
    fB ψ d = ∑ c : ZMod 5 × ZMod 5, (ω ^ ((d.1 * c.2 - d.2 * c.1).val)).re * pB ψ c := by
  let ψs : F2 → ℂ := fun x => ψ ![x 1, x 0]
  have hweyl (u v : F2) : weylPow ψs (u, v) = weylPow ψ (![u 1, u 0], ![v 1, v 0]) := by
    let sw2 : F2 ≃ F2 :=
      { toFun := fun x => ![x 1, x 0]
        invFun := fun x => ![x 1, x 0]
        left_inv := fun x => by funext i; fin_cases i <;> rfl
        right_inv := fun x => by funext i; fin_cases i <;> rfl }
    unfold weylPow
    congr 2
    refine Fintype.sum_equiv sw2 _ _ fun x => ?_
    have h1 : sw2 (x + u) = sw2 x + ![u 1, u 0] := by funext i; fin_cases i <;> rfl
    have h2 : dot v x = dot ![v 1, v 0] (sw2 x) := by
      simp [dot, sw2, Fin.sum_univ_two]; ring
    change star (ψ (sw2 (x + u))) * ω ^ (dot v x).val * ψ (sw2 x) = _
    rw [h1, h2]
  have hf : fA ψs d = fB ψ d := by
    unfold fA fB
    exact sum_congr rfl fun a _ => by rw [hweyl]; rfl
  have hp (c : ZMod 5 × ZMod 5) : pA ψs c = pB ψ c := by
    unfold pA pB; rw [hweyl]; rfl
  rw [← hf, fA_eq_sympFT]
  exact sum_congr rfl fun c _ => by rw [hp]

theorem fB_parseval (ψ : F2 → ℂ) :
    ∑ d : ZMod 5 × ZMod 5, fB ψ d ^ 2 = 25 * ∑ c : ZMod 5 × ZMod 5, pB ψ c ^ 2 := by
  let ψs : F2 → ℂ := fun x => ψ ![x 1, x 0]
  have hweyl (u v : F2) : weylPow ψs (u, v) = weylPow ψ (![u 1, u 0], ![v 1, v 0]) := by
    let sw2 : F2 ≃ F2 :=
      { toFun := fun x => ![x 1, x 0]
        invFun := fun x => ![x 1, x 0]
        left_inv := fun x => by funext i; fin_cases i <;> rfl
        right_inv := fun x => by funext i; fin_cases i <;> rfl }
    unfold weylPow
    congr 2
    refine Fintype.sum_equiv sw2 _ _ fun x => ?_
    have h1 : sw2 (x + u) = sw2 x + ![u 1, u 0] := by funext i; fin_cases i <;> rfl
    have h2 : dot v x = dot ![v 1, v 0] (sw2 x) := by
      simp [dot, sw2, Fin.sum_univ_two]; ring
    change star (ψ (sw2 (x + u))) * ω ^ (dot v x).val * ψ (sw2 x) = _
    rw [h1, h2]
  have hf (d : ZMod 5 × ZMod 5) : fA ψs d = fB ψ d := by
    unfold fA fB; exact sum_congr rfl fun a _ => by rw [hweyl]; rfl
  have hp (c : ZMod 5 × ZMod 5) : pA ψs c = pB ψ c := by
    unfold pA pB; rw [hweyl]; rfl
  simp_rw [← hf, ← hp]
  exact fA_parseval ψs

theorem bipartition_fourier_lower_B (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    1 + (∑ a ∈ S2, pA ψ a ^ 2) + (∑ c ∈ S2, pB ψ c ^ 2) +
      (1 / 24 : ℝ) * ∑ d ∈ S2, (fB ψ d - pB ψ d) ^ 2 ≤ 25 * purity ψ := by
  rw [purity_split_S2 ψ hn, sum_comm (s := S2) (t := S2)]
  have hfiber (d : ZMod 5 × ZMod 5) :
      (fB ψ d - pB ψ d) ^ 2 ≤ 24 * ∑ a ∈ S2, weylPow ψ (![a.1, d.1], ![a.2, d.2]) ^ 2 := by
    have hf : fB ψ d - pB ψ d = ∑ a ∈ S2, weylPow ψ (![a.1, d.1], ![a.2, d.2]) := by
      unfold fB pB
      exact (sum_erase_eq_sub (mem_univ (0 : ZMod 5 × ZMod 5))).symm
    rw [hf]
    have hcs := sq_sum_le_card_mul_sum_sq (s := S2)
      (f := fun a => weylPow ψ (![a.1, d.1], ![a.2, d.2]))
    rw [card_S2] at hcs
    push_cast at hcs
    exact hcs
  have hsum : (∑ d ∈ S2, (fB ψ d - pB ψ d) ^ 2) ≤
      24 * ∑ d ∈ S2, ∑ a ∈ S2, weylPow ψ (![a.1, d.1], ![a.2, d.2]) ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun d _ => hfiber d
  linarith only [hsum]

theorem bipartition_fourier_max (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    1 + (∑ a ∈ S2, pA ψ a ^ 2) + (∑ c ∈ S2, pB ψ c ^ 2) +
      (1 / 24 : ℝ) * max (∑ b ∈ S2, (fA ψ b - pA ψ b) ^ 2)
        (∑ d ∈ S2, (fB ψ d - pB ψ d) ^ 2) ≤ 25 * purity ψ := by
  rcases max_choice (∑ b ∈ S2, (fA ψ b - pA ψ b) ^ 2) (∑ d ∈ S2, (fB ψ d - pB ψ d) ^ 2) with h | h
  · rw [h]; exact bipartition_fourier_lower ψ hn
  · rw [h]; exact bipartition_fourier_lower_B ψ hn

def shearLinEquiv (c : ZMod 5) : F4 ≃ F4 :=
  { toFun := fun p => (![p.1 0 + c * p.1 1, p.1 1], ![p.2 0, p.2 1 - c * p.2 0])
    invFun := fun p => (![p.1 0 - c * p.1 1, p.1 1], ![p.2 0, p.2 1 + c * p.2 0])
    left_inv := fun ⟨u, v⟩ => Prod.ext
      (by funext i; fin_cases i <;> simp)
      (by funext i; fin_cases i <;> simp)
    right_inv := fun ⟨u, v⟩ => Prod.ext
      (by funext i; fin_cases i <;> simp)
      (by funext i; fin_cases i <;> simp) }

theorem realizes_shear_lin (ψ : F2 → ℂ) (hn : IsNormalized ψ) (c : ZMod 5) :
    Realizes ψ (shearLinEquiv c) := by
  let L : F2 ≃ F2 :=
    { toFun := fun x => ![x 0 + c * x 1, x 1]
      invFun := fun y => ![y 0 - c * y 1, y 1]
      left_inv := fun x => by funext i; fin_cases i <;> simp
      right_inv := fun y => by funext i; fin_cases i <;> simp }
  refine ⟨fun x y => ?_, fun x y => ?_, fun x => ψ (L x), ?_, fun ⟨u, v⟩ => ?_⟩
  · simp [symp, shearLinEquiv, dot, Fin.sum_univ_two]; ring
  · ext i <;> fin_cases i <;> simp [shearLinEquiv] <;> ring
  · exact (Fintype.sum_equiv L (fun x => ‖ψ (L x)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2)
      fun _ => rfl).trans hn
  · unfold weylPow
    congr 2
    refine Fintype.sum_equiv L _ _ fun x => ?_
    have h1 : L (x + u) = L x + ![u 0 + c * u 1, u 1] := by
      funext i; fin_cases i <;> (simp [L]; try ring)
    have h2 : dot v x = dot ![v 0, v 1 - c * v 0] (L x) := by
      simp [dot, L, Fin.sum_univ_two]; ring
    dsimp only [shearLinEquiv, Equiv.coe_fn_mk]
    rw [h1, h2]

def quadShearEquiv (A B D : ZMod 5) : F4 ≃ F4 :=
  { toFun := fun p => (p.1, ![p.2 0 + (A * p.1 0 + B * p.1 1), p.2 1 + (B * p.1 0 + D * p.1 1)])
    invFun := fun p => (p.1, ![p.2 0 - (A * p.1 0 + B * p.1 1), p.2 1 - (B * p.1 0 + D * p.1 1)])
    left_inv := fun ⟨u, v⟩ => Prod.ext rfl (by funext i; fin_cases i <;> simp)
    right_inv := fun ⟨u, v⟩ => Prod.ext rfl (by funext i; fin_cases i <;> simp) }

theorem realizes_quad_shear (ψ : F2 → ℂ) (hn : IsNormalized ψ) (A B D : ZMod 5) :
    Realizes ψ (quadShearEquiv A B D) := by
  let q : F2 → ZMod 5 := fun x => A * x 0 * x 0 + 2 * B * x 0 * x 1 + D * x 1 * x 1
  let φ : F2 → ℂ := fun x => χ (2 * q x) * ψ x
  refine ⟨fun x y => ?_, fun x y => ?_, φ, ?_, fun ⟨u, v⟩ => ?_⟩
  · simp [symp, quadShearEquiv, dot, Fin.sum_univ_two]; ring
  · ext i <;> fin_cases i <;> simp [quadShearEquiv] <;> ring
  · unfold IsNormalized
    refine (sum_congr rfl fun x _ => ?_).trans hn
    simp [φ, norm_chi]
  · unfold weylPow
    change ‖∑ x : F2, star (φ (x + u)) * χ (dot v x) * φ x‖ ^ 2 =
      ‖∑ x : F2, star (ψ (x + u)) * χ (dot ![v 0 + (A * u 0 + B * u 1),
        v 1 + (B * u 0 + D * u 1)] x) * ψ x‖ ^ 2
    have hsum :
        (∑ x : F2, star (φ (x + u)) * χ (dot v x) * φ x) =
          χ (-(2 * q u)) *
            ∑ x : F2, star (ψ (x + u)) *
              χ (dot ![v 0 + (A * u 0 + B * u 1), v 1 + (B * u 0 + D * u 1)] x) * ψ x := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [φ, star_mul, star_chi]
      have hphase : -(2 * q (x + u)) + dot v x + 2 * q x =
          -(2 * q u) + dot ![v 0 + (A * u 0 + B * u 1), v 1 + (B * u 0 + D * u 1)] x := by
        simp only [q, dot, Fin.sum_univ_two, Pi.add_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have h5 : (5 : ZMod 5) = 0 := by decide
        linear_combination (-(A * u 0 * x 0 + B * u 1 * x 0 + B * u 0 * x 1 + D * u 1 * x 1)) * h5
      have hchi : χ (-(2 * q (x + u))) * χ (dot v x) * χ (2 * q x) =
          χ (-(2 * q u)) *
            χ (dot ![v 0 + (A * u 0 + B * u 1), v 1 + (B * u 0 + D * u 1)] x) := by
        rw [← chi_add, ← chi_add, ← chi_add, hphase]
      calc
        star (ψ (x + u)) * χ (-(2 * q (x + u))) * χ (dot v x) * (χ (2 * q x) * ψ x)
            = (χ (-(2 * q (x + u))) * χ (dot v x) * χ (2 * q x)) * (star (ψ (x + u)) * ψ x) := by
              ring
        _ = (χ (-(2 * q u)) *
              χ (dot ![v 0 + (A * u 0 + B * u 1), v 1 + (B * u 0 + D * u 1)] x)) *
              (star (ψ (x + u)) * ψ x) := by rw [hchi]
        _ = _ := by ring
    rw [hsum, norm_mul, norm_chi, one_mul]

def pft1Equiv : F4 ≃ F4 :=
  { toFun := fun p => (![p.1 0, -p.2 1], ![p.2 0, p.1 1])
    invFun := fun p => (![p.1 0, p.2 1], ![p.2 0, -p.1 1])
    left_inv := fun ⟨u, v⟩ => Prod.ext
      (by funext i; fin_cases i <;> simp)
      (by funext i; fin_cases i <;> simp)
    right_inv := fun ⟨u, v⟩ => Prod.ext
      (by funext i; fin_cases i <;> simp)
      (by funext i; fin_cases i <;> simp) }

theorem realizes_pft1 (ψ : F2 → ℂ) (hn : IsNormalized ψ) : Realizes ψ pft1Equiv := by
  let s5 : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)
  have hstar_s5 : star s5 = s5 := by simp [s5]
  have hs5_sq : s5 * s5 = 5 := by
    simp only [s5, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hs5_inv_sq : s5⁻¹ * s5⁻¹ = (1 / 5 : ℂ) := by
    rw [← mul_inv, hs5_sq]; norm_num
  let φ : F2 → ℂ := fun x => s5⁻¹ * ∑ y1 : ZMod 5, χ (-(x 1 * y1)) * ψ ![x 0, y1]
  refine ⟨fun x y => ?_, fun x y => ?_, φ, ?_, fun ⟨u, v⟩ => ?_⟩
  · simp [symp, pft1Equiv, dot, Fin.sum_univ_two]; ring
  · ext i <;> fin_cases i <;> (simp [pft1Equiv]; try ring)
  · unfold IsNormalized
    rw [Fintype.sum_equiv f2Equiv _ (fun p : ZMod 5 × ZMod 5 => ‖φ ![p.1, p.2]‖ ^ 2)
      fun x => by change ‖φ x‖ ^ 2 = ‖φ ![x 0, x 1]‖ ^ 2; rw [f2_eta x]]
    rw [Fintype.sum_prod_type]
    have hrow (x0 : ZMod 5) :
        (∑ x1 : ZMod 5, ‖φ ![x0, x1]‖ ^ 2) = ∑ y1 : ZMod 5, ‖ψ ![x0, y1]‖ ^ 2 := by
      have hterm (x1 : ZMod 5) :
          ‖φ ![x0, x1]‖ ^ 2 =
            (1 / 5 : ℝ) * ‖∑ y1 : ZMod 5, ψ ![x0, y1] * χ ((-x1) * y1)‖ ^ 2 := by
        simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, norm_inv, mul_pow]
        have hns : ‖s5‖⁻¹ ^ 2 = (1 / 5 : ℝ) := by
          simp [s5, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 5),
            inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        rw [hns]
        congr 1; congr 2
        exact sum_congr rfl fun y1 _ => by
          rw [show -(x1 * y1) = (-x1) * y1 by ring]; ring
      simp_rw [hterm, ← mul_sum]
      have hneg : (∑ x1 : ZMod 5, ‖∑ y1 : ZMod 5, ψ ![x0, y1] * χ ((-x1) * y1)‖ ^ 2) =
          ∑ t : ZMod 5, ‖∑ y1 : ZMod 5, ψ ![x0, y1] * χ (t * y1)‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.neg (ZMod 5)) _ _ fun _ => rfl
      rw [hneg, parseval1D]
      ring
    simp_rw [hrow]
    rw [← Fintype.sum_prod_type (f := fun p : ZMod 5 × ZMod 5 => ‖ψ ![p.1, p.2]‖ ^ 2)]
    exact (Fintype.sum_equiv f2Equiv (fun x => ‖ψ x‖ ^ 2)
      (fun p : ZMod 5 × ZMod 5 => ‖ψ ![p.1, p.2]‖ ^ 2)
      fun x => by change ‖ψ x‖ ^ 2 = ‖ψ ![x 0, x 1]‖ ^ 2; rw [f2_eta x]).symm.trans hn
  · unfold weylPow
    change ‖∑ x : F2, star (φ (x + u)) * χ (dot v x) * φ x‖ ^ 2 =
      ‖∑ x : F2, star (ψ (x + ![u 0, -v 1])) * χ (dot ![v 0, u 1] x) * ψ x‖ ^ 2
    have hsum :
        (∑ x : F2, star (φ (x + u)) * χ (dot v x) * φ x) =
          χ (-(u 1 * v 1)) *
            ∑ x : F2, star (ψ (x + ![u 0, -v 1])) * χ (dot ![v 0, u 1] x) * ψ x := by
      rw [Fintype.sum_equiv f2Equiv _
        (fun p : ZMod 5 × ZMod 5 =>
          star (φ ![p.1 + u 0, p.2 + u 1]) * χ (v 0 * p.1 + v 1 * p.2) * φ ![p.1, p.2])
        fun x => by
          have hadd : x + u = ![x 0 + u 0, x 1 + u 1] := by funext i; fin_cases i <;> rfl
          have hdot : dot v x = v 0 * x 0 + v 1 * x 1 := by simp [dot, Fin.sum_univ_two]
          change star (φ (x + u)) * χ (dot v x) * φ x =
            star (φ ![x 0 + u 0, x 1 + u 1]) * χ (v 0 * x 0 + v 1 * x 1) * φ ![x 0, x 1]
          rw [hadd, hdot, f2_eta x]]
      rw [Fintype.sum_prod_type]
      have hx0 (x0 : ZMod 5) :
          (∑ x1 : ZMod 5,
            star (φ ![x0 + u 0, x1 + u 1]) * χ (v 0 * x0 + v 1 * x1) * φ ![x0, x1]) =
          χ (-(u 1 * v 1)) * ∑ y1 : ZMod 5,
            star (ψ ![x0 + u 0, y1 - v 1]) * χ (v 0 * x0 + u 1 * y1) * ψ ![x0, y1] := by
        have hstep (x1 : ZMod 5) :
            star (φ ![x0 + u 0, x1 + u 1]) * χ (v 0 * x0 + v 1 * x1) * φ ![x0, x1] =
            (1 / 5 : ℂ) * ∑ y1 : ZMod 5, ∑ z1 : ZMod 5,
              (star (ψ ![x0 + u 0, z1]) * ψ ![x0, y1] * χ (v 0 * x0 + u 1 * z1)) *
                χ ((z1 + v 1 - y1) * x1) := by
          simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul, star_inv₀, hstar_s5,
            star_sum, star_chi, neg_neg]
          calc
            (∑ z1 : ZMod 5, star (ψ ![x0 + u 0, z1]) * χ ((x1 + u 1) * z1)) * s5⁻¹ *
                χ (v 0 * x0 + v 1 * x1) *
                (s5⁻¹ * ∑ y1 : ZMod 5, χ (-(x1 * y1)) * ψ ![x0, y1])
                = (s5⁻¹ * s5⁻¹) *
                  ((∑ z1 : ZMod 5, star (ψ ![x0 + u 0, z1]) * χ ((x1 + u 1) * z1)) *
                    (∑ y1 : ZMod 5, χ (-(x1 * y1)) * ψ ![x0, y1]) *
                    χ (v 0 * x0 + v 1 * x1)) := by ring
            _ = (1 / 5 : ℂ) * ∑ y1 : ZMod 5, ∑ z1 : ZMod 5,
                  (star (ψ ![x0 + u 0, z1]) * ψ ![x0, y1] * χ (v 0 * x0 + u 1 * z1)) *
                    χ ((z1 + v 1 - y1) * x1) := by
                rw [hs5_inv_sq]; congr 1
                rw [mul_comm (∑ z1, _), sum_mul, sum_mul]
                refine sum_congr rfl fun y1 _ => ?_
                rw [mul_sum, sum_mul]
                refine sum_congr rfl fun z1 _ => ?_
                have hph : (x1 + u 1) * z1 + -(x1 * y1) + (v 0 * x0 + v 1 * x1) =
                    (v 0 * x0 + u 1 * z1) + (z1 + v 1 - y1) * x1 := by ring
                have hchi : χ ((x1 + u 1) * z1) * χ (-(x1 * y1)) * χ (v 0 * x0 + v 1 * x1) =
                    χ (v 0 * x0 + u 1 * z1) * χ ((z1 + v 1 - y1) * x1) := by
                  rw [← chi_add, ← chi_add, ← chi_add, hph]
                calc
                  χ (-(x1 * y1)) * ψ ![x0, y1] *
                      (star (ψ ![x0 + u 0, z1]) * χ ((x1 + u 1) * z1)) *
                      χ (v 0 * x0 + v 1 * x1)
                      = (χ ((x1 + u 1) * z1) * χ (-(x1 * y1)) * χ (v 0 * x0 + v 1 * x1)) *
                          (star (ψ ![x0 + u 0, z1]) * ψ ![x0, y1]) := by ring
                  _ = _ := by rw [hchi]; ring
        simp_rw [hstep, ← mul_sum]
        rw [sum_comm]
        have hy1 (y1 : ZMod 5) :
            (∑ x1 : ZMod 5, ∑ z1 : ZMod 5,
              (star (ψ ![x0 + u 0, z1]) * ψ ![x0, y1] * χ (v 0 * x0 + u 1 * z1)) *
                χ ((z1 + v 1 - y1) * x1)) =
            5 * (star (ψ ![x0 + u 0, y1 - v 1]) * ψ ![x0, y1] *
              χ (v 0 * x0 + u 1 * (y1 - v 1))) := by
          rw [sum_comm]
          simp_rw [← mul_sum, sum_chi_zmod]
          have heq (z1 : ZMod 5) : z1 + v 1 - y1 = 0 ↔ z1 = y1 - v 1 := by
            constructor
            · intro h; linear_combination h
            · intro h; subst h; ring
          simp_rw [heq, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
          ring
        simp_rw [hy1, ← mul_sum]
        rw [← mul_assoc]
        norm_num
        rw [mul_sum]
        refine sum_congr rfl fun y1 _ => ?_
        have hph : v 0 * x0 + u 1 * (y1 - v 1) = -(u 1 * v 1) + (v 0 * x0 + u 1 * y1) := by ring
        rw [hph, chi_add]
        ring
      simp_rw [hx0, ← mul_sum]
      congr 1
      rw [← Fintype.sum_prod_type (f := fun p : ZMod 5 × ZMod 5 =>
        star (ψ ![p.1 + u 0, p.2 - v 1]) * χ (v 0 * p.1 + u 1 * p.2) * ψ ![p.1, p.2])]
      exact (Fintype.sum_equiv f2Equiv _ _ fun x => by
        have hadd : x + ![u 0, -v 1] = ![x 0 + u 0, x 1 - v 1] := by
          funext i; fin_cases i <;> simp [sub_eq_add_neg]
        have hdot : dot ![v 0, u 1] x = v 0 * x 0 + u 1 * x 1 := by simp [dot, Fin.sum_univ_two]
        change star (ψ (x + ![u 0, -v 1])) * χ (dot ![v 0, u 1] x) * ψ x =
          star (ψ ![x 0 + u 0, x 1 - v 1]) * χ (v 0 * x 0 + u 1 * x 1) * ψ ![x 0, x 1]
        rw [hadd, hdot, f2_eta x]).symm
    rw [hsum, norm_mul, norm_chi, one_mul]

def pft0Equiv : F4 ≃ F4 := (swapEquiv.trans pft1Equiv).trans swapEquiv

theorem realizes_pft0 (ψ : F2 → ℂ) (hn : IsNormalized ψ) : Realizes ψ pft0Equiv :=
  ((realizes_swap ψ hn).comp (fun φ hφ => realizes_pft1 φ hφ)).comp
    (fun φ hφ => realizes_swap φ hφ)

def shearLin0Equiv (c : ZMod 5) : F4 ≃ F4 :=
  (swapEquiv.trans (shearLinEquiv c)).trans swapEquiv

theorem realizes_shear_lin0 (ψ : F2 → ℂ) (hn : IsNormalized ψ) (c : ZMod 5) :
    Realizes ψ (shearLin0Equiv c) :=
  ((realizes_swap ψ hn).comp (fun φ hφ => realizes_shear_lin φ hφ c)).comp
    (fun φ hφ => realizes_swap φ hφ)

/-! ### 3. Constructive transitivity on all 325 bipartitions and all 156 Lagrangians -/

def sympSpan (a b : F4) : Finset F4 :=
  univ.image fun p : ZMod 5 × ZMod 5 => p.1 • a + p.2 • b

def sympOrth (a b : F4) : Finset F4 :=
  univ.filter fun z : F4 => symp a z = 0 ∧ symp b z = 0

private lemma lin_indep_of_symp_ne {a b : F4} (h : symp a b ≠ 0) :
    a ≠ 0 ∧ ∀ t : ZMod 5, b ≠ t • a := by
  refine ⟨fun ha => h (by subst ha; simp [symp, dot]), fun t hb => h ?_⟩
  subst hb; rw [symp_smul_right, symp_self, mul_zero]

private lemma smul_pair_inj {a b : F4} (ha : a ≠ 0) (hind : ∀ t : ZMod 5, b ≠ t • a) :
    Function.Injective (fun p : ZMod 5 × ZMod 5 => p.1 • a + p.2 • b) := by
  intro p q hpq
  have hd : (p.1 - q.1) • a + (p.2 - q.2) • b = 0 := by
    ext i
    · have := congrFun (congrArg Prod.fst hpq) i
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Prod.fst_zero, Pi.zero_apply] at this ⊢
      linear_combination this
    · have := congrFun (congrArg Prod.snd hpq) i
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Prod.snd_zero, Pi.zero_apply] at this ⊢
      linear_combination this
  by_cases h2 : p.2 - q.2 = 0
  · rw [h2, zero_smul, add_zero] at hd
    have h1 : p.1 - q.1 = 0 := by
      by_contra h1
      have := congrArg (fun z : F4 => (p.1 - q.1)⁻¹ • z) hd
      simp only [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at this
      exact ha this
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  · exfalso
    apply hind (-(p.1 - q.1) * (p.2 - q.2)⁻¹)
    ext i
    · have := congrFun (congrArg Prod.fst hd) i
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Prod.fst_zero, Pi.zero_apply] at this ⊢
      apply mul_left_cancel₀ h2
      linear_combination this + (p.1 - q.1) * a.1 i * mul_inv_cancel₀ h2
    · have := congrFun (congrArg Prod.snd hd) i
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Prod.snd_zero, Pi.zero_apply] at this ⊢
      apply mul_left_cancel₀ h2
      linear_combination this + (p.1 - q.1) * a.2 i * mul_inv_cancel₀ h2

lemma sympSpan_card {a b : F4} (ha : a ≠ 0) (hind : ∀ t : ZMod 5, b ≠ t • a) :
    (sympSpan a b).card = 25 := by
  unfold sympSpan
  rw [card_image_of_injective _ (smul_pair_inj ha hind), card_univ]
  simp [ZMod.card]

private lemma mem_sympSpan_iff {a b x : F4} :
    x ∈ sympSpan a b ↔ ∃ i j : ZMod 5, i • a + j • b = x := by
  simp [sympSpan]

private def CanTransform (a b : F4) (P : F4 → F4 → Prop) : Prop :=
  ∃ g : F4 ≃ F4, (∀ ψ, IsNormalized ψ → Realizes ψ g) ∧ P (g.symm a) (g.symm b)

private lemma ct_refl {a b : F4} {P : F4 → F4 → Prop} (h : P a b) : CanTransform a b P :=
  ⟨Equiv.refl F4, fun ψ hn => Realizes.refl ψ hn, h⟩

private lemma ct_step {h : F4 ≃ F4} (hh : ∀ ψ, IsNormalized ψ → Realizes ψ h)
    {a b : F4} {P : F4 → F4 → Prop} (hnext : CanTransform (h.symm a) (h.symm b) P) :
    CanTransform a b P := by
  obtain ⟨k, hk, hp⟩ := hnext
  exact ⟨k.trans h, fun ψ hn => (hh ψ hn).comp hk, hp⟩

private lemma symp_eq_of_ct {g : F4 ≃ F4} (hg : ∀ ψ, IsNormalized ψ → Realizes ψ g) (x y : F4) :
    symp (g.symm x) (g.symm y) = symp x y := by
  let δ : F2 → ℂ := fun z => if z = 0 then 1 else 0
  have hδ : IsNormalized δ := by
    unfold IsNormalized
    simp [δ, apply_ite norm]
  have hpres := (hg δ hδ).1 (g.symm x) (g.symm y)
  simpa only [g.apply_symm_apply] using hpres.symm

private lemma ct_move_a_to_e0_clean (a b : F4) (ha : a ≠ 0) :
    CanTransform a b (fun a' _ => a'.1 0 ≠ 0 ∧ a'.1 1 = 0 ∧ a'.2 0 = 0 ∧ a'.2 1 = 0) := by
  have hne_symm {g : F4 ≃ F4} {x : F4} (hx : x ≠ 0) (ha' : ∀ y z, g (y + z) = g y + g z) :
      g.symm x ≠ 0 := by
    intro h0; apply hx
    have := congrArg g h0
    rw [g.apply_symm_apply, add_map_zero ha'] at this
    exact this
  have hadd_of {g : F4 ≃ F4} (hg : ∀ ψ, IsNormalized ψ → Realizes ψ g) :
      ∀ y z, g (y + z) = g y + g z := by
    let δ : F2 → ℂ := fun z => if z = 0 then 1 else 0
    exact (hg δ (by unfold IsNormalized; simp [δ, apply_ite norm])).2.1
  have step5 (a b : F4) (ha0 : a.1 0 ≠ 0) (ha1 : a.1 1 = 0) :
      CanTransform a b (fun a' _ => a'.1 0 ≠ 0 ∧ a'.1 1 = 0 ∧ a'.2 0 = 0 ∧ a'.2 1 = 0) := by
    let A := a.2 0 * (a.1 0)⁻¹
    let B := a.2 1 * (a.1 0)⁻¹
    refine ct_step (fun ψ hn => realizes_quad_shear ψ hn A B 0) (ct_refl ?_)
    refine ⟨ha0, ha1, ?_, ?_⟩
    · simp only [quadShearEquiv, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, ha1, mul_zero,
        add_zero, A]
      rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one, sub_self]
    · simp only [quadShearEquiv, Equiv.coe_fn_symm_mk, Matrix.cons_val_one, Matrix.cons_val_zero,
        ha1, mul_zero, zero_mul, add_zero, B]
      rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one, sub_self]
  have step4 (a b : F4) (ha0 : a.1 0 ≠ 0) :
      CanTransform a b (fun a' _ => a'.1 0 ≠ 0 ∧ a'.1 1 = 0 ∧ a'.2 0 = 0 ∧ a'.2 1 = 0) := by
    let c := a.1 1 * (a.1 0)⁻¹
    refine ct_step (fun ψ hn => realizes_shear_lin0 ψ hn c) ?_
    have h0 : ((shearLin0Equiv c).symm a).1 0 = a.1 0 := by
      simp [shearLin0Equiv, shearLinEquiv, swapEquiv]
    have h1 : ((shearLin0Equiv c).symm a).1 1 = 0 := by
      simp only [shearLin0Equiv, shearLinEquiv, swapEquiv, Equiv.symm_trans_apply,
        Equiv.coe_fn_symm_mk, Matrix.cons_val_zero, Matrix.cons_val_one, c]
      rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one, sub_self]
    exact step5 _ _ (h0.symm ▸ ha0) h1
  have step3 (a b : F4) (hne : a.1 0 ≠ 0 ∨ a.1 1 ≠ 0) :
      CanTransform a b (fun a' _ => a'.1 0 ≠ 0 ∧ a'.1 1 = 0 ∧ a'.2 0 = 0 ∧ a'.2 1 = 0) := by
    rcases hne with h0 | h1
    · exact step4 a b h0
    · refine ct_step (fun ψ hn => realizes_swap ψ hn) ?_
      exact step4 _ _ (by simpa [swapEquiv] using h1)
  have step2 (a b : F4) (h0 : a.1 0 ≠ 0 ∨ a.2 0 = 0) (hne : a ≠ 0) :
      CanTransform a b (fun a' _ => a'.1 0 ≠ 0 ∧ a'.1 1 = 0 ∧ a'.2 0 = 0 ∧ a'.2 1 = 0) := by
    by_cases ha0 : a.1 0 ≠ 0
    · exact step3 a b (Or.inl ha0)
    · push Not at ha0
      have hv0 : a.2 0 = 0 := h0.resolve_left (not_not.mpr ha0)
      have h1ne : a.1 1 ≠ 0 ∨ a.2 1 ≠ 0 := by
        by_contra hc; push Not at hc
        apply hne
        ext i <;> fin_cases i
        · exact ha0
        · exact hc.1
        · exact hv0
        · exact hc.2
      rcases h1ne with ha1 | hv1
      · exact step3 a b (Or.inr ha1)
      · refine ct_step (fun ψ hn => realizes_pft1 ψ hn) ?_
        exact step3 _ _ (Or.inr (by simpa [pft1Equiv] using hv1))
  by_cases h1 : a.1 0 = 0 ∧ a.2 0 ≠ 0
  · refine ct_step (fun ψ hn => realizes_pft0 ψ hn) ?_
    exact step2 _ _ (Or.inl (by simp [pft0Equiv, swapEquiv, pft1Equiv, h1.2]))
      (hne_symm ha (hadd_of fun ψ hn => realizes_pft0 ψ hn))
  · have h0 : a.1 0 ≠ 0 ∨ a.2 0 = 0 := by
      by_cases ha0 : a.1 0 = 0
      · exact Or.inr (not_not.mp fun hv0 => h1 ⟨ha0, hv0⟩)
      · exact Or.inl ha0
    exact step2 a b h0 ha

private lemma span_V1_of_symp {g : F4 ≃ F4} (hs : ∀ x y, symp (g x) (g y) = symp x y)
    (ha : ∀ x y, g (x + y) = g x + g y)
    {a b : F4} (h : symp a b ≠ 0)
    (ha1 : (g.symm a).1 1 = 0) (ha2 : (g.symm a).2 1 = 0)
    (hb1 : (g.symm b).1 1 = 0) (hb2 : (g.symm b).2 1 = 0) :
    (∀ x, x ∈ sympSpan a b ↔ (g.symm x).1 1 = 0 ∧ (g.symm x).2 1 = 0) ∧
    (∀ z, z ∈ sympOrth a b ↔ (g.symm z).1 0 = 0 ∧ (g.symm z).2 0 = 0) := by
  let ga := g.symm a
  let gb := g.symm b
  have hdet : ga.1 0 * gb.2 0 - ga.2 0 * gb.1 0 ≠ 0 := by
    have hsp : symp ga gb = symp a b := by
      simpa only [ga, gb, g.apply_symm_apply] using (hs ga gb).symm
    rw [show symp ga gb = ga.1 0 * gb.2 0 - ga.2 0 * gb.1 0 by
      simp [symp, dot, Fin.sum_univ_two, ga, gb, ha1, ha2, hb1, hb2]] at hsp
    exact hsp.symm ▸ h
  have hadd_s := add_map_symm ha
  have hsmul_s (t : ZMod 5) (x : F4) : g.symm (t • x) = t • g.symm x := add_map_smul hadd_s t x
  constructor
  · intro x
    constructor
    · intro hx
      obtain ⟨i, j, rfl⟩ := mem_sympSpan_iff.mp hx
      rw [hadd_s, hsmul_s, hsmul_s]
      exact ⟨by simp [ha1, hb1], by simp [ha2, hb2]⟩
    · rintro ⟨hx1, hx2⟩
      let gx := g.symm x
      let Δ := ga.1 0 * gb.2 0 - ga.2 0 * gb.1 0
      let i := (gx.1 0 * gb.2 0 - gx.2 0 * gb.1 0) * Δ⁻¹
      let j := (ga.1 0 * gx.2 0 - ga.2 0 * gx.1 0) * Δ⁻¹
      refine mem_sympSpan_iff.mpr ⟨i, j, ?_⟩
      apply g.symm.injective
      rw [hadd_s, hsmul_s, hsmul_s]
      ext k <;> fin_cases k
      · show i * ga.1 0 + j * gb.1 0 = gx.1 0
        apply mul_right_cancel₀ hdet
        calc
          (i * ga.1 0 + j * gb.1 0) * Δ
              = (gx.1 0 * gb.2 0 - gx.2 0 * gb.1 0) * ga.1 0 * (Δ⁻¹ * Δ) +
                (ga.1 0 * gx.2 0 - ga.2 0 * gx.1 0) * gb.1 0 * (Δ⁻¹ * Δ) := by ring
          _ = gx.1 0 * Δ := by rw [inv_mul_cancel₀ hdet]; ring
      · show i * ga.1 1 + j * gb.1 1 = gx.1 1
        simp [ga, gb, ha1, hb1, gx, hx1]
      · show i * ga.2 0 + j * gb.2 0 = gx.2 0
        apply mul_right_cancel₀ hdet
        calc
          (i * ga.2 0 + j * gb.2 0) * Δ
              = (gx.1 0 * gb.2 0 - gx.2 0 * gb.1 0) * ga.2 0 * (Δ⁻¹ * Δ) +
                (ga.1 0 * gx.2 0 - ga.2 0 * gx.1 0) * gb.2 0 * (Δ⁻¹ * Δ) := by ring
          _ = gx.2 0 * Δ := by rw [inv_mul_cancel₀ hdet]; ring
      · show i * ga.2 1 + j * gb.2 1 = gx.2 1
        simp [ga, gb, ha2, hb2, gx, hx2]
  · intro z
    let gz := g.symm z
    have hsa : symp a z = ga.1 0 * gz.2 0 - ga.2 0 * gz.1 0 := by
      have htmp : symp ga gz = symp a z := by
        simpa only [ga, gz, g.apply_symm_apply] using (hs ga gz).symm
      rw [← htmp]; simp [symp, dot, Fin.sum_univ_two, ga, ha1, ha2]
    have hsb : symp b z = gb.1 0 * gz.2 0 - gb.2 0 * gz.1 0 := by
      have htmp : symp gb gz = symp b z := by
        simpa only [gb, gz, g.apply_symm_apply] using (hs gb gz).symm
      rw [← htmp]; simp [symp, dot, Fin.sum_univ_two, gb, hb1, hb2]
    simp only [sympOrth, mem_filter, mem_univ, true_and, hsa, hsb]
    constructor
    · rintro ⟨e1, e2⟩
      constructor
      · apply mul_left_cancel₀ hdet
        change (ga.1 0 * gb.2 0 - ga.2 0 * gb.1 0) * gz.1 0 = _
        linear_combination gb.1 0 * e1 - ga.1 0 * e2
      · apply mul_left_cancel₀ hdet
        change (ga.1 0 * gb.2 0 - ga.2 0 * gb.1 0) * gz.2 0 = _
        linear_combination gb.2 0 * e1 - ga.2 0 * e2
    · rintro ⟨h0, h1⟩
      exact ⟨by simp [gz, h0, h1], by simp [gz, h0, h1]⟩

theorem exists_realizes_symp_pair (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (a b : F4) (h : symp a b ≠ 0) :
    ∃ g : F4 ≃ F4, Realizes ψ g ∧
      (∀ x, x ∈ sympSpan a b ↔ (g.symm x).1 1 = 0 ∧ (g.symm x).2 1 = 0) ∧
      (∀ z, z ∈ sympOrth a b ↔ (g.symm z).1 0 = 0 ∧ (g.symm z).2 0 = 0) := by
  have ha_ne : a ≠ 0 := (lin_indep_of_symp_ne h).1
  obtain ⟨g₁, hg₁, ha0, ha1, ha20, ha21⟩ := ct_move_a_to_e0_clean a b ha_ne
  let a₁ := g₁.symm a
  let b₁ := g₁.symm b
  have hs₁ : symp a₁ b₁ ≠ 0 := by rw [symp_eq_of_ct hg₁ a b]; exact h
  have hb20 : b₁.2 0 ≠ 0 := by
    intro h0; apply hs₁
    simp [symp, dot, Fin.sum_univ_two, a₁, b₁, ha1, ha20, ha21, h0]
  have step6 : CanTransform a₁ b₁ (fun a' b' => a'.1 1 = 0 ∧ a'.2 1 = 0 ∧
      b'.1 1 = 0 ∧ b'.2 1 = 0) := by
    let c1 := -b₁.2 1 * (b₁.2 0)⁻¹
    refine ct_step (fun ψ hn => realizes_shear_lin ψ hn c1) ?_
    let a₂ := (shearLinEquiv c1).symm a₁
    let b₂ := (shearLinEquiv c1).symm b₁
    have ha2_1 : a₂.1 1 = 0 := ha1
    have ha2_2 : a₂.2 1 = 0 := by simp [a₂, a₁, shearLinEquiv, ha20, ha21]
    have hb2_0 : b₂.2 0 ≠ 0 := hb20
    have hb2_1 : b₂.2 1 = 0 := by
      have hc1 : c1 * b₁.2 0 = -b₁.2 1 := by
        dsimp only [c1]; rw [mul_assoc, inv_mul_cancel₀ hb20, mul_one]
      change b₁.2 1 + c1 * b₁.2 0 = 0
      rw [hc1]; ring
    refine ct_step (fun ψ hn => realizes_pft1 ψ hn) ?_
    let a₃ := pft1Equiv.symm a₂
    let b₃ := pft1Equiv.symm b₂
    have ha3_1 : a₃.1 1 = 0 := by simp [a₃, pft1Equiv, ha2_2]
    have ha3_2 : a₃.2 1 = 0 := by simp [a₃, pft1Equiv, ha2_1]
    have hb3_1 : b₃.1 1 = 0 := by simp [b₃, pft1Equiv, hb2_1]
    have hb3_0 : b₃.2 0 ≠ 0 := hb2_0
    let c2 := -b₃.2 1 * (b₃.2 0)⁻¹
    refine ct_step (fun ψ hn => realizes_shear_lin ψ hn c2) (ct_refl ?_)
    have ha3_20 : a₃.2 0 = 0 := by simp [a₃, a₂, a₁, pft1Equiv, shearLinEquiv, ha20]
    refine ⟨ha3_1, by change a₃.2 1 + c2 * a₃.2 0 = 0; simp [ha3_20, ha3_2], hb3_1, ?_⟩
    have hc2 : c2 * b₃.2 0 = -b₃.2 1 := by
      dsimp only [c2]; rw [mul_assoc, inv_mul_cancel₀ hb3_0, mul_one]
    change b₃.2 1 + c2 * b₃.2 0 = 0
    rw [hc2]; ring
  obtain ⟨g₂, hg₂, hf1, hf2, hf3, hf4⟩ := step6
  let g := g₂.trans g₁
  have hr : Realizes ψ g := (hg₁ ψ hn).comp hg₂
  exact ⟨g, hr, span_V1_of_symp hr.1 hr.2.1 h hf1 hf2 hf3 hf4⟩

private lemma symp_pair_images' {g : F4 ≃ F4} (ha : ∀ x y, g (x + y) = g x + g y)
    {a b : F4}
    (h1 : ∀ x, x ∈ sympSpan a b ↔ (g.symm x).1 1 = 0 ∧ (g.symm x).2 1 = 0)
    (h2 : ∀ z, z ∈ sympOrth a b ↔ (g.symm z).1 0 = 0 ∧ (g.symm z).2 0 = 0) :
    ((sympSpan a b).erase 0 = S2.image fun q => g (![q.1, 0], ![q.2, 0])) ∧
    ((sympOrth a b).erase 0 = S2.image fun c => g (![0, c.1], ![0, c.2])) := by
  have hg0 : g 0 = 0 := add_map_zero ha
  have hgs0 : g.symm 0 = 0 := by conv_lhs => rw [← hg0]; exact g.symm_apply_apply 0
  constructor
  · ext x
    simp only [mem_erase, ne_eq, mem_image, S2, mem_univ, and_true, h1]
    constructor
    · rintro ⟨hx0, hx1, hx2⟩
      refine ⟨((g.symm x).1 0, (g.symm x).2 0), ?_, ?_⟩
      · intro hq
        apply hx0
        have : g.symm x = 0 := by
          ext i <;> fin_cases i
          · exact congrArg Prod.fst hq
          · exact hx1
          · exact congrArg Prod.snd hq
          · exact hx2
        rw [← g.apply_symm_apply x, this, hg0]
      · convert g.apply_symm_apply x using 2
        ext i <;> fin_cases i <;> simp [hx1, hx2]
    · rintro ⟨q, hq, rfl⟩
      refine ⟨fun e => hq ?_, by simp, by simp⟩
      have := congrArg g.symm e
      rw [g.symm_apply_apply, hgs0] at this
      exact Prod.ext (congrFun (congrArg Prod.fst this) 0) (congrFun (congrArg Prod.snd this) 0)
  · ext z
    simp only [mem_erase, ne_eq, mem_image, S2, mem_univ, and_true, h2]
    constructor
    · rintro ⟨hz0, hz1, hz2⟩
      refine ⟨((g.symm z).1 1, (g.symm z).2 1), ?_, ?_⟩
      · intro hq
        apply hz0
        have : g.symm z = 0 := by
          ext i <;> fin_cases i
          · exact hz1
          · exact congrArg Prod.fst hq
          · exact hz2
          · exact congrArg Prod.snd hq
        rw [← g.apply_symm_apply z, this, hg0]
      · convert g.apply_symm_apply z using 2
        ext i <;> fin_cases i <;> simp [hz1, hz2]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun e => hc ?_, by simp, by simp⟩
      have := congrArg g.symm e
      rw [g.symm_apply_apply, hgs0] at this
      exact Prod.ext (congrFun (congrArg Prod.fst this) 1) (congrFun (congrArg Prod.snd this) 1)

private lemma inj_imgA (g : F4 ≃ F4) :
    Function.Injective (fun q : ZMod 5 × ZMod 5 => g (![q.1, 0], ![q.2, 0])) := fun p q hpq => by
  have := g.injective hpq
  exact Prod.ext (congrFun (congrArg Prod.fst this) 0) (congrFun (congrArg Prod.snd this) 0)

private lemma inj_imgB (g : F4 ≃ F4) :
    Function.Injective (fun c : ZMod 5 × ZMod 5 => g (![0, c.1], ![0, c.2])) := fun p q hpq => by
  have := g.injective hpq
  exact Prod.ext (congrFun (congrArg Prod.fst this) 1) (congrFun (congrArg Prod.snd this) 1)

theorem sympOrth_card {a b : F4} (h : symp a b ≠ 0) : (sympOrth a b).card = 25 := by
  let δ : F2 → ℂ := fun z => if z = 0 then 1 else 0
  have hδ : IsNormalized δ := by unfold IsNormalized; simp [δ, apply_ite norm]
  obtain ⟨g, ⟨_, ha, _⟩, _, h2⟩ := exists_realizes_symp_pair δ hδ a b h
  have hfull : sympOrth a b = univ.image fun c : ZMod 5 × ZMod 5 => g (![0, c.1], ![0, c.2]) := by
    ext z
    simp only [mem_image, mem_univ, true_and, h2]
    constructor
    · rintro ⟨hz1, hz2⟩
      refine ⟨((g.symm z).1 1, (g.symm z).2 1), ?_⟩
      convert g.apply_symm_apply z using 2
      ext i <;> fin_cases i <;> simp [hz1, hz2]
    · rintro ⟨c, rfl⟩; simp
  rw [hfull, card_image_of_injective _ (inj_imgB g), card_univ]
  simp [ZMod.card]

theorem sum_sympSpan_eq_sum_sympOrth (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (a b : F4) (h : symp a b ≠ 0) :
    ∑ x ∈ sympSpan a b, weylPow ψ x = ∑ z ∈ sympOrth a b, weylPow ψ z := by
  obtain ⟨g, ⟨_, ha, φ, _, hw⟩, h1, h2⟩ := exists_realizes_symp_pair ψ hn a b h
  have hA : sympSpan a b = univ.image fun q : ZMod 5 × ZMod 5 => g (![q.1, 0], ![q.2, 0]) := by
    ext x; simp only [mem_image, mem_univ, true_and, h1]
    exact ⟨fun ⟨hx1, hx2⟩ => ⟨((g.symm x).1 0, (g.symm x).2 0), by
      convert g.apply_symm_apply x using 2; ext i <;> fin_cases i <;> simp [hx1, hx2]⟩,
      fun ⟨q, hq⟩ => by subst hq; simp⟩
  have hB : sympOrth a b = univ.image fun c : ZMod 5 × ZMod 5 => g (![0, c.1], ![0, c.2]) := by
    ext z; simp only [mem_image, mem_univ, true_and, h2]
    exact ⟨fun ⟨hz1, hz2⟩ => ⟨((g.symm z).1 1, (g.symm z).2 1), by
      convert g.apply_symm_apply z using 2; ext i <;> fin_cases i <;> simp [hz1, hz2]⟩,
      fun ⟨c, hc⟩ => by subst hc; simp⟩
  rw [hA, hB, sum_image (fun x _ y _ e => inj_imgA g e), sum_image (fun x _ y _ e => inj_imgB g e)]
  simp_rw [← hw]
  rw [sideA_eq_cutPurity, sideB_eq_cutPurity]

theorem bipartition_fourier_lower_symp (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (a b : F4) (h : symp a b ≠ 0) :
    1 + (∑ x ∈ (sympSpan a b).erase 0, weylPow ψ x ^ 2) +
      (∑ z ∈ (sympOrth a b).erase 0, weylPow ψ z ^ 2) +
      (1 / 24 : ℝ) * ∑ x ∈ (sympSpan a b).erase 0,
        (∑ z ∈ (sympOrth a b).erase 0, weylPow ψ (x + z)) ^ 2 ≤ 25 * purity ψ := by
  obtain ⟨g, ⟨_, ha, φ, hnφ, hw⟩, h1, h2⟩ := exists_realizes_symp_pair ψ hn a b h
  obtain ⟨hP1, hP2⟩ := symp_pair_images' ha h1 h2
  have hb := bipartition_fourier_lower φ hnφ
  rw [Realizes.purity_eq hw] at hb
  rw [hP1, hP2]
  rw [sum_image (fun x _ y _ e => inj_imgA g e),
      sum_image (fun x _ y _ e => inj_imgB g e),
      sum_image (fun x _ y _ e => inj_imgA g e)]
  have h1' : (∑ q ∈ S2, weylPow ψ (g (![q.1, 0], ![q.2, 0])) ^ 2) = ∑ q ∈ S2, pA φ q ^ 2 :=
    sum_congr rfl fun q _ => by rw [← hw]; rfl
  have h2' : (∑ c ∈ S2, weylPow ψ (g (![0, c.1], ![0, c.2])) ^ 2) = ∑ c ∈ S2, pB φ c ^ 2 :=
    sum_congr rfl fun c _ => by rw [← hw]; rfl
  have h3' : (∑ q ∈ S2,
      (∑ z ∈ S2.image fun c => g (![0, c.1], ![0, c.2]),
        weylPow ψ (g (![q.1, 0], ![q.2, 0]) + z)) ^ 2) =
      ∑ q ∈ S2, (fA φ q - pA φ q) ^ 2 := by
    refine sum_congr rfl fun q _ => ?_
    refine congrArg (· ^ 2) ?_
    rw [sum_image (fun x _ y _ e => inj_imgB g e)]
    have heq : (∑ c ∈ S2, weylPow ψ (g (![q.1, 0], ![q.2, 0]) + g (![0, c.1], ![0, c.2]))) =
        ∑ c ∈ S2, weylPow φ (![q.1, c.1], ![q.2, c.2]) :=
      sum_congr rfl fun c _ => by
        rw [← ha, ← hw]
        congr 1; ext i <;> fin_cases i <;> simp
    rw [heq]
    unfold fA pA
    exact sum_erase_eq_sub (mem_univ (0 : ZMod 5 × ZMod 5))
  rw [h1', h2', h3']
  exact hb

theorem bipartition_fourier_lower_symp_orth (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (a b : F4) (h : symp a b ≠ 0) :
    1 + (∑ x ∈ (sympSpan a b).erase 0, weylPow ψ x ^ 2) +
      (∑ z ∈ (sympOrth a b).erase 0, weylPow ψ z ^ 2) +
      (1 / 24 : ℝ) * ∑ z ∈ (sympOrth a b).erase 0,
        (∑ x ∈ (sympSpan a b).erase 0, weylPow ψ (x + z)) ^ 2 ≤ 25 * purity ψ := by
  obtain ⟨g, ⟨_, ha, φ, hnφ, hw⟩, h1, h2⟩ := exists_realizes_symp_pair ψ hn a b h
  obtain ⟨hP1, hP2⟩ := symp_pair_images' ha h1 h2
  have hb := bipartition_fourier_lower_B φ hnφ
  rw [Realizes.purity_eq hw] at hb
  rw [hP1, hP2]
  rw [sum_image (fun x _ y _ e => inj_imgA g e),
      sum_image (fun x _ y _ e => inj_imgB g e),
      sum_image (fun x _ y _ e => inj_imgB g e)]
  have h1' : (∑ q ∈ S2, weylPow ψ (g (![q.1, 0], ![q.2, 0])) ^ 2) = ∑ q ∈ S2, pA φ q ^ 2 :=
    sum_congr rfl fun q _ => by rw [← hw]; rfl
  have h2' : (∑ c ∈ S2, weylPow ψ (g (![0, c.1], ![0, c.2])) ^ 2) = ∑ c ∈ S2, pB φ c ^ 2 :=
    sum_congr rfl fun c _ => by rw [← hw]; rfl
  have h3' : (∑ c ∈ S2,
      (∑ x ∈ S2.image fun q => g (![q.1, 0], ![q.2, 0]),
        weylPow ψ (x + g (![0, c.1], ![0, c.2]))) ^ 2) =
      ∑ c ∈ S2, (fB φ c - pB φ c) ^ 2 := by
    refine sum_congr rfl fun c _ => ?_
    refine congrArg (· ^ 2) ?_
    rw [sum_image (fun x _ y _ e => inj_imgA g e)]
    have heq : (∑ q ∈ S2, weylPow ψ (g (![q.1, 0], ![q.2, 0]) + g (![0, c.1], ![0, c.2]))) =
        ∑ q ∈ S2, weylPow φ (![q.1, c.1], ![q.2, c.2]) :=
      sum_congr rfl fun q _ => by
        rw [← ha, ← hw]
        congr 1; ext i <;> fin_cases i <;> simp
    rw [heq]
    unfold fB pB
    exact sum_erase_eq_sub (mem_univ (0 : ZMod 5 × ZMod 5))
  rw [h1', h2', h3']
  exact hb

theorem bipartition_window_symp (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (a b : F4) (h : symp a b ≠ 0) (hbad : purity ψ < 49 / 625) :
    (∑ x ∈ sympSpan a b, weylPow ψ x - 25 / 13) ^ 2 < 1728 / 4225 := by
  obtain ⟨g, ⟨_, ha, φ, hnφ, hw⟩, h1, _⟩ := exists_realizes_symp_pair ψ hn a b h
  have hA : sympSpan a b = univ.image fun q : ZMod 5 × ZMod 5 => g (![q.1, 0], ![q.2, 0]) := by
    ext x; simp only [mem_image, mem_univ, true_and, h1]
    exact ⟨fun ⟨hx1, hx2⟩ => ⟨((g.symm x).1 0, (g.symm x).2 0), by
      convert g.apply_symm_apply x using 2; ext i <;> fin_cases i <;> simp [hx1, hx2]⟩,
      fun ⟨q, hq⟩ => by subst hq; simp⟩
  have hsum : ∑ x ∈ sympSpan a b, weylPow ψ x = 5 * cutPurity φ := by
    rw [hA, sum_image (fun x _ y _ e => inj_imgA g e)]
    simp_rw [← hw]
    exact sideA_eq_cutPurity φ
  rw [hsum]
  exact bipartition_window φ hnφ (by rw [Realizes.purity_eq hw]; exact hbad)

/-! ### Lagrangian transitivity and the 156 Lagrangians double-count -/

theorem exists_realizes_lagrangian (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (a b : F4) (hiso : symp a b = 0) (ha : a ≠ 0) (hind : ∀ t : ZMod 5, b ≠ t • a) :
    ∃ g : F4 ≃ F4, Realizes ψ g ∧ (∀ x, x ∈ sympSpan a b ↔ (g.symm x).1 = 0) := by
  obtain ⟨g₁, hg₁, ha0, ha1, ha20, ha21⟩ := ct_move_a_to_e0_clean a b ha
  let a₁ := g₁.symm a
  let b₁ := g₁.symm b
  have hiso₁ : symp a₁ b₁ = 0 := by rw [symp_eq_of_ct hg₁ a b]; exact hiso
  have hb20 : b₁.2 0 = 0 := by
    have : a₁.1 0 * b₁.2 0 = 0 := by
      simpa [symp, dot, Fin.sum_univ_two, a₁, ha1, ha20, ha21] using hiso₁
    exact (mul_eq_zero.mp this).resolve_left ha0
  have hb_ne : b₁.1 1 ≠ 0 ∨ b₁.2 1 ≠ 0 := by
    by_contra hc; push Not at hc
    apply hind (b₁.1 0 * (a₁.1 0)⁻¹)
    apply g₁.symm.injective
    have hadd_s := add_map_symm (hg₁ ψ hn).2.1
    rw [add_map_smul hadd_s]
    ext i <;> fin_cases i
    · show b₁.1 0 = b₁.1 0 * (a₁.1 0)⁻¹ * a₁.1 0
      rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
    · show b₁.1 1 = b₁.1 0 * (a₁.1 0)⁻¹ * a₁.1 1
      simp [a₁, b₁, hc.1, ha1]
    · show b₁.2 0 = b₁.1 0 * (a₁.1 0)⁻¹ * a₁.2 0
      simp [a₁, b₁, hb20, ha20]
    · show b₁.2 1 = b₁.1 0 * (a₁.1 0)⁻¹ * a₁.2 1
      simp [a₁, b₁, hc.2, ha21]
  have step_real : CanTransform a₁ b₁ (fun a' b' => a'.1 = 0 ∧ b'.1 = 0) := by
    have after_b11 (a₂ b₂ : F4) (h11 : a₂.1 1 = 0) (h20 : a₂.2 0 = 0) (h21 : a₂.2 1 = 0)
        (hb20' : b₂.2 0 = 0) (hb11' : b₂.1 1 ≠ 0) :
        CanTransform a₂ b₂ (fun a' b' => a'.1 = 0 ∧ b'.1 = 0) := by
      let D := b₂.2 1 * (b₂.1 1)⁻¹
      refine ct_step (fun ψ hn => realizes_quad_shear ψ hn 0 0 D) ?_
      let a₃ := (quadShearEquiv 0 0 D).symm a₂
      let b₃ := (quadShearEquiv 0 0 D).symm b₂
      have ha3_2 : a₃.2 = 0 := by
        funext i; fin_cases i <;> simp [a₃, quadShearEquiv, h11, h20, h21]
      have hb3_2 : b₃.2 = 0 := by
        funext i; fin_cases i
        · simp [b₃, quadShearEquiv, hb20']
        · have hD : D * b₂.1 1 = b₂.2 1 := by
            dsimp only [D]; rw [mul_assoc, inv_mul_cancel₀ hb11', mul_one]
          change b₂.2 1 - (0 * b₂.1 0 + D * b₂.1 1) = 0
          rw [zero_mul, zero_add, hD, sub_self]
      refine ct_step (fun ψ hn => realizes_pft0 ψ hn) ?_
      refine ct_step (fun ψ hn => realizes_pft1 ψ hn) (ct_refl ?_)
      constructor
      · funext i; fin_cases i
        · have h0 : a₃.2 0 = 0 := congrFun ha3_2 0
          simp [a₃, pft1Equiv, pft0Equiv, swapEquiv, h0]
        · have h1 : a₃.2 1 = 0 := congrFun ha3_2 1
          simp [a₃, pft1Equiv, pft0Equiv, swapEquiv, h1]
      · funext i; fin_cases i
        · have h0 : b₃.2 0 = 0 := congrFun hb3_2 0
          simp [b₃, pft1Equiv, pft0Equiv, swapEquiv, h0]
        · have h1 : b₃.2 1 = 0 := congrFun hb3_2 1
          simp [b₃, pft1Equiv, pft0Equiv, swapEquiv, h1]
    rcases hb_ne with hb11 | hb21
    · exact after_b11 a₁ b₁ ha1 ha20 ha21 hb20 hb11
    · refine ct_step (fun ψ hn => realizes_pft1 ψ hn) ?_
      exact after_b11 _ _
        (by simp [a₁, pft1Equiv, ha21])
        (by simp [a₁, pft1Equiv, ha20])
        (by simp [a₁, pft1Equiv, ha1])
        (by simp [b₁, pft1Equiv, hb20])
        (by simpa [b₁, pft1Equiv] using hb21)
  obtain ⟨g₂, hg₂, ha_u, hb_u⟩ := step_real
  let g := g₂.trans g₁
  have hr : Realizes ψ g := (hg₁ ψ hn).comp hg₂
  have ha_u' : (g.symm a).1 = 0 := ha_u
  have hb_u' : (g.symm b).1 = 0 := hb_u
  refine ⟨g, hr, fun x => ?_⟩
  have hadd_s := add_map_symm hr.2.1
  have hsmul_s (t : ZMod 5) (y : F4) : g.symm (t • y) = t • g.symm y := add_map_smul hadd_s t y
  let va := (g.symm a).2
  let vb := (g.symm b).2
  have hdet : va 0 * vb 1 - va 1 * vb 0 ≠ 0 := by
    intro hd
    have hva : va ≠ 0 := by
      intro h0; apply ha
      apply g.symm.injective
      rw [show g.symm 0 = 0 from add_map_zero hadd_s]
      exact Prod.ext ha_u' h0
    by_cases h0 : va 0 ≠ 0
    · apply hind (vb 0 * (va 0)⁻¹)
      apply g.symm.injective
      rw [hsmul_s]
      refine Prod.ext (by simp [ha_u', hb_u']) ?_
      funext i; fin_cases i
      · change vb 0 = vb 0 * (va 0)⁻¹ * va 0
        rw [mul_assoc, inv_mul_cancel₀ h0, mul_one]
      · change vb 1 = vb 0 * (va 0)⁻¹ * va 1
        apply mul_right_cancel₀ h0
        calc
          vb 1 * va 0 = va 0 * vb 1 := by ring
          _ = va 1 * vb 0 := sub_eq_zero.mp hd
          _ = vb 0 * (va 0)⁻¹ * va 1 * va 0 := by
            rw [mul_right_comm, mul_assoc (vb 0), inv_mul_cancel₀ h0, mul_one]; ring
    · push Not at h0
      have h1 : va 1 ≠ 0 := fun h1 => hva (by funext i; fin_cases i <;> assumption)
      apply hind (vb 1 * (va 1)⁻¹)
      apply g.symm.injective
      rw [hsmul_s]
      refine Prod.ext (by simp [ha_u', hb_u']) ?_
      funext i; fin_cases i
      · change vb 0 = vb 1 * (va 1)⁻¹ * va 0
        have : va 1 * vb 0 = 0 := by simpa [h0] using hd.symm
        simp [h0, (mul_eq_zero.mp this).resolve_left h1]
      · change vb 1 = vb 1 * (va 1)⁻¹ * va 1
        rw [mul_assoc, inv_mul_cancel₀ h1, mul_one]
  constructor
  · intro hx
    obtain ⟨i, j, rfl⟩ := mem_sympSpan_iff.mp hx
    rw [hadd_s, hsmul_s, hsmul_s]
    simp [ha_u', hb_u']
  · intro hx0
    let vx := (g.symm x).2
    let Δ := va 0 * vb 1 - va 1 * vb 0
    let i := (vx 0 * vb 1 - vx 1 * vb 0) * Δ⁻¹
    let j := (va 0 * vx 1 - va 1 * vx 0) * Δ⁻¹
    refine mem_sympSpan_iff.mpr ⟨i, j, ?_⟩
    apply g.symm.injective
    rw [hadd_s, hsmul_s, hsmul_s]
    ext k <;> fin_cases k
    · show i * (g.symm a).1 0 + j * (g.symm b).1 0 = (g.symm x).1 0
      simp [ha_u', hb_u', hx0]
    · show i * (g.symm a).1 1 + j * (g.symm b).1 1 = (g.symm x).1 1
      simp [ha_u', hb_u', hx0]
    · show i * va 0 + j * vb 0 = vx 0
      apply mul_right_cancel₀ hdet
      calc
        (i * va 0 + j * vb 0) * Δ
            = (vx 0 * vb 1 - vx 1 * vb 0) * va 0 * (Δ⁻¹ * Δ) +
              (va 0 * vx 1 - va 1 * vx 0) * vb 0 * (Δ⁻¹ * Δ) := by ring
        _ = vx 0 * Δ := by rw [inv_mul_cancel₀ hdet]; ring
    · show i * va 1 + j * vb 1 = vx 1
      apply mul_right_cancel₀ hdet
      calc
        (i * va 1 + j * vb 1) * Δ
            = (vx 0 * vb 1 - vx 1 * vb 0) * va 1 * (Δ⁻¹ * Δ) +
              (va 0 * vx 1 - va 1 * vx 0) * vb 1 * (Δ⁻¹ * Δ) := by ring
        _ = vx 1 * Δ := by rw [inv_mul_cancel₀ hdet]; ring

private abbrev LagIdx := (ZMod 5 × ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5) ⊕ ZMod 5 ⊕ Unit

private def lagA : LagIdx → F4
  | .inl (A, B, _) => (![1, 0], ![A, B])
  | .inr (.inl (t, c)) => (![1, t], ![c, 0])
  | .inr (.inr (.inl c)) => (![0, 1], ![0, c])
  | .inr (.inr (.inr ())) => (![0, 0], ![1, 0])

private def lagB : LagIdx → F4
  | .inl (_, B, D) => (![0, 1], ![B, D])
  | .inr (.inl (t, _)) => (![0, 0], ![-t, 1])
  | .inr (.inr (.inl _)) => (![0, 0], ![1, 0])
  | .inr (.inr (.inr ())) => (![0, 0], ![0, 1])

private lemma lag_props (idx : LagIdx) :
    symp (lagA idx) (lagB idx) = 0 ∧ lagA idx ≠ 0 ∧ ∀ t : ZMod 5, lagB idx ≠ t • lagA idx := by
  rcases idx with ⟨A, B, D⟩ | ⟨t, c⟩ | c | ⟨⟩
  · refine ⟨by simp [symp, lagA, lagB, dot, Fin.sum_univ_two], ?_, ?_⟩
    · intro h; have := congrFun (congrArg Prod.fst h) 0; simp [lagA] at this
    · intro k h; have := congrFun (congrArg Prod.fst h) 1; simp [lagA, lagB] at this
  · refine ⟨by simp [symp, lagA, lagB, dot, Fin.sum_univ_two], ?_, ?_⟩
    · intro h; have := congrFun (congrArg Prod.fst h) 0; simp [lagA] at this
    · intro k h
      have h0 := congrFun (congrArg Prod.fst h) 0
      have h1 := congrFun (congrArg Prod.snd h) 1
      simp only [lagA, lagB, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero] at h0 h1
      norm_num at h1
  · refine ⟨by simp [symp, lagA, lagB, dot, Fin.sum_univ_two], ?_, ?_⟩
    · intro h; have := congrFun (congrArg Prod.fst h) 1; simp [lagA] at this
    · intro k h
      have h0 := congrFun (congrArg Prod.snd h) 0
      simp [lagA, lagB] at h0
  · refine ⟨by simp [symp, lagA, lagB, dot, Fin.sum_univ_two], ?_, ?_⟩
    · intro h; have := congrFun (congrArg Prod.snd h) 0; simp [lagA] at this
    · intro k h
      have h1 := congrFun (congrArg Prod.snd h) 1
      simp [lagA, lagB] at h1

private lemma mem_lag1_iff (A B D : ZMod 5) (x : F4) :
    x ∈ sympSpan (lagA (.inl (A, B, D))) (lagB (.inl (A, B, D))) ↔
      x.2 0 = A * x.1 0 + B * x.1 1 ∧ x.2 1 = B * x.1 0 + D * x.1 1 := by
  rw [mem_sympSpan_iff]
  constructor
  · rintro ⟨i, j, rfl⟩
    simp [lagA, lagB]; constructor <;> ring
  · rintro ⟨h0, h1⟩
    refine ⟨x.1 0, x.1 1, ?_⟩
    ext k <;> fin_cases k <;> simp [lagA, lagB, h0, h1] <;> ring

private lemma mem_lag2a_iff (t c : ZMod 5) (x : F4) :
    x ∈ sympSpan (lagA (.inr (.inl (t, c)))) (lagB (.inr (.inl (t, c)))) ↔
      x.1 1 = t * x.1 0 ∧ x.2 0 = c * x.1 0 - t * x.2 1 := by
  rw [mem_sympSpan_iff]
  constructor
  · rintro ⟨i, j, rfl⟩
    simp [lagA, lagB]; constructor <;> ring
  · rintro ⟨h0, h1⟩
    refine ⟨x.1 0, x.2 1, ?_⟩
    ext k <;> fin_cases k <;> simp [lagA, lagB, h0, h1] <;> ring

private lemma mem_lag2b_iff (c : ZMod 5) (x : F4) :
    x ∈ sympSpan (lagA (.inr (.inr (.inl c)))) (lagB (.inr (.inr (.inl c)))) ↔
      x.1 0 = 0 ∧ x.2 1 = c * x.1 1 := by
  rw [mem_sympSpan_iff]
  constructor
  · rintro ⟨i, j, rfl⟩
    simp [lagA, lagB]; ring
  · rintro ⟨h0, h1⟩
    refine ⟨x.1 1, x.2 0, ?_⟩
    ext k <;> fin_cases k <;> (simp [lagA, lagB, h0, h1]; try ring)

private lemma mem_lag3_iff (x : F4) :
    x ∈ sympSpan (lagA (.inr (.inr (.inr ())))) (lagB (.inr (.inr (.inr ())))) ↔ x.1 = 0 := by
  rw [mem_sympSpan_iff]
  constructor
  · rintro ⟨i, j, rfl⟩
    funext k; fin_cases k <;> simp [lagA, lagB]
  · intro h
    refine ⟨x.2 0, x.2 1, ?_⟩
    ext k <;> fin_cases k <;> simp [lagA, lagB, congrFun h 0, congrFun h 1]

private lemma lag_count (x : F4) :
    ((univ : Finset LagIdx).filter fun idx => x ∈ sympSpan (lagA idx) (lagB idx)).card =
      if x = 0 then 156 else 6 := by
  have hsum : ((univ : Finset LagIdx).filter fun idx => x ∈ sympSpan (lagA idx) (lagB idx)).card =
      ((univ : Finset (ZMod 5 × ZMod 5 × ZMod 5)).filter fun p =>
        x.2 0 = p.1 * x.1 0 + p.2.1 * x.1 1 ∧ x.2 1 = p.2.1 * x.1 0 + p.2.2 * x.1 1).card +
      ((univ : Finset (ZMod 5 × ZMod 5)).filter fun p =>
        x.1 1 = p.1 * x.1 0 ∧ x.2 0 = p.2 * x.1 0 - p.1 * x.2 1).card +
      ((univ : Finset (ZMod 5)).filter fun c => x.1 0 = 0 ∧ x.2 1 = c * x.1 1).card +
      ((univ : Finset Unit).filter fun _ => x.1 = 0).card := by
    rw [card_filter, card_filter, card_filter, card_filter, card_filter]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∀ p : ZMod 5 × ZMod 5 × ZMod 5,
        x ∈ sympSpan (lagA (.inl p)) (lagB (.inl p)) ↔
          x.2 0 = p.1 * x.1 0 + p.2.1 * x.1 1 ∧ x.2 1 = p.2.1 * x.1 0 + p.2.2 * x.1 1 :=
      fun ⟨A, B, D⟩ => mem_lag1_iff A B D x
    have h2 : ∀ p : ZMod 5 × ZMod 5,
        x ∈ sympSpan (lagA (.inr (.inl p))) (lagB (.inr (.inl p))) ↔
          x.1 1 = p.1 * x.1 0 ∧ x.2 0 = p.2 * x.1 0 - p.1 * x.2 1 :=
      fun ⟨t, c⟩ => mem_lag2a_iff t c x
    have h3 : ∀ c : ZMod 5,
        x ∈ sympSpan (lagA (.inr (.inr (.inl c)))) (lagB (.inr (.inr (.inl c)))) ↔
          x.1 0 = 0 ∧ x.2 1 = c * x.1 1 :=
      fun c => mem_lag2b_iff c x
    have h4 : ∀ u : Unit,
        x ∈ sympSpan (lagA (.inr (.inr (.inr u)))) (lagB (.inr (.inr (.inr u)))) ↔ x.1 = 0 :=
      fun _ => mem_lag3_iff x
    simp only [h1, h2, h3, h4]
    omega
  rw [hsum]
  by_cases hx : x = 0
  · subst hx
    simp only [if_true, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, add_zero, sub_zero,
      and_self, filter_true_of_mem, mem_univ, forall_const, card_univ]
    simp [ZMod.card]
  · rw [if_neg hx]
    by_cases hu0 : x.1 0 ≠ 0
    · have hc1 : ((univ : Finset (ZMod 5 × ZMod 5 × ZMod 5)).filter fun p =>
          x.2 0 = p.1 * x.1 0 + p.2.1 * x.1 1 ∧ x.2 1 = p.2.1 * x.1 0 + p.2.2 * x.1 1).card = 5 := by
        by_cases hu1 : x.1 1 ≠ 0
        · refine (Finset.card_bij (t := (univ : Finset (ZMod 5))) (fun p _ => p.2.1) ?_ ?_ ?_).trans
            (by simp [ZMod.card])
          · intro _ _; exact mem_univ _
          · intro ⟨A1, B1, D1⟩ h1 ⟨A2, B2, D2⟩ h2 hB
            simp only [mem_filter, mem_univ, true_and] at h1 h2
            dsimp at hB; subst hB
            have hA : A1 = A2 := mul_right_cancel₀ hu0 (by linear_combination h2.1 - h1.1)
            have hD : D1 = D2 := mul_right_cancel₀ hu1 (by linear_combination h2.2 - h1.2)
            subst hA hD; rfl
          · intro B _
            refine ⟨((x.2 0 - B * x.1 1) * (x.1 0)⁻¹, B, (x.2 1 - B * x.1 0) * (x.1 1)⁻¹), ?_, rfl⟩
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨by rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one]; ring,
              by rw [mul_assoc, inv_mul_cancel₀ hu1, mul_one]; ring⟩
        · push Not at hu1
          refine (Finset.card_bij (t := (univ : Finset (ZMod 5))) (fun p _ => p.2.2) ?_ ?_ ?_).trans
            (by simp [ZMod.card])
          · intro _ _; exact mem_univ _
          · intro ⟨A1, B1, D1⟩ h1 ⟨A2, B2, D2⟩ h2 hD
            simp only [mem_filter, mem_univ, true_and, hu1, mul_zero, add_zero] at h1 h2
            dsimp at hD; subst hD
            have hA : A1 = A2 := mul_right_cancel₀ hu0 (h1.1.symm.trans h2.1)
            have hB : B1 = B2 := mul_right_cancel₀ hu0 (h1.2.symm.trans h2.2)
            subst hA hB; rfl
          · intro D _
            refine ⟨(x.2 0 * (x.1 0)⁻¹, x.2 1 * (x.1 0)⁻¹, D), ?_, rfl⟩
            simp only [mem_filter, mem_univ, true_and, hu1, mul_zero, add_zero]
            exact ⟨by rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one],
              by rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one]⟩
      have hc2 : ((univ : Finset (ZMod 5 × ZMod 5)).filter fun p =>
          x.1 1 = p.1 * x.1 0 ∧ x.2 0 = p.2 * x.1 0 - p.1 * x.2 1).card = 1 := by
        let t := x.1 1 * (x.1 0)⁻¹
        let c := (x.2 0 + t * x.2 1) * (x.1 0)⁻¹
        rw [show ((univ : Finset (ZMod 5 × ZMod 5)).filter fun p =>
            x.1 1 = p.1 * x.1 0 ∧ x.2 0 = p.2 * x.1 0 - p.1 * x.2 1) = {(t, c)} by
          ext ⟨t', c'⟩
          simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨h1, h2⟩
            have ht : t' = t := mul_right_cancel₀ hu0 (by
              rw [← h1]; simp [t, mul_assoc, inv_mul_cancel₀ hu0])
            subst ht
            exact ⟨rfl, mul_right_cancel₀ hu0 (by
              simp only [c, mul_assoc, inv_mul_cancel₀ hu0, mul_one]; linear_combination -h2)⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨by simp [t, mul_assoc, inv_mul_cancel₀ hu0],
              by simp [c, mul_assoc, inv_mul_cancel₀ hu0]⟩]
        simp
      have hc3 : ((univ : Finset (ZMod 5)).filter fun c => x.1 0 = 0 ∧ x.2 1 = c * x.1 1).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro _ _; rintro ⟨h, _⟩; exact hu0 h
      have hc4 : ((univ : Finset Unit).filter fun _ => x.1 = 0).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro _ _ h; exact hu0 (congrFun h 0)
      omega
    · push Not at hu0
      by_cases hu1 : x.1 1 ≠ 0
      · have hc1 : ((univ : Finset (ZMod 5 × ZMod 5 × ZMod 5)).filter fun p =>
            x.2 0 = p.1 * x.1 0 + p.2.1 * x.1 1 ∧ x.2 1 = p.2.1 * x.1 0 + p.2.2 * x.1 1).card = 5 := by
          refine (Finset.card_bij (t := (univ : Finset (ZMod 5))) (fun p _ => p.1) ?_ ?_ ?_).trans
            (by simp [ZMod.card])
          · intro _ _; exact mem_univ _
          · intro ⟨A1, B1, D1⟩ h1 ⟨A2, B2, D2⟩ h2 hA
            simp only [mem_filter, mem_univ, true_and, hu0, mul_zero, zero_add] at h1 h2
            dsimp at hA; subst hA
            have hB : B1 = B2 := mul_right_cancel₀ hu1 (h1.1.symm.trans h2.1)
            have hD : D1 = D2 := mul_right_cancel₀ hu1 (h1.2.symm.trans h2.2)
            subst hB hD; rfl
          · intro A _
            refine ⟨(A, x.2 0 * (x.1 1)⁻¹, x.2 1 * (x.1 1)⁻¹), ?_, rfl⟩
            simp only [mem_filter, mem_univ, true_and, hu0, mul_zero, zero_add]
            exact ⟨by rw [mul_assoc, inv_mul_cancel₀ hu1, mul_one],
              by rw [mul_assoc, inv_mul_cancel₀ hu1, mul_one]⟩
        have hc2 : ((univ : Finset (ZMod 5 × ZMod 5)).filter fun p =>
            x.1 1 = p.1 * x.1 0 ∧ x.2 0 = p.2 * x.1 0 - p.1 * x.2 1).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro _ _ h; exact hu1 (by simpa [hu0] using h.1)
        have hc3 : ((univ : Finset (ZMod 5)).filter fun c => x.1 0 = 0 ∧ x.2 1 = c * x.1 1).card = 1 := by
          let c0 := x.2 1 * (x.1 1)⁻¹
          rw [show ((univ : Finset (ZMod 5)).filter fun c => x.1 0 = 0 ∧ x.2 1 = c * x.1 1) = {c0} by
            ext c
            simp only [mem_filter, mem_univ, true_and, hu0, mem_singleton]
            exact ⟨fun h => mul_right_cancel₀ hu1 (by
              rw [← h]; simp [c0, mul_assoc, inv_mul_cancel₀ hu1]),
              fun h => by subst h; simp [c0, mul_assoc, inv_mul_cancel₀ hu1]⟩]
          simp
        have hc4 : ((univ : Finset Unit).filter fun _ => x.1 = 0).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro _ _ h; exact hu1 (congrFun h 1)
        omega
      · push Not at hu1
        have hu : x.1 = 0 := by funext i; fin_cases i <;> assumption
        have hv : x.2 0 ≠ 0 ∨ x.2 1 ≠ 0 := by
          by_contra hc; push Not at hc
          apply hx; ext i <;> fin_cases i <;> simp [hu0, hu1, hc.1, hc.2]
        have hc1 : ((univ : Finset (ZMod 5 × ZMod 5 × ZMod 5)).filter fun p =>
            x.2 0 = p.1 * x.1 0 + p.2.1 * x.1 1 ∧ x.2 1 = p.2.1 * x.1 0 + p.2.2 * x.1 1).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro _ _ h
          rcases hv with h0 | h1
          · exact h0 (by simpa [hu0, hu1] using h.1)
          · exact h1 (by simpa [hu0, hu1] using h.2)
        have hc4 : ((univ : Finset Unit).filter fun _ => x.1 = 0).card = 1 := by
          simp [hu]
        by_cases hv1 : x.2 1 ≠ 0
        · have hc2 : ((univ : Finset (ZMod 5 × ZMod 5)).filter fun p =>
              x.1 1 = p.1 * x.1 0 ∧ x.2 0 = p.2 * x.1 0 - p.1 * x.2 1).card = 5 := by
            refine (Finset.card_bij (t := (univ : Finset (ZMod 5))) (fun p _ => p.2) ?_ ?_ ?_).trans
              (by simp [ZMod.card])
            · intro _ _; exact mem_univ _
            · intro ⟨t1, c1⟩ h1 ⟨t2, c2⟩ h2 hc
              simp only [mem_filter, mem_univ, true_and, hu0, hu1, mul_zero, zero_sub] at h1 h2
              dsimp at hc; subst hc
              have ht : t1 = t2 := mul_right_cancel₀ hv1 (by linear_combination h1 - h2)
              subst ht; rfl
            · intro c _
              refine ⟨(-x.2 0 * (x.2 1)⁻¹, c), ?_, rfl⟩
              simp only [mem_filter, mem_univ, true_and, hu0, hu1, mul_zero, zero_sub]
              rw [neg_mul, neg_mul, neg_neg, mul_assoc, inv_mul_cancel₀ hv1, mul_one]
          have hc3 : ((univ : Finset (ZMod 5)).filter fun c => x.1 0 = 0 ∧ x.2 1 = c * x.1 1).card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]; intro _ _ h; exact hv1 (by simpa [hu1] using h.2)
          omega
        · push Not at hv1
          have hv0 : x.2 0 ≠ 0 := hv.resolve_right (not_not.mpr hv1)
          have hc2 : ((univ : Finset (ZMod 5 × ZMod 5)).filter fun p =>
              x.1 1 = p.1 * x.1 0 ∧ x.2 0 = p.2 * x.1 0 - p.1 * x.2 1).card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]; intro _ _ h
            exact hv0 (by simpa [hu0, hv1] using h.2)
          have hc3 : ((univ : Finset (ZMod 5)).filter fun c => x.1 0 = 0 ∧ x.2 1 = c * x.1 1).card = 5 := by
            simp [hu0, hu1, hv1, ZMod.card]
          omega

theorem exists_lagrangian_c_le_inv13 (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∃ φ : F2 → ℂ, IsNormalized φ ∧ purity φ = purity ψ ∧ (∑ x : F2, ‖φ x‖ ^ 4) ≤ 1 / 13 := by
  have havg : ∑ idx : LagIdx, ∑ x ∈ sympSpan (lagA idx) (lagB idx), weylPow ψ x = 300 := by
    have hrewrite :
        (∑ idx : LagIdx, ∑ x ∈ sympSpan (lagA idx) (lagB idx), weylPow ψ x) =
          ∑ x : F4,
            (((univ : Finset LagIdx).filter fun idx => x ∈ sympSpan (lagA idx) (lagB idx)).card : ℝ) *
              weylPow ψ x := by
      calc
        ∑ idx : LagIdx, ∑ x ∈ sympSpan (lagA idx) (lagB idx), weylPow ψ x
            = ∑ idx : LagIdx, ∑ x : F4,
                if x ∈ sympSpan (lagA idx) (lagB idx) then weylPow ψ x else 0 :=
              sum_congr rfl fun idx _ => by simp [sum_ite_mem]
        _ = ∑ x : F4, ∑ idx : LagIdx,
                if x ∈ sympSpan (lagA idx) (lagB idx) then weylPow ψ x else 0 := sum_comm
        _ = ∑ x : F4,
              (((univ : Finset LagIdx).filter fun idx => x ∈ sympSpan (lagA idx) (lagB idx)).card : ℝ) *
                weylPow ψ x :=
              sum_congr rfl fun x _ => by
                rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [hrewrite]
    simp_rw [lag_count]
    have h0 : (∑ x : F4, (if x = 0 then (156 : ℕ) else 6 : ℝ) * weylPow ψ x) =
        156 * weylPow ψ 0 + 6 * ∑ x ∈ S4, weylPow ψ x := by
      have hsplit (f : F4 → ℝ) : (∑ x : F4, f x) = f 0 + ∑ x ∈ S4, f x := by
        rw [S4, sum_erase_eq_sub (mem_univ (0 : F4))]; ring
      rw [hsplit]
      simp only [if_true, Nat.cast_ofNat]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      simp [if_neg (mem_erase.mp hx).1]
    rw [show (∑ x : F4, ((if x = 0 then 156 else 6 : ℕ) : ℝ) * weylPow ψ x) =
        156 * weylPow ψ 0 + 6 * ∑ x ∈ S4, weylPow ψ x by
      simpa only [Nat.cast_ite, Nat.cast_ofNat] using h0]
    have hS4 : ∑ x ∈ S4, weylPow ψ x = 24 := by
      rw [S4, sum_erase_eq_sub (mem_univ (0 : F4)), weylPow_sum ψ hn, weylPow_zero ψ hn]
      norm_num
    rw [weylPow_zero ψ hn, hS4]
    norm_num
  have hcard : (univ : Finset LagIdx).card = 156 := by
    simp [LagIdx, ZMod.card]
  have hexists : ∃ idx : LagIdx, ∑ x ∈ sympSpan (lagA idx) (lagB idx), weylPow ψ x ≤ 25 / 13 := by
    by_contra hall
    push Not at hall
    have hlt : (∑ _idx : LagIdx, (25 / 13 : ℝ)) <
        ∑ idx : LagIdx, ∑ x ∈ sympSpan (lagA idx) (lagB idx), weylPow ψ x :=
      sum_lt_sum_of_nonempty (⟨.inr (.inr (.inr ())), mem_univ _⟩) fun idx _ => hall idx
    rw [sum_const, hcard, nsmul_eq_mul, havg] at hlt
    norm_num at hlt
  obtain ⟨idx, hle⟩ := hexists
  obtain ⟨hiso, ha, hind⟩ := lag_props idx
  obtain ⟨g, ⟨_, hadd, φ, hnφ, hw⟩, hmem⟩ := exists_realizes_lagrangian ψ hn (lagA idx) (lagB idx)
    hiso ha hind
  have hL : sympSpan (lagA idx) (lagB idx) = univ.image fun v : F2 => g (0, v) := by
    ext x
    simp only [mem_image, mem_univ, true_and, hmem]
    constructor
    · intro hx0
      exact ⟨(g.symm x).2, by convert g.apply_symm_apply x using 2; exact Prod.ext hx0.symm rfl⟩
    · rintro ⟨v, rfl⟩; simp
  have hinj : Function.Injective (fun v : F2 => g (0, v)) := fun v w hvw =>
    congrArg Prod.snd (g.injective hvw)
  have hsum_phi : ∑ v : F2, weylPow φ (0, v) = 25 * ∑ x : F2, ‖φ x‖ ^ 4 := by
    have hmatch (v : F2) : weylPow φ (0, v) =
        ‖∑ x : F2, ((‖φ x‖ ^ 2 : ℝ) : ℂ) * χ (dot v x)‖ ^ 2 := by
      unfold weylPow
      congr 2
      refine sum_congr rfl fun x _ => ?_
      simp only [add_zero]
      rw [show star (φ x) * ω ^ (dot v x).val * φ x = (φ x * star (φ x)) * χ (dot v x) by
        unfold χ; ring, ← norm_sq_eq_mul_star]
    simp_rw [hmatch]
    rw [parseval2D_f2]
    congr 1
    exact sum_congr rfl fun x _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; ring
  have h25 : 25 * ∑ x : F2, ‖φ x‖ ^ 4 ≤ 25 / 13 := by
    rw [← hsum_phi]
    calc
      ∑ v : F2, weylPow φ (0, v) = ∑ v : F2, weylPow ψ (g (0, v)) :=
        sum_congr rfl fun v _ => hw (0, v)
      _ = ∑ x ∈ sympSpan (lagA idx) (lagB idx), weylPow ψ x := by
        rw [hL, sum_image (fun x _ y _ e => hinj e)]
      _ ≤ 25 / 13 := hle
  exact ⟨φ, hnφ, Realizes.purity_eq hw, by linarith only [h25]⟩

theorem all_lagrangians_c_window (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625)
    (a b : F4) (hiso : symp a b = 0) (ha : a ≠ 0) (hind : ∀ t : ZMod 5, b ≠ t • a) :
    let cL := (1 / 25 : ℝ) * ∑ x ∈ sympSpan a b, weylPow ψ x
    1 / 25 < cL ∧ cL < 37 / 325 := by
  have _ := hiso
  let L := sympSpan a b
  let L0 := L.erase 0
  let R := univ \ L
  have h0L : (0 : F4) ∈ L := mem_sympSpan_iff.mpr ⟨0, 0, by simp⟩
  have hcardL : L.card = 25 := sympSpan_card ha hind
  have hcardL0 : L0.card = 24 := by
    rw [show L0 = L.erase 0 from rfl, card_erase_of_mem h0L, hcardL]
  have hcardR : R.card = 600 := by
    rw [show R = univ \ L from rfl, card_sdiff, inter_univ, card_univ,
      show Fintype.card F4 = 625 by simp [F4, F2, ZMod.card], hcardL]
  have hsplit (f : F4 → ℝ) :
      (∑ x : F4, f x) = f 0 + (∑ x ∈ L0, f x) + ∑ x ∈ R, f x := by
    have hun : L ∪ R = univ := union_sdiff_of_subset (subset_univ _)
    have hd : Disjoint L R := disjoint_sdiff_self_right
    have := sum_union hd (f := f)
    rw [hun] at this
    rw [this, show L0 = L.erase 0 from rfl, sum_erase_eq_sub h0L]
    ring
  let s := ∑ x ∈ L, weylPow ψ x
  have hsL0 : ∑ x ∈ L0, weylPow ψ x = s - 1 := by
    rw [show L0 = L.erase 0 from rfl, sum_erase_eq_sub h0L, weylPow_zero ψ hn]
  have hsR : ∑ x ∈ R, weylPow ψ x = 25 - s := by
    have ht := hsplit (weylPow ψ)
    rw [weylPow_sum ψ hn, weylPow_zero ψ hn, hsL0] at ht
    linarith only [ht]
  have hcsL0 := sq_sum_le_card_mul_sum_sq (s := L0) (f := weylPow ψ)
  have hcsR := sq_sum_le_card_mul_sum_sq (s := R) (f := weylPow ψ)
  rw [hcardL0, hsL0] at hcsL0
  rw [hcardR, hsR] at hcsR
  push_cast at hcsL0 hcsR
  have hp := hsplit (fun x => weylPow ψ x ^ 2)
  rw [← purity_eq_weylPow ψ, weylPow_zero ψ hn, one_pow] at hp
  have hsqR : (25 - s) ^ 2 = (s - 1) ^ 2 - 48 * (s - 1) + 576 := by ring
  have hquad : 26 * (s - 1) ^ 2 - 48 * (s - 1) < 0 := by
    linarith only [hp, hcsL0, hcsR, hbad, hsqR]
  dsimp only
  constructor <;> nlinarith only [hquad]

end
end QuquintSymplectic
