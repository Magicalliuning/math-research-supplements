import GeneralPhase

/-!
# `(ℤ/5ℤ)²`-specific bipartite purity window and 156 cyclic-subgroup decomposition
Liuning Peng (@Magicalliuning), with Antigravity.

Both results use the structure of `(ℤ/5ℤ)²` and fail verbatim on cyclic `ℤ/25ℤ`:
1. Across any linear splitting `X : (ℤ/5ℤ)² ≃+ (ℤ/5ℤ)²`, the reduced-state purity
   `γ = cutPurity (ψ ∘ X) = Tr(ρ_A²) = Tr(ρ_B²)` satisfies
   `25/13 + (13/144) * (5γ - 25/13)² ≤ 25 * purity ψ`, confining strict violations below
   `49/625` to `(5γ - 25/13)² < 1728/4225` (`0.2567 < γ < 0.5125`). In particular,
   `γ = 1` gives `purity ψ ≥ 1/9` (product states), `γ = 1/5` gives `purity ψ ≥ 2/25`
   (maximally entangled states), and `γ ≤ 1/4 ∨ 13/25 ≤ γ` gives `purity ψ ≥ 49/625`.
2. Because every nonzero label in `(ℤ/5ℤ)⁴` has order `5`, `25 * purity ψ - 49/25`
   decomposes exactly over the 156 cyclic subgroups of order `5` into subgroup collision
   deviations `lineSum ψ a - 2/13` and within-subgroup anisotropy
   `weylPow ψ a - weylPow ψ (2 • a)`.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
namespace QuquintBipartite
noncomputable section

abbrev F4 := F2 × F2

def weylPow (ψ : F2 → ℂ) (a : F4) : ℝ :=
  ‖∑ x : F2, star (ψ (x + a.1)) * ω ^ (dot a.2 x).val * ψ x‖ ^ 2

def S4 : Finset F4 := (univ : Finset F4).erase 0

def lineSum (ψ : F2 → ℂ) (a : F4) : ℝ :=
  weylPow ψ a + weylPow ψ (2 • a) + weylPow ψ (3 • a) + weylPow ψ (4 • a)

def cutPurity (ψ : F2 → ℂ) : ℝ :=
  ∑ i : ZMod 5, ∑ j : ZMod 5, ‖∑ k : ZMod 5, star (ψ ![i, k]) * ψ ![j, k]‖ ^ 2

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

lemma weylPow_zero (ψ : F2 → ℂ) (hn : IsNormalized ψ) : weylPow ψ 0 = 1 := by
  unfold weylPow
  have hd (x : F2) : dot (0 : F2) x = 0 := by simp [dot]
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero, hd, ZMod.val_zero, pow_zero, mul_one]
  have hterm (x : F2) : star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [show (∑ x : F2, star (ψ x) * ψ x) = ((∑ x : F2, ‖ψ x‖ ^ 2 : ℝ) : ℂ) by
    rw [Complex.ofReal_sum]; exact sum_congr rfl fun x _ => hterm x]
  change ‖((∑ x : F2, ‖ψ x‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 = 1
  rw [hn]
  simp

lemma weylPow_neg (ψ : F2 → ℂ) (a : F4) : weylPow ψ (-a) = weylPow ψ a := by
  unfold weylPow
  change ‖∑ x : F2, star (ψ (x + (-a).1)) * χ (dot (-a).2 x) * ψ x‖ ^ 2 =
    ‖∑ x : F2, star (ψ (x + a.1)) * χ (dot a.2 x) * ψ x‖ ^ 2
  have hsum : (∑ x : F2, star (ψ (x + (-a).1)) * χ (dot (-a).2 x) * ψ x) =
      χ (-(dot a.2 a.1)) *
        star (∑ x : F2, star (ψ (x + a.1)) * χ (dot a.2 x) * ψ x) := by
    rw [star_sum, mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (-a.1)) _ _ fun x => ?_
    simp only [Equiv.coe_addRight, Prod.fst_neg, Prod.snd_neg, neg_add_cancel_right,
      star_mul, star_star, star_chi]
    have hdot : dot (-a.2) x = -(dot a.2 a.1) + -(dot a.2 (x + -a.1)) := by
      simp [dot, Fin.sum_univ_two]; ring
    rw [hdot, chi_add]
    ring
  rw [hsum, norm_mul, norm_chi, one_mul, norm_star]

private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 :=
  { toFun := fun x => (x 0, x 1)
    invFun := fun p => ![p.1, p.2]
    left_inv := fun x => by funext i; fin_cases i <;> rfl
    right_inv := fun p => rfl }

private lemma f2_eta (x : F2) : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl

lemma weylPow_sum (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∑ a : F4, weylPow ψ a = 25 := by
  have heq : (∑ a : F4, weylPow ψ a) = ∑ u : F2, ∑ v : F2, weylPow ψ (u, v) :=
    Fintype.sum_prod_type _
  rw [heq]
  have hrow (u : F2) :
      (∑ v : F2, weylPow ψ (u, v)) = 25 * ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
    have h2D (f : F2 → ℂ) :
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
    have hp := h2D (fun x => star (ψ (x + u)) * ψ x)
    have hmatch (v : F2) : weylPow ψ (u, v) =
        ‖∑ x : F2, (star (ψ (x + u)) * ψ x) * χ (dot v x)‖ ^ 2 := by
      unfold weylPow χ; congr 2; exact sum_congr rfl fun x _ => by ring
    simp_rw [hmatch]
    rw [hp]
    congr 1
    exact sum_congr rfl fun x _ => by rw [norm_mul, norm_star, mul_pow]
  simp_rw [hrow, ← mul_sum]
  have htot : (∑ u : F2, ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) = 1 := by
    rw [sum_comm]
    have h1 (x : F2) : (∑ u : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) = ‖ψ x‖ ^ 2 := by
      rw [← sum_mul]
      have hs : (∑ u : F2, ‖ψ (x + u)‖ ^ 2) = 1 :=
        (Fintype.sum_equiv (Equiv.addLeft x) _ (fun y => ‖ψ y‖ ^ 2) fun _ => rfl).trans hn
      rw [hs, one_mul]
    simp_rw [h1]
    exact hn
  rw [htot, mul_one]

lemma purity_eq_weylPow (ψ : F2 → ℂ) :
    25 * purity ψ = ∑ a : F4, weylPow ψ a ^ 2 := by
  unfold purity weylPow
  have heq : (∑ a : F4,
      (‖∑ x : F2, star (ψ (x + a.1)) * ω ^ (dot a.2 x).val * ψ x‖ ^ 2) ^ 2) =
      ∑ u : F2, ∑ v : F2,
        ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4 := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [heq]; ring

private lemma two_smul_bij : Function.Bijective (fun a : F4 => (2 : ZMod 5) • a) := by
  refine Finite.injective_iff_bijective.mp fun a b h => ?_
  have h1 := congrArg (fun z : F4 => (3 : ZMod 5) • z) h
  have h32 : (3 : ZMod 5) * 2 = 1 := by decide
  simpa only [smul_smul, h32, one_smul] using h1

private lemma nat_smul_eq_zmod_smul (n : ℕ) (a : F4) : n • a = (n : ZMod 5) • a := by
  ext i <;> simp [nsmul_eq_mul, smul_eq_mul]

/-- Exact 156 cyclic-subgroup decomposition of `25 * purity ψ - 49/25` over `(ℤ/5ℤ)⁴`.
Fails verbatim on cyclic `ℤ/25ℤ`, where nonzero elements do not partition into order-5 lines. -/
theorem cyclic_line_identity (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    25 * purity ψ - 49 / 25 =
      (1 / 16) * (∑ a ∈ S4, (lineSum ψ a - 2 / 13) ^ 2) +
      (1 / 4) * (∑ a ∈ S4, (weylPow ψ a - weylPow ψ (2 • a)) ^ 2) -
      12 / 325 := by
  have hline (a : F4) :
      lineSum ψ a = 2 * (weylPow ψ a + weylPow ψ (2 • a)) := by
    have h4z : (4 : ZMod 5) = -1 := by decide
    have h3z : (3 : ZMod 5) = -2 := by decide
    have h4 : (4 : ℕ) • a = -a := by
      rw [nat_smul_eq_zmod_smul]
      ext i
      · show (4 : ZMod 5) * a.1 i = -a.1 i; rw [h4z]; ring
      · show (4 : ZMod 5) * a.2 i = -a.2 i; rw [h4z]; ring
    have h3 : (3 : ℕ) • a = -(2 • a) := by
      rw [nat_smul_eq_zmod_smul, nat_smul_eq_zmod_smul]
      ext i
      · show (3 : ZMod 5) * a.1 i = -((2 : ZMod 5) * a.1 i); rw [h3z]; ring
      · show (3 : ZMod 5) * a.2 i = -((2 : ZMod 5) * a.2 i); rw [h3z]; ring
    unfold lineSum
    rw [h3, h4, weylPow_neg, weylPow_neg]
    ring
  have hpt (a : F4) :
      (1 / 16) * (lineSum ψ a - 2 / 13) ^ 2 + (1 / 4) * (weylPow ψ a - weylPow ψ (2 • a)) ^ 2 =
        (1 / 2) * (weylPow ψ a - 1 / 26) ^ 2 + (1 / 2) * (weylPow ψ (2 • a) - 1 / 26) ^ 2 := by
    rw [hline]
    ring
  have hsum : (1 / 16) * (∑ a ∈ S4, (lineSum ψ a - 2 / 13) ^ 2) +
      (1 / 4) * (∑ a ∈ S4, (weylPow ψ a - weylPow ψ (2 • a)) ^ 2) =
      ∑ a ∈ S4, (weylPow ψ a - 1 / 26) ^ 2 := by
    let g : F4 → ℝ := fun a => (weylPow ψ a - 1 / 26) ^ 2
    have hpt' (a : F4) :
        (1 / 16) * (lineSum ψ a - 2 / 13) ^ 2 + (1 / 4) * (weylPow ψ a - weylPow ψ (2 • a)) ^ 2 =
          (1 / 2) * g a + (1 / 2) * g (2 • a) := hpt a
    have hlhs : (1 / 16) * (∑ a ∈ S4, (lineSum ψ a - 2 / 13) ^ 2) +
        (1 / 4) * (∑ a ∈ S4, (weylPow ψ a - weylPow ψ (2 • a)) ^ 2) =
        ∑ a ∈ S4, ((1 / 2) * g a + (1 / 2) * g (2 • a)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => hpt' a
    have hsplit : (∑ a ∈ S4, ((1 / 2) * g a + (1 / 2) * g (2 • a))) =
        (1 / 2) * (∑ a ∈ S4, g a) + (1 / 2) * (∑ a ∈ S4, g (2 • a)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have hbij : (∑ a ∈ S4, g (2 • a)) = ∑ a ∈ S4, g a := by
      have hser (f : F4 → ℝ) : (∑ a ∈ S4, f a) = (∑ a : F4, f a) - f 0 := by
        unfold S4
        exact sum_erase_eq_sub (mem_univ (0 : F4))
      rw [hser (fun a => g (2 • a)), hser g, smul_zero]
      congr 1
      have hcast : (∑ a : F4, g (2 • a)) = ∑ a : F4, g ((2 : ZMod 5) • a) :=
        sum_congr rfl fun a _ => congrArg g (nat_smul_eq_zmod_smul 2 a)
      rw [hcast]
      exact Fintype.sum_bijective (fun a : F4 => (2 : ZMod 5) • a) two_smul_bij
        (fun a => g ((2 : ZMod 5) • a)) g fun _ => rfl
    rw [hlhs, hsplit, hbij]
    change (1 / 2) * (∑ a ∈ S4, g a) + (1 / 2) * (∑ a ∈ S4, g a) = ∑ a ∈ S4, g a
    ring
  rw [hsum]
  have hS4_sum : ∑ a ∈ S4, weylPow ψ a = 24 := by
    have := sum_erase_eq_sub (s := univ) (f := weylPow ψ) (mem_univ (0 : F4))
    rw [weylPow_sum ψ hn, weylPow_zero ψ hn] at this
    exact this.trans (by norm_num)
  have hS4_sq : ∑ a ∈ S4, weylPow ψ a ^ 2 = 25 * purity ψ - 1 := by
    have := sum_erase_eq_sub (s := univ) (f := fun a => weylPow ψ a ^ 2) (mem_univ (0 : F4))
    rw [← purity_eq_weylPow ψ, weylPow_zero ψ hn, one_pow] at this
    exact this
  have hcard : S4.card = 624 := by
    have hF4 : Fintype.card F4 = 625 := by simp [F4, F2, ZMod.card]
    simp [S4, hF4]
  have hexp (a : F4) : (weylPow ψ a - 1 / 26) ^ 2 = weylPow ψ a ^ 2 - (1 / 13) * weylPow ψ a + 1 / 676 := by
    ring
  simp_rw [hexp]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, hcard, nsmul_eq_mul, hS4_sq, hS4_sum]
  push_cast
  ring

theorem cyclic_line_lower (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : (192 / 325 : ℝ) ≤ ∑ a ∈ S4, (lineSum ψ a - 2 / 13) ^ 2) :
    49 / 625 ≤ purity ψ := by
  have hid := cyclic_line_identity ψ hn
  have hnonneg : 0 ≤ ∑ a ∈ S4, (weylPow ψ a - weylPow ψ (2 • a)) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hid, h, hnonneg]

lemma sideA_eq_cutPurity (ψ : F2 → ℂ) :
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

lemma sideB_eq_cutPurity (ψ : F2 → ℂ) :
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

/-- Bipartite entanglement-magic lower bound for the coordinate cut `(x₀ | x₁)`.
This inequality is `(ℤ/5ℤ)²`-specific and has no analogue on cyclic `ℤ/25ℤ`. -/
theorem bipartition_lower (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    25 / 13 + 13 / 144 * (5 * cutPurity ψ - 25 / 13) ^ 2 ≤ 25 * purity ψ := by
  let SA : Finset F4 := ((univ : Finset (ZMod 5 × ZMod 5)).erase 0).image fun p => (![p.1, 0], ![p.2, 0])
  let SB : Finset F4 := ((univ : Finset (ZMod 5 × ZMod 5)).erase 0).image fun p => (![0, p.1], ![0, p.2])
  let S0 : Finset F4 := {0}
  let SAB : Finset F4 := univ \ (S0 ∪ SA ∪ SB)
  have hinjA : Function.Injective (fun p : ZMod 5 × ZMod 5 => ((![p.1, 0], ![p.2, 0]) : F4)) := by
    intro p q h
    have h1 := congrFun (congrArg Prod.fst h) 0
    have h2 := congrFun (congrArg Prod.snd h) 0
    exact Prod.ext h1 h2
  have hinjB : Function.Injective (fun p : ZMod 5 × ZMod 5 => ((![0, p.1], ![0, p.2]) : F4)) := by
    intro p q h
    have h1 := congrFun (congrArg Prod.fst h) 1
    have h2 := congrFun (congrArg Prod.snd h) 1
    exact Prod.ext h1 h2
  have hdisj0A : Disjoint S0 SA := by
    rw [disjoint_singleton_left]
    simp only [SA, mem_image, mem_erase, mem_univ, and_true, not_exists, not_and]
    intro p hp he
    apply hp
    have h1 := congrFun (congrArg Prod.fst he) 0
    have h2 := congrFun (congrArg Prod.snd he) 0
    exact Prod.ext h1 h2
  have hdisj0B : Disjoint S0 SB := by
    rw [disjoint_singleton_left]
    simp only [SB, mem_image, mem_erase, mem_univ, and_true, not_exists, not_and]
    intro p hp he
    apply hp
    have h1 := congrFun (congrArg Prod.fst he) 1
    have h2 := congrFun (congrArg Prod.snd he) 1
    exact Prod.ext h1 h2
  have hdisjAB : Disjoint SA SB := by
    rw [disjoint_left]
    intro a ha hb
    simp only [SA, SB, mem_image, mem_erase, mem_univ, and_true] at ha hb
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, _, hq⟩ := hb
    apply hp
    have h1 := congrFun (congrArg Prod.fst hq) 0
    have h2 := congrFun (congrArg Prod.snd hq) 0
    exact Prod.ext h1.symm h2.symm
  have hcardA : SA.card = 24 := by
    rw [card_image_of_injective _ hinjA, card_erase_of_mem (mem_univ _), card_univ]
    simp [ZMod.card]
  have hcardB : SB.card = 24 := by
    rw [card_image_of_injective _ hinjB, card_erase_of_mem (mem_univ _), card_univ]
    simp [ZMod.card]
  have hcardU : (S0 ∪ SA ∪ SB).card = 49 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj0B, hdisjAB⟩),
      card_union_of_disjoint hdisj0A, card_singleton, hcardA, hcardB]
  have hcardAB : SAB.card = 576 := by
    rw [show SAB = univ \ (S0 ∪ SA ∪ SB) from rfl, card_sdiff, inter_univ, card_univ,
      show Fintype.card F4 = 625 by simp [F4, F2, ZMod.card], hcardU]
  have hsumA : ∑ a ∈ SA, weylPow ψ a = 5 * cutPurity ψ - 1 := by
    rw [sum_image fun x _ y _ h => hinjA h, sum_erase_eq_sub (mem_univ _),
      show (![(0 : ZMod 5 × ZMod 5).1, 0], ![(0 : ZMod 5 × ZMod 5).2, 0]) = (0 : F4) by
        ext i <;> fin_cases i <;> rfl,
      weylPow_zero ψ hn, sideA_eq_cutPurity]
  have hsumB : ∑ a ∈ SB, weylPow ψ a = 5 * cutPurity ψ - 1 := by
    rw [sum_image fun x _ y _ h => hinjB h, sum_erase_eq_sub (mem_univ _),
      show (![0, (0 : ZMod 5 × ZMod 5).1], ![0, (0 : ZMod 5 × ZMod 5).2]) = (0 : F4) by
        ext i <;> fin_cases i <;> rfl,
      weylPow_zero ψ hn, sideB_eq_cutPurity]
  have hsplit (f : F4 → ℝ) :
      (∑ a : F4, f a) = f 0 + (∑ a ∈ SA, f a) + (∑ a ∈ SB, f a) + ∑ a ∈ SAB, f a := by
    have hunion : (S0 ∪ SA ∪ SB) ∪ SAB = univ := union_sdiff_of_subset (subset_univ _)
    have hdisj : Disjoint (S0 ∪ SA ∪ SB) SAB := disjoint_sdiff_self_right
    have := sum_union hdisj (f := f)
    rw [hunion] at this
    rw [this, sum_union (disjoint_union_left.mpr ⟨hdisj0B, hdisjAB⟩),
      sum_union hdisj0A, sum_singleton]
  have hsumAB : ∑ a ∈ SAB, weylPow ψ a = 26 - 10 * cutPurity ψ := by
    have ht := hsplit (weylPow ψ)
    rw [weylPow_sum ψ hn, weylPow_zero ψ hn, hsumA, hsumB] at ht
    linarith only [ht]
  have hcsA := sq_sum_le_card_mul_sum_sq (s := SA) (f := weylPow ψ)
  have hcsB := sq_sum_le_card_mul_sum_sq (s := SB) (f := weylPow ψ)
  have hcsAB := sq_sum_le_card_mul_sum_sq (s := SAB) (f := weylPow ψ)
  rw [hcardA, hsumA] at hcsA
  rw [hcardB, hsumB] at hcsB
  rw [hcardAB, hsumAB] at hcsAB
  push_cast at hcsA hcsB hcsAB
  have hp := hsplit (fun a => weylPow ψ a ^ 2)
  rw [← purity_eq_weylPow ψ, weylPow_zero ψ hn, one_pow] at hp
  linarith only [hp, hcsA, hcsB, hcsAB]

theorem bipartition_window (ψ : F2 → ℂ) (hn : IsNormalized ψ) (hbad : purity ψ < 49 / 625) :
    (5 * cutPurity ψ - 25 / 13) ^ 2 < 1728 / 4225 := by
  linarith only [bipartition_lower ψ hn, hbad]

theorem bipartition_closed (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : cutPurity ψ ≤ 1 / 4 ∨ 13 / 25 ≤ cutPurity ψ) :
    49 / 625 ≤ purity ψ := by
  have hb := bipartition_lower ψ hn
  rcases h with h1 | h2
  · nlinarith only [hb, h1]
  · nlinarith only [hb, h2]

theorem product_lower (ψ : F2 → ℂ) (hn : IsNormalized ψ) (h : cutPurity ψ = 1) :
    1 / 9 ≤ purity ψ := by
  have hb := bipartition_lower ψ hn
  rw [h] at hb
  linarith only [hb]

theorem max_entangled_lower (ψ : F2 → ℂ) (hn : IsNormalized ψ) (h : cutPurity ψ = 1 / 5) :
    2 / 25 ≤ purity ψ := by
  have hb := bipartition_lower ψ hn
  rw [h] at hb
  linarith only [hb]

/-- Every invertible linear change of coordinates preserves `purity`, so `bipartition_lower`
applies to all 15 linear coordinate splittings of `(ℤ/5ℤ)²`. -/
lemma purity_comp_linear (ψ : F2 → ℂ) (X : F2 → F2) (hadd : ∀ x y, X (x + y) = X x + X y)
    (hbij : Function.Bijective X) : purity (ψ ∘ X) = purity ψ := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let a := X (Pi.single 0 1) 0
  let b := X (Pi.single 1 1) 0
  let c := X (Pi.single 0 1) 1
  let d := X (Pi.single 1 1) 1
  have h0 : X 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact add_left_cancel (a := X 0) (by rw [add_zero]; exact this.symm)
  have hXeq (x : F2) : X x = ![a * x 0 + b * x 1, c * x 0 + d * x 1] := by
    have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
      funext i; fin_cases i <;> simp
    have hsmul (t : ZMod 5) (y : F2) : X (t • y) = t • X y := by
      have : ∀ n : ℕ, X (n • y) = n • X y := by
        intro n; induction n with
        | zero => simp [h0]
        | succ n ih => rw [succ_nsmul, hadd, ih, succ_nsmul]
      have hnat (n : ℕ) (z : F2) : n • z = (n : ZMod 5) • z := by
        ext i; simp [nsmul_eq_mul, smul_eq_mul]
      simpa only [hnat, ZMod.natCast_zmod_val] using this t.val
    rw [hx, hadd, hsmul, hsmul]
    funext i
    fin_cases i <;> simp [a, b, c, d, mul_comm]
  have hdet : a * d - b * c ≠ 0 := by
    intro hd
    by_cases ha0 : a = 0 ∧ b = 0
    · let y : F2 := ![1, 0]
      by_cases hc : c = 0
      · have hX : X y = X 0 := by rw [hXeq, h0]; funext i; fin_cases i <;> simp [y, ha0.1, ha0.2, hc]
        have := congrFun (hbij.1 hX) 0; simp [y] at this
      · let w : F2 := ![d, -c]
        have hw0 : w ≠ 0 := fun e => hc (by have := congrFun e 1; simpa [w] using this)
        have hX : X w = X 0 := by
          rw [hXeq, h0]; funext i; fin_cases i
          · simp [w, ha0.1, ha0.2]
          · simp [w, ha0.1, ha0.2]; ring
        exact hw0 (hbij.1 hX)
    · let w : F2 := ![b, -a]
      have hw0 : w ≠ 0 := by
        intro e; apply ha0
        exact ⟨neg_eq_zero.mp (by simpa [w] using congrFun e 1), by simpa [w] using congrFun e 0⟩
      have hX : X w = X 0 := by
        rw [hXeq, h0]; funext i; fin_cases i <;> simp [w]
        · ring
        · linear_combination -hd
      exact hw0 (hbij.1 hX)
  let W : F2 → F2 := fun v => ![(d * v 0 - c * v 1) / (a * d - b * c),
    (-b * v 0 + a * v 1) / (a * d - b * c)]
  have hWbij : Function.Bijective W := by
    refine Finite.injective_iff_bijective.mp fun v w h => ?_
    have h0' := congrFun h 0
    have h1' := congrFun h 1
    simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one] at h0' h1'
    have e0 : d * (v 0 - w 0) - c * (v 1 - w 1) = 0 := by
      have := congrArg (· * (a * d - b * c)) h0'
      simp only [div_mul_cancel₀ _ hdet] at this
      linear_combination this
    have e1 : -b * (v 0 - w 0) + a * (v 1 - w 1) = 0 := by
      have := congrArg (· * (a * d - b * c)) h1'
      simp only [div_mul_cancel₀ _ hdet] at this
      linear_combination this
    funext i
    fin_cases i
    · change v 0 = w 0
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ hdet
      linear_combination a * e0 + c * e1
    · change v 1 = w 1
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ hdet
      linear_combination b * e0 + d * e1
  have hdualW (v x : F2) : dot v x = dot (W v) (X x) := by
    rw [hXeq]
    simp only [dot, W, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply mul_right_cancel₀ hdet
    conv_rhs =>
      rw [add_mul, mul_right_comm ((d * v 0 - c * v 1) / _), div_mul_cancel₀ _ hdet,
        mul_right_comm ((-b * v 0 + a * v 1) / _), div_mul_cancel₀ _ hdet]
    ring
  unfold purity
  congr 1
  calc
    ∑ u : F2, ∑ v : F2,
        ‖∑ x : F2, star (ψ (X (x + u))) * ω ^ (dot v x).val * ψ (X x)‖ ^ 4
        = ∑ u : F2, ∑ v : F2,
            ‖∑ x : F2, star (ψ (X x + X u)) * ω ^ (dot (W v) (X x)).val * ψ (X x)‖ ^ 4 :=
          sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
            congr 2; exact sum_congr rfl fun x _ => by rw [hadd, hdualW]
    _ = ∑ u : F2, ∑ v : F2,
            ‖∑ y : F2, star (ψ (y + X u)) * ω ^ (dot (W v) y).val * ψ y‖ ^ 4 :=
          sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
            congr 2; exact Fintype.sum_bijective _ hbij _ _ fun _ => rfl
    _ = ∑ u : F2, ∑ v : F2,
            ‖∑ y : F2, star (ψ (y + u)) * ω ^ (dot v y).val * ψ y‖ ^ 4 := by
          refine Fintype.sum_bijective _ hbij _ _ fun u => ?_
          exact Fintype.sum_bijective _ hWbij _ _ fun _ => rfl

theorem bipartition_lower_linear (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (X : F2 → F2) (hadd : ∀ x y, X (x + y) = X x + X y) (hbij : Function.Bijective X) :
    25 / 13 + 13 / 144 * (5 * cutPurity (ψ ∘ X) - 25 / 13) ^ 2 ≤ 25 * purity ψ := by
  have hn' : IsNormalized (ψ ∘ X) :=
    (Fintype.sum_bijective _ hbij (fun x => ‖ψ (X x)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl).trans hn
  simpa only [purity_comp_linear ψ X hadd hbij] using bipartition_lower (ψ ∘ X) hn'

end
end QuquintBipartite
