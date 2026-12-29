import WignerMoments

/-!
# Two Clifford-inequivalent cubic `49/625` global minimizers on `(ℤ/5ℤ)²`
Liuning Peng (@Magicalliuning), with Antigravity.

Establishes:
1. **Planar cubic phase theorem (`purity_cubicState_eq_49_625`)**: for any homogeneous cubic
   `f(a, b) = c₀ a³ + c₁ a²b + c₂ ab² + c₃ b³` on `(ℤ/5ℤ)²` whose Hessian bilinear form is
   nondegenerate on every nonzero pair `(u, d)`, the unimodular state `cubicState f x = χ(f x) / 5`
   is normalized, vanishes on all `24` nonzero vertical Weyl labels `(0, v)`, takes the flat value
   `1 / 25` on all `600` non-vertical Weyl labels `(u, v)` (`u ≠ 0`), and attains `purity = 49 / 625`.
2. **Exact cubic minimizers (`splitAlltop` and `irredCubic`)**:
   - `splitAlltop`: `f(a, b) = a³ + a b²` (split Alltop cubic `Tr_{𝔽₂₅/𝔽₅}(z³)`),
     `purity = 49 / 625`, `wignerM3 = 4 / 25`.
   - `irredCubic`: `f(a, b) = a³ + a²b + a b² + 3 b³` (irreducible cubic over `𝔽₅`),
     `purity = 49 / 625`, `wignerM3 = 1 / 25`.
3. **Full two-ququint Clifford invariance of `wignerM3` and orbit separation
   (`splitAlltop_not_cliffordEquiv_irredCubic`)**:
   - Every generator of the full two-ququint Clifford group `U(1) · (Sp(4, 5) ⋉ HW(5)²)`
     (global unit phase, Weyl displacement, `GL(2, 5)` linear coordinate change, quadratic phase
     shear, and partial 1D Fourier transform) merely permutes the 625 discrete Gross Wigner values
     `wignerVal ψ r`, hence leaves `wignerM3 ψ` strictly invariant.
   - Because `wignerM3 splitAlltop = 4 / 25 ≠ 1 / 25 = wignerM3 irredCubic`, `splitAlltop` and
     `irredCubic` are **provably Clifford-inequivalent** exact `49 / 625` minimizers.
-/

open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintBipartite QuquintParity QuquintRealignment
  QuquintWignerMoments Finset
open scoped Matrix

namespace QuquintCubicMinimizers
noncomputable section

/-- Homogeneous cubic polynomial `c₀ a³ + c₁ a²b + c₂ ab² + c₃ b³` on `(ℤ/5ℤ)²`. -/
def cubicPoly (c0 c1 c2 c3 : ZMod 5) (x : F2) : ZMod 5 :=
  c0 * x 0 ^ 3 + c1 * x 0 ^ 2 * x 1 + c2 * x 0 * x 1 ^ 2 + c3 * x 1 ^ 3

/-- Unimodular cubic phase state `ψ(x) = χ(f(x)) / 5` on `(ℤ/5ℤ)²`. -/
def cubicState (c0 c1 c2 c3 : ZMod 5) : F2 → ℂ :=
  fun x => QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 x) / 5

/-- The split Alltop cubic state `ω^{a³ + ab²} / 5`. -/
def splitAlltop : F2 → ℂ := cubicState 1 0 1 0

/-- The irreducible cubic state `ω^{a³ + a²b + ab² + 3b³} / 5`. -/
def irredCubic : F2 → ℂ := cubicState 1 1 1 3

private lemma omega_pow_five'' : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma norm_omega'' : ‖ω‖ = 1 := by
  unfold ω
  have h : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma chi_add'' (a b : ZMod 5) : QuquintRealignment.χ (a + b) =
    QuquintRealignment.χ a * QuquintRealignment.χ b := by
  unfold QuquintRealignment.χ
  rw [ZMod.val_add, ← pow_add]
  have hdiv : a.val + b.val = 5 * ((a.val + b.val) / 5) + (a.val + b.val) % 5 :=
    (Nat.div_add_mod (a.val + b.val) 5).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, omega_pow_five'', one_pow, one_mul]

private lemma chi_zero'' : QuquintRealignment.χ 0 = 1 := by simp [QuquintRealignment.χ]

private lemma norm_chi'' (a : ZMod 5) : ‖QuquintRealignment.χ a‖ = 1 := by
  simp [QuquintRealignment.χ, norm_omega'']

private lemma star_chi'' (a : ZMod 5) : star (QuquintRealignment.χ a) = QuquintRealignment.χ (-a) := by
  have h1 : QuquintRealignment.χ a * star (QuquintRealignment.χ a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_chi'']; simp
  have h2 : QuquintRealignment.χ a * QuquintRealignment.χ (-a) = 1 := by
    rw [← chi_add'', add_neg_cancel, chi_zero'']
  have hne : QuquintRealignment.χ a ≠ 0 := by
    intro h0; have := norm_chi'' a; simp [h0] at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma chi_ne_one'' {a : ZMod 5} (ha : a ≠ 0) : QuquintRealignment.χ a ≠ 1 := by
  unfold QuquintRealignment.χ ω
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

private lemma sum_chi_zmod'' (a : ZMod 5) :
    (∑ t : ZMod 5, QuquintRealignment.χ (a * t)) = if a = 0 then 5 else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [chi_zero'']
  · rw [if_neg ha]
    have hshift : QuquintRealignment.χ a * (∑ t : ZMod 5, QuquintRealignment.χ (a * t)) =
        ∑ t : ZMod 5, QuquintRealignment.χ (a * t) := by
      rw [mul_sum]
      calc
        ∑ t : ZMod 5, QuquintRealignment.χ a * QuquintRealignment.χ (a * t)
            = ∑ t : ZMod 5, QuquintRealignment.χ (a * (t + 1)) :=
              sum_congr rfl fun t _ => by rw [← chi_add'']; congr 1; ring
        _ = ∑ t : ZMod 5, QuquintRealignment.χ (a * t) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) _ _ fun _ => rfl
    have hmul : (QuquintRealignment.χ a - 1) * (∑ t : ZMod 5, QuquintRealignment.χ (a * t)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (chi_ne_one'' ha))

private lemma sum_chi_f2'' (z : F2) :
    (∑ v : F2, QuquintRealignment.χ (dot v z)) = if z = 0 then 25 else 0 := by
  let e : F2 ≃ ZMod 5 × ZMod 5 :=
    { toFun := fun v => (v 0, v 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun v => by funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  have hsplit : (∑ v : F2, QuquintRealignment.χ (dot v z)) =
      (∑ v0 : ZMod 5, QuquintRealignment.χ (z 0 * v0)) *
      (∑ v1 : ZMod 5, QuquintRealignment.χ (z 1 * v1)) := by
    calc
      ∑ v : F2, QuquintRealignment.χ (dot v z)
          = ∑ p : ZMod 5 × ZMod 5, QuquintRealignment.χ (z 0 * p.1) * QuquintRealignment.χ (z 1 * p.2) := by
            refine Fintype.sum_equiv e _ _ fun v => ?_
            simp only [e, dot, Fin.sum_univ_two, chi_add'']
            rw [mul_comm (v 0), mul_comm (v 1)]
            rfl
      _ = ∑ v0 : ZMod 5, ∑ v1 : ZMod 5, QuquintRealignment.χ (z 0 * v0) * QuquintRealignment.χ (z 1 * v1) :=
            Fintype.sum_prod_type _
      _ = (∑ v0 : ZMod 5, QuquintRealignment.χ (z 0 * v0)) *
          (∑ v1 : ZMod 5, QuquintRealignment.χ (z 1 * v1)) := by
            rw [sum_mul]; refine sum_congr rfl fun v0 _ => by rw [mul_sum]
  rw [hsplit, sum_chi_zmod'', sum_chi_zmod'']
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

private lemma sum_chi_all_five :
    QuquintRealignment.χ 0 + QuquintRealignment.χ 1 + QuquintRealignment.χ 2 +
      QuquintRealignment.χ 3 + QuquintRealignment.χ 4 = 0 := by
  have h := sum_chi_zmod'' 1
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  rw [if_neg h10] at h
  simp only [one_mul] at h
  have hu : (univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [hu] at h
  simpa only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
    show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
    show (1 : ZMod 5) ≠ 2 by decide, show (1 : ZMod 5) ≠ 3 by decide,
    show (1 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide,
    show (2 : ZMod 5) ≠ 4 by decide, show (3 : ZMod 5) ≠ 4 by decide,
    or_self, not_false_eq_true, add_assoc] using h

/-! ### 1. Normalization and exact Weyl/purity evaluation of planar cubic phase states -/

/-- Every unimodular cubic phase state is normalized. -/
theorem isNormalized_cubicState (c0 c1 c2 c3 : ZMod 5) :
    IsNormalized (cubicState c0 c1 c2 c3) := by
  unfold IsNormalized cubicState
  have hpt (x : F2) : ‖QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 x) / 5‖ ^ 2 = (1 / 25 : ℝ) := by
    rw [norm_div, norm_chi'', Complex.norm_ofNat]; norm_num
  simp_rw [hpt, sum_const, card_univ, show Fintype.card F2 = 25 by simp [F2, ZMod.card], nsmul_eq_mul]
  norm_num

/-- Vertical Weyl powers `(0, v)` (`v ≠ 0`) vanish for every unimodular cubic phase state. -/
theorem weylPow_cubicState_vertical (c0 c1 c2 c3 : ZMod 5) {v : F2} (hv : v ≠ 0) :
    weylPow (cubicState c0 c1 c2 c3) (0, v) = 0 := by
  unfold weylPow cubicState
  have hsum : (∑ x : F2,
      star (QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 (x + 0)) / 5) *
        ω ^ (dot v x).val * (QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 x) / 5)) =
      (1 / 25 : ℂ) * ∑ x : F2, QuquintRealignment.χ (dot x v) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [add_zero, star_div₀, star_ofNat, star_chi'']
    change (QuquintRealignment.χ (-cubicPoly c0 c1 c2 c3 x) / 5) *
        QuquintRealignment.χ (dot v x) * (QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 x) / 5) = _
    have hcan : QuquintRealignment.χ (-cubicPoly c0 c1 c2 c3 x) *
        QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 x) = 1 := by
      rw [← chi_add'', neg_add_cancel, chi_zero'']
    have hdot : dot v x = dot x v := by simp [dot, mul_comm]
    calc
      QuquintRealignment.χ (-cubicPoly c0 c1 c2 c3 x) / 5 * QuquintRealignment.χ (dot v x) *
          (QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 x) / 5)
          = (1 / 25 : ℂ) * (QuquintRealignment.χ (-cubicPoly c0 c1 c2 c3 x) *
              QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 x)) * QuquintRealignment.χ (dot v x) := by ring
      _ = (1 / 25 : ℂ) * QuquintRealignment.χ (dot x v) := by rw [hcan, mul_one, hdot]
  rw [hsum, sum_chi_f2'', if_neg hv, mul_zero, norm_zero, zero_pow (by norm_num)]

/-- Hessian bilinear vector `B_f(u, d)` appearing in the third finite difference of `cubicPoly`. -/
def cubicHessVec (c0 c1 c2 c3 : ZMod 5) (u d : F2) : F2 :=
  ![6 * c0 * u 0 * d 0 + 2 * c1 * (u 0 * d 1 + u 1 * d 0) + 2 * c2 * u 1 * d 1,
    2 * c1 * u 0 * d 0 + 2 * c2 * (u 0 * d 1 + u 1 * d 0) + 6 * c3 * u 1 * d 1]

private lemma cubic_third_diff (c0 c1 c2 c3 : ZMod 5) (u d y : F2) :
    (cubicPoly c0 c1 c2 c3 (y + d) - cubicPoly c0 c1 c2 c3 (y + d + u)) -
      (cubicPoly c0 c1 c2 c3 y - cubicPoly c0 c1 c2 c3 (y + u)) =
    -dot y (cubicHessVec c0 c1 c2 c3 u d) +
      ((cubicPoly c0 c1 c2 c3 d - cubicPoly c0 c1 c2 c3 (d + u)) -
        (cubicPoly c0 c1 c2 c3 0 - cubicPoly c0 c1 c2 c3 u)) := by
  simp only [cubicPoly, cubicHessVec, dot, Fin.sum_univ_two, Pi.add_apply, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- If the Hessian bilinear vector `cubicHessVec` never vanishes on nonzero `(u, d)`, then
every non-vertical Weyl power equals `1 / 25`. -/
theorem weylPow_cubicState_nonvertical (c0 c1 c2 c3 : ZMod 5)
    (hnd : ∀ u d : F2, u ≠ 0 → d ≠ 0 → cubicHessVec c0 c1 c2 c3 u d ≠ 0)
    {u : F2} (hu : u ≠ 0) (v : F2) :
    weylPow (cubicState c0 c1 c2 c3) (u, v) = 1 / 25 := by
  let g : F2 → ZMod 5 := fun x => cubicPoly c0 c1 c2 c3 x - cubicPoly c0 c1 c2 c3 (x + u)
  have hsum : (∑ x : F2,
      star (cubicState c0 c1 c2 c3 (x + u)) * ω ^ (dot v x).val * cubicState c0 c1 c2 c3 x) =
      (1 / 25 : ℂ) * ∑ x : F2, QuquintRealignment.χ (dot v x + g x) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    unfold cubicState
    simp only [star_div₀, star_ofNat, star_chi'']
    change (QuquintRealignment.χ (-cubicPoly c0 c1 c2 c3 (x + u)) / 5) *
        QuquintRealignment.χ (dot v x) * (QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 x) / 5) = _
    have hph : -cubicPoly c0 c1 c2 c3 (x + u) + dot v x + cubicPoly c0 c1 c2 c3 x =
        dot v x + g x := by dsimp only [g]; ring
    calc
      QuquintRealignment.χ (-cubicPoly c0 c1 c2 c3 (x + u)) / 5 * QuquintRealignment.χ (dot v x) *
          (QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 x) / 5)
          = (1 / 25 : ℂ) * (QuquintRealignment.χ (-cubicPoly c0 c1 c2 c3 (x + u)) *
              QuquintRealignment.χ (dot v x) * QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 x)) := by ring
      _ = (1 / 25 : ℂ) * QuquintRealignment.χ (dot v x + g x) := by
            rw [← chi_add'', ← chi_add'', hph]
  have hnsq_sum : ((‖∑ x : F2, QuquintRealignment.χ (dot v x + g x)‖ ^ 2 : ℝ) : ℂ) = 25 := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, sum_mul]
    have h1 :
        (∑ x : F2, QuquintRealignment.χ (dot v x + g x) *
          ∑ y : F2, star (QuquintRealignment.χ (dot v y + g y))) =
        ∑ y : F2, ∑ d : F2,
          QuquintRealignment.χ (dot v d + (g (y + d) - g y)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun d => ?_).symm
      simp only [Equiv.coe_addLeft, star_chi'']
      rw [← chi_add'']
      congr 1
      simp only [dot, Fin.sum_univ_two, Pi.add_apply]; ring
    rw [h1, sum_comm]
    have hinner (d : F2) :
        (∑ y : F2, QuquintRealignment.χ (dot v d + (g (y + d) - g y))) =
        if d = 0 then (25 : ℂ) else 0 := by
      let c_d : ZMod 5 := dot v d + ((cubicPoly c0 c1 c2 c3 d - cubicPoly c0 c1 c2 c3 (d + u)) -
        (cubicPoly c0 c1 c2 c3 0 - cubicPoly c0 c1 c2 c3 u))
      have hfac : (∑ y : F2, QuquintRealignment.χ (dot v d + (g (y + d) - g y))) =
          QuquintRealignment.χ c_d * ∑ y : F2, QuquintRealignment.χ (dot y (-cubicHessVec c0 c1 c2 c3 u d)) := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        have hd3 := cubic_third_diff c0 c1 c2 c3 u d y
        have hdotneg : -dot y (cubicHessVec c0 c1 c2 c3 u d) =
            dot y (-cubicHessVec c0 c1 c2 c3 u d) := by
          simp only [dot, Fin.sum_univ_two, Pi.neg_apply]; ring
        rw [← chi_add'']
        congr 1
        dsimp only [g, c_d]
        rw [hd3, hdotneg]; ring
      rw [hfac, sum_chi_f2'']
      by_cases hd0 : d = 0
      · subst hd0
        have hb0 : -cubicHessVec c0 c1 c2 c3 u 0 = 0 := by
          funext i; fin_cases i <;> simp [cubicHessVec]
        have hc0 : c_d = 0 := by dsimp only [c_d]; simp [dot]
        rw [if_pos hb0, if_pos rfl, hc0, chi_zero'', one_mul]
      · have hbne : -cubicHessVec c0 c1 c2 c3 u d ≠ 0 := neg_ne_zero.mpr (hnd u d hu hd0)
        rw [if_neg hbne, if_neg hd0, mul_zero]
    simp_rw [hinner]; simp
  have hnsq_real : ‖∑ x : F2, QuquintRealignment.χ (dot v x + g x)‖ ^ 2 = 25 := by
    have h := congrArg Complex.re hnsq_sum
    simpa only [Complex.ofReal_re, Complex.re_ofNat] using h
  unfold weylPow
  rw [hsum, norm_mul, mul_pow, show ‖(1 / 25 : ℂ)‖ = (1 / 25 : ℝ) by norm_num, hnsq_real]
  norm_num

/-- Every planar homogeneous cubic phase state achieves `purity = 49 / 625` exactly. -/
theorem purity_cubicState_eq_49_625 (c0 c1 c2 c3 : ZMod 5)
    (hnd : ∀ u d : F2, u ≠ 0 → d ≠ 0 → cubicHessVec c0 c1 c2 c3 u d ≠ 0) :
    purity (cubicState c0 c1 c2 c3) = 49 / 625 := by
  have hp := purity_eq_weylPow (cubicState c0 c1 c2 c3)
  rw [Fintype.sum_prod_type] at hp
  have h0 : (∑ v : F2, weylPow (cubicState c0 c1 c2 c3) (0, v) ^ 2) = 1 := by
    rw [← add_sum_erase _ _ (mem_univ (0 : F2))]
    have hz : weylPow (cubicState c0 c1 c2 c3) (0, 0) = 1 :=
      weylPow_zero _ (isNormalized_cubicState c0 c1 c2 c3)
    have hr : (∑ v ∈ (univ : Finset F2).erase 0, weylPow (cubicState c0 c1 c2 c3) (0, v) ^ 2) = 0 :=
      sum_eq_zero fun v hv => by
        rw [weylPow_cubicState_vertical c0 c1 c2 c3 (mem_erase.mp hv).1]; norm_num
    rw [hz, hr]; norm_num
  have hnz : (∑ u ∈ (univ : Finset F2).erase 0, ∑ v : F2, weylPow (cubicState c0 c1 c2 c3) (u, v) ^ 2) =
      24 / 25 := by
    have hrow (u : F2) (hu : u ∈ (univ : Finset F2).erase 0) :
        (∑ v : F2, weylPow (cubicState c0 c1 c2 c3) (u, v) ^ 2) = 1 / 25 := by
      have hpt (v : F2) : weylPow (cubicState c0 c1 c2 c3) (u, v) ^ 2 = (1 / 625 : ℝ) := by
        rw [weylPow_cubicState_nonvertical c0 c1 c2 c3 hnd (mem_erase.mp hu).1 v]; norm_num
      simp_rw [hpt, sum_const, card_univ, show Fintype.card F2 = 25 by simp [F2, ZMod.card], nsmul_eq_mul]
      norm_num
    rw [sum_congr rfl hrow, sum_const,
      show ((univ : Finset F2).erase 0).card = 24 by simp [F2, ZMod.card], nsmul_eq_mul]
    norm_num
  rw [← add_sum_erase _ _ (mem_univ (0 : F2)), h0, hnz] at hp
  linarith

private lemma splitAlltop_nondeg : ∀ u d : F2, u ≠ 0 → d ≠ 0 → cubicHessVec 1 0 1 0 u d ≠ 0 := by
  intro u d hu hd h0
  have h00 := congrFun h0 0
  have h01 := congrFun h0 1
  simp only [cubicHessVec, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h00 h01
  have hdec : ∀ u0 u1 d0 d1 : ZMod 5,
      (u0 ≠ 0 ∨ u1 ≠ 0) → (d0 ≠ 0 ∨ d1 ≠ 0) →
      ¬ (6 * 1 * u0 * d0 + 2 * 0 * (u0 * d1 + u1 * d0) + 2 * 1 * u1 * d1 = 0 ∧
         2 * 0 * u0 * d0 + 2 * 1 * (u0 * d1 + u1 * d0) + 6 * 0 * u1 * d1 = 0) := by decide
  have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h; push Not at h; apply hu; funext i; fin_cases i <;> [exact h.1; exact h.2]
  have hd' : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra h; push Not at h; apply hd; funext i; fin_cases i <;> [exact h.1; exact h.2]
  exact hdec (u 0) (u 1) (d 0) (d 1) hu' hd' ⟨h00, h01⟩

private lemma irredCubic_nondeg : ∀ u d : F2, u ≠ 0 → d ≠ 0 → cubicHessVec 1 1 1 3 u d ≠ 0 := by
  intro u d hu hd h0
  have h00 := congrFun h0 0
  have h01 := congrFun h0 1
  simp only [cubicHessVec, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h00 h01
  have hdec : ∀ u0 u1 d0 d1 : ZMod 5,
      (u0 ≠ 0 ∨ u1 ≠ 0) → (d0 ≠ 0 ∨ d1 ≠ 0) →
      ¬ (6 * 1 * u0 * d0 + 2 * 1 * (u0 * d1 + u1 * d0) + 2 * 1 * u1 * d1 = 0 ∧
         2 * 1 * u0 * d0 + 2 * 1 * (u0 * d1 + u1 * d0) + 6 * 3 * u1 * d1 = 0) := by decide
  have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h; push Not at h; apply hu; funext i; fin_cases i <;> [exact h.1; exact h.2]
  have hd' : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra h; push Not at h; apply hd; funext i; fin_cases i <;> [exact h.1; exact h.2]
  exact hdec (u 0) (u 1) (d 0) (d 1) hu' hd' ⟨h00, h01⟩

theorem purity_splitAlltop : purity splitAlltop = 49 / 625 :=
  purity_cubicState_eq_49_625 1 0 1 0 splitAlltop_nondeg

theorem purity_irredCubic : purity irredCubic = 49 / 625 :=
  purity_cubicState_eq_49_625 1 1 1 3 irredCubic_nondeg

/-! ### 2. Exact Wigner cubic moment `wignerM3` of homogeneous cubic phase states -/

private lemma cubic_tr3_exponent (c0 c1 c2 c3 : ZMod 5) (s a b : F2) :
    let f := cubicPoly c0 c1 c2 c3
    (f (2 • (s + a + b) + (s + b)) - f ((s + a + b) + 2 • (s + b))) +
    (f (2 • (s + b) + s) - f ((s + b) + 2 • s)) +
    (f (2 • s + (s + a + b)) - f (s + 2 • (s + a + b))) =
    2 * (f (a + b) - f a - f b) := by
  intro f
  simp only [f, cubicPoly, Pi.add_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Exact cubic moment formula for any homogeneous cubic phase state on `(ℤ/5ℤ)²`. -/
theorem wignerM3_cubicState (c0 c1 c2 c3 : ZMod 5) :
    wignerM3 (cubicState c0 c1 c2 c3) =
      (1 / 625 : ℝ) *
        (∑ a : F2, ∑ b : F2,
          QuquintRealignment.χ (2 * (cubicPoly c0 c1 c2 c3 (a + b) -
            cubicPoly c0 c1 c2 c3 a - cubicPoly c0 c1 c2 c3 b))).re := by
  rw [← realign_trace_cube_eq_wigner_cube]
  have htr3 : (realign (cubicState c0 c1 c2 c3) ^ 3).trace =
      (1 / 625 : ℂ) * ∑ a : F2, ∑ b : F2,
        QuquintRealignment.χ (2 * (cubicPoly c0 c1 c2 c3 (a + b) -
          cubicPoly c0 c1 c2 c3 a - cubicPoly c0 c1 c2 c3 b)) := by
    have htr_raw : (realign (cubicState c0 c1 c2 c3) ^ 3).trace =
        ∑ q : F2 × F2 × F2,
          realign (cubicState c0 c1 c2 c3) q.1 q.2.1 *
          realign (cubicState c0 c1 c2 c3) q.2.1 q.2.2 *
          realign (cubicState c0 c1 c2 c3) q.2.2 q.1 := by
      rw [pow_three, ← Matrix.mul_assoc]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [sum_mul]
      rw [sum_comm]
    rw [htr_raw]
    let e : (F2 × F2 × F2) ≃ (F2 × F2 × F2) :=
      { toFun := fun p => (p.1 + p.2.1 + p.2.2, p.1 + p.2.2, p.1)
        invFun := fun q => (q.2.2, q.1 - q.2.1, q.2.1 - q.2.2)
        left_inv := fun ⟨s, a, b⟩ => Prod.ext rfl (Prod.ext
          (by funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring)
          (by funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring))
        right_inv := fun ⟨x, y, z⟩ => Prod.ext
          (by funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring)
          (Prod.ext (by funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring) rfl) }
    rw [← Fintype.sum_equiv e
      (fun p => realign (cubicState c0 c1 c2 c3) (p.1 + p.2.1 + p.2.2) (p.1 + p.2.2) *
        realign (cubicState c0 c1 c2 c3) (p.1 + p.2.2) p.1 *
        realign (cubicState c0 c1 c2 c3) p.1 (p.1 + p.2.1 + p.2.2))
      (fun q => realign (cubicState c0 c1 c2 c3) q.1 q.2.1 *
        realign (cubicState c0 c1 c2 c3) q.2.1 q.2.2 *
        realign (cubicState c0 c1 c2 c3) q.2.2 q.1)
      fun _ => rfl]
    rw [Fintype.sum_prod_type]
    have hpt (s a b : F2) :
        realign (cubicState c0 c1 c2 c3) (s + a + b) (s + b) *
        realign (cubicState c0 c1 c2 c3) (s + b) s *
        realign (cubicState c0 c1 c2 c3) s (s + a + b) =
        (1 / 15625 : ℂ) * QuquintRealignment.χ (2 * (cubicPoly c0 c1 c2 c3 (a + b) -
          cubicPoly c0 c1 c2 c3 a - cubicPoly c0 c1 c2 c3 b)) := by
      unfold realign cubicState
      simp only [star_div₀, star_ofNat, star_chi'']
      have hfac :
          (QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 (2 • (s + a + b) + (s + b))) / 5 *
            (QuquintRealignment.χ (-cubicPoly c0 c1 c2 c3 ((s + a + b) + 2 • (s + b))) / 5)) *
          (QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 (2 • (s + b) + s)) / 5 *
            (QuquintRealignment.χ (-cubicPoly c0 c1 c2 c3 ((s + b) + 2 • s)) / 5)) *
          (QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 (2 • s + (s + a + b))) / 5 *
            (QuquintRealignment.χ (-cubicPoly c0 c1 c2 c3 (s + 2 • (s + a + b))) / 5)) =
          (1 / 15625 : ℂ) *
            ((QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 (2 • (s + a + b) + (s + b))) *
              QuquintRealignment.χ (-cubicPoly c0 c1 c2 c3 ((s + a + b) + 2 • (s + b)))) *
             (QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 (2 • (s + b) + s)) *
              QuquintRealignment.χ (-cubicPoly c0 c1 c2 c3 ((s + b) + 2 • s))) *
             (QuquintRealignment.χ (cubicPoly c0 c1 c2 c3 (2 • s + (s + a + b))) *
              QuquintRealignment.χ (-cubicPoly c0 c1 c2 c3 (s + 2 • (s + a + b))))) := by ring
      rw [hfac]
      congr 1
      simp_rw [← chi_add'', ← sub_eq_add_neg]
      rw [cubic_tr3_exponent]
    have hinner (s : F2) :
        (∑ p : F2 × F2,
          realign (cubicState c0 c1 c2 c3) (s + p.1 + p.2) (s + p.2) *
          realign (cubicState c0 c1 c2 c3) (s + p.2) s *
          realign (cubicState c0 c1 c2 c3) s (s + p.1 + p.2)) =
        (1 / 15625 : ℂ) * ∑ a : F2, ∑ b : F2,
          QuquintRealignment.χ (2 * (cubicPoly c0 c1 c2 c3 (a + b) -
            cubicPoly c0 c1 c2 c3 a - cubicPoly c0 c1 c2 c3 b)) := by
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun b _ => hpt s a b
    simp_rw [hinner, sum_const, card_univ, show Fintype.card F2 = 25 by simp [F2, ZMod.card],
      nsmul_eq_mul]
    ring
  rw [htr3, show (1 / 625 : ℂ) = ((1 / 625 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]

private lemma sum_chi_zmod4 (E : ZMod 5 → ZMod 5 → ZMod 5 → ZMod 5 → ZMod 5) (n m : ℕ)
    (h0 : (∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
      if E a0 a1 b0 b1 = 0 then (1 : ℕ) else 0) = n)
    (h1 : (∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
      if E a0 a1 b0 b1 = 1 then (1 : ℕ) else 0) = m)
    (h2 : (∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
      if E a0 a1 b0 b1 = 2 then (1 : ℕ) else 0) = m)
    (h3 : (∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
      if E a0 a1 b0 b1 = 3 then (1 : ℕ) else 0) = m)
    (h4 : (∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
      if E a0 a1 b0 b1 = 4 then (1 : ℕ) else 0) = m) :
    (∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
      QuquintRealignment.χ (E a0 a1 b0 b1)) = ((n : ℂ) - (m : ℂ)) := by
  have hind (x : ZMod 5) : QuquintRealignment.χ x =
      ∑ k : ZMod 5, (if x = k then (1 : ℂ) else 0) * QuquintRealignment.χ k := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  have hswap :
      (∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
        QuquintRealignment.χ (E a0 a1 b0 b1)) =
      ∑ k : ZMod 5,
        ((∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
          if E a0 a1 b0 b1 = k then (1 : ℕ) else 0 : ℕ) : ℂ) * QuquintRealignment.χ k := by
    have h1 :
        (∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
          QuquintRealignment.χ (E a0 a1 b0 b1)) =
        ∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5, ∑ k : ZMod 5,
          (if E a0 a1 b0 b1 = k then (1 : ℂ) else 0) * QuquintRealignment.χ k := by
      refine sum_congr rfl fun a0 _ => sum_congr rfl fun a1 _ =>
        sum_congr rfl fun b0 _ => sum_congr rfl fun b1 _ => hind (E a0 a1 b0 b1)
    have h2 :
        (∑ k : ZMod 5,
          ((∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
            if E a0 a1 b0 b1 = k then (1 : ℕ) else 0 : ℕ) : ℂ) * QuquintRealignment.χ k) =
        ∑ k : ZMod 5, ∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
          (if E a0 a1 b0 b1 = k then (1 : ℂ) else 0) * QuquintRealignment.χ k := by
      refine sum_congr rfl fun k _ => ?_
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul]
    rw [h1, h2]
    calc
      (∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5, ∑ k : ZMod 5,
          (if E a0 a1 b0 b1 = k then (1 : ℂ) else 0) * QuquintRealignment.χ k)
          = ∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ k : ZMod 5, ∑ b1 : ZMod 5,
              (if E a0 a1 b0 b1 = k then (1 : ℂ) else 0) * QuquintRealignment.χ k := by
            refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _ = ∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ k : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
              (if E a0 a1 b0 b1 = k then (1 : ℂ) else 0) * QuquintRealignment.χ k := by
            refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _ = ∑ a0 : ZMod 5, ∑ k : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
              (if E a0 a1 b0 b1 = k then (1 : ℂ) else 0) * QuquintRealignment.χ k := by
            refine sum_congr rfl fun _ _ => sum_comm
      _ = ∑ k : ZMod 5, ∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
              (if E a0 a1 b0 b1 = k then (1 : ℂ) else 0) * QuquintRealignment.χ k := sum_comm
  rw [hswap]
  set cnt : ZMod 5 → ℕ := fun k =>
    ∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
      if E a0 a1 b0 b1 = k then (1 : ℕ) else 0
  have hu : (univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  change (∑ k ∈ (univ : Finset (ZMod 5)), (cnt k : ℂ) * QuquintRealignment.χ k) = (n : ℂ) - (m : ℂ)
  rw [hu]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
    show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
    show (1 : ZMod 5) ≠ 2 by decide, show (1 : ZMod 5) ≠ 3 by decide,
    show (1 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide,
    show (2 : ZMod 5) ≠ 4 by decide, show (3 : ZMod 5) ≠ 4 by decide,
    or_self, not_false_eq_true]
  have hc0 : cnt 0 = n := h0
  have hc1 : cnt 1 = m := h1
  have hc2 : cnt 2 = m := h2
  have hc3 : cnt 3 = m := h3
  have hc4 : cnt 4 = m := h4
  rw [hc0, hc1, hc2, hc3, hc4]
  have hsum := sum_chi_all_five
  rw [chi_zero''] at hsum ⊢
  linear_combination (m : ℂ) * hsum

private def f2PairEquiv : F2 ≃ (ZMod 5 × ZMod 5) :=
  { toFun := fun x => (x 0, x 1)
    invFun := fun p => ![p.1, p.2]
    left_inv := fun x => by funext i; fin_cases i <;> rfl
    right_inv := fun ⟨_, _⟩ => rfl }

/-- Exact Wigner cubic moment of the split Alltop state: `wignerM3 splitAlltop = 4 / 25`. -/
theorem wignerM3_splitAlltop : wignerM3 splitAlltop = 4 / 25 := by
  unfold splitAlltop
  rw [wignerM3_cubicState]
  let E : ZMod 5 → ZMod 5 → ZMod 5 → ZMod 5 → ZMod 5 := fun a0 a1 b0 b1 =>
    2 * (((a0 + b0) ^ 3 + (a0 + b0) * (a1 + b1) ^ 2) -
      (a0 ^ 3 + a0 * a1 ^ 2) - (b0 ^ 3 + b0 * b1 ^ 2))
  have hreidx :
      (∑ a : F2, ∑ b : F2,
        QuquintRealignment.χ (2 * (cubicPoly 1 0 1 0 (a + b) -
          cubicPoly 1 0 1 0 a - cubicPoly 1 0 1 0 b))) =
      ∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
        QuquintRealignment.χ (E a0 a1 b0 b1) := by
    calc
      (∑ a : F2, ∑ b : F2,
          QuquintRealignment.χ (2 * (cubicPoly 1 0 1 0 (a + b) -
            cubicPoly 1 0 1 0 a - cubicPoly 1 0 1 0 b)))
          = ∑ p : ZMod 5 × ZMod 5, ∑ q : ZMod 5 × ZMod 5,
              QuquintRealignment.χ (E p.1 p.2 q.1 q.2) := by
            refine Fintype.sum_equiv f2PairEquiv _ _ fun a => ?_
            refine Fintype.sum_equiv f2PairEquiv _ _ fun b => ?_
            congr 1; simp [f2PairEquiv, E, cubicPoly]
      _ = _ := by
            rw [Fintype.sum_prod_type]
            refine sum_congr rfl fun a0 _ => sum_congr rfl fun a1 _ => ?_
            exact Fintype.sum_prod_type _
  rw [hreidx, sum_chi_zmod4 E 205 105 (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [Complex.sub_re]
  norm_num

/-- Exact Wigner cubic moment of the irreducible cubic state: `wignerM3 irredCubic = 1 / 25`. -/
theorem wignerM3_irredCubic : wignerM3 irredCubic = 1 / 25 := by
  unfold irredCubic
  rw [wignerM3_cubicState]
  let f := fun (x0 x1 : ZMod 5) => x0 ^ 3 + x0 ^ 2 * x1 + x0 * x1 ^ 2 + 3 * x1 ^ 3
  let E : ZMod 5 → ZMod 5 → ZMod 5 → ZMod 5 → ZMod 5 := fun a0 a1 b0 b1 =>
    2 * (f (a0 + b0) (a1 + b1) - f a0 a1 - f b0 b1)
  have hreidx :
      (∑ a : F2, ∑ b : F2,
        QuquintRealignment.χ (2 * (cubicPoly 1 1 1 3 (a + b) -
          cubicPoly 1 1 1 3 a - cubicPoly 1 1 1 3 b))) =
      ∑ a0 : ZMod 5, ∑ a1 : ZMod 5, ∑ b0 : ZMod 5, ∑ b1 : ZMod 5,
        QuquintRealignment.χ (E a0 a1 b0 b1) := by
    calc
      (∑ a : F2, ∑ b : F2,
          QuquintRealignment.χ (2 * (cubicPoly 1 1 1 3 (a + b) -
            cubicPoly 1 1 1 3 a - cubicPoly 1 1 1 3 b)))
          = ∑ p : ZMod 5 × ZMod 5, ∑ q : ZMod 5 × ZMod 5,
              QuquintRealignment.χ (E p.1 p.2 q.1 q.2) := by
            refine Fintype.sum_equiv f2PairEquiv _ _ fun a => ?_
            refine Fintype.sum_equiv f2PairEquiv _ _ fun b => ?_
            congr 1; simp [f2PairEquiv, E, f, cubicPoly]
      _ = _ := by
            rw [Fintype.sum_prod_type]
            refine sum_congr rfl fun a0 _ => sum_congr rfl fun a1 _ => ?_
            exact Fintype.sum_prod_type _
  rw [hreidx, sum_chi_zmod4 E 145 120 (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [Complex.sub_re]
  norm_num

/-! ### 3. Full two-ququint Clifford invariance of `wignerM3` and orbit separation -/

/-- Quadratic phase shear unitary `(U_Q ψ)(x) = χ(2(A x₀² + 2 B x₀ x₁ + D x₁²)) ψ(x)`. -/
def quadShearUnitary (A B D : ZMod 5) (ψ : F2 → ℂ) : F2 → ℂ :=
  fun x => QuquintRealignment.χ (2 * (A * x 0 * x 0 + 2 * B * x 0 * x 1 + D * x 1 * x 1)) * ψ x

/-- Partial 1D Fourier unitary on the second ququint coordinate. -/
def pft1Unitary (ψ : F2 → ℂ) : F2 → ℂ :=
  fun x => ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ *
    ∑ y1 : ZMod 5, QuquintRealignment.χ (-(x 1 * y1)) * ψ ![x 0, y1]

/-- Equivalence relation generated by global unit phases and all generators of the full
two-ququint Clifford group `Sp(4, 5) ⋉ HW(5)²`: Weyl displacements, `GL(2, 5)` linear coordinate
changes, quadratic phase shears, and partial 1D Fourier transform. -/
inductive CliffordEquiv : (F2 → ℂ) → (F2 → ℂ) → Prop
  | refl (ψ) : CliffordEquiv ψ ψ
  | symm {ψ φ} : CliffordEquiv ψ φ → CliffordEquiv φ ψ
  | trans {ψ φ η} : CliffordEquiv ψ φ → CliffordEquiv φ η → CliffordEquiv ψ η
  | phase (ψ) (c : ℂ) (hc : ‖c‖ = 1) : CliffordEquiv ψ (fun x => c * ψ x)
  | displace (ψ) (r : F4) : CliffordEquiv ψ (QuquintParity.displace r ψ)
  | linear (ψ) (L : F2 ≃ F2) (hadd : ∀ x y, L (x + y) = L x + L y) :
      CliffordEquiv ψ (fun x => ψ (L x))
  | quadShear (ψ) (A B D : ZMod 5) : CliffordEquiv ψ (quadShearUnitary A B D ψ)
  | pft1 (ψ) : CliffordEquiv ψ (pft1Unitary ψ)

private lemma wignerM3_of_perm {ψ φ : F2 → ℂ} (g : F4 ≃ F4)
    (h : ∀ r : F4, wignerVal φ r = wignerVal ψ (g r)) :
    wignerM3 φ = wignerM3 ψ := by
  unfold wignerM3
  congr 1
  exact Fintype.sum_equiv g (fun r => wignerVal φ r ^ 3) (fun r => wignerVal ψ r ^ 3)
    fun r => by rw [h r]

private lemma wignerVal_phase (ψ : F2 → ℂ) (c : ℂ) (hc : ‖c‖ = 1) (r : F4) :
    wignerVal (fun x => c * ψ x) r = wignerVal ψ r := by
  rcases r with ⟨u, v⟩
  rw [wignerVal_eq_explicit, wignerVal_eq_explicit]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have hcc : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hc]; simp
  rw [star_mul]
  calc
    star (ψ x) * star c * QuquintParity.χ (dot (2 • v) (x - u)) * (c * ψ (2 • u - x))
        = (star c * c) * (star (ψ x) * QuquintParity.χ (dot (2 • v) (x - u)) * ψ (2 • u - x)) := by ring
    _ = _ := by rw [hcc, one_mul]

private lemma wignerVal_displace (ψ : F2 → ℂ) (r s : F4) :
    wignerVal (QuquintParity.displace r ψ) s = wignerVal ψ (s + r) := by
  rcases r with ⟨r1, r2⟩
  rcases s with ⟨u, v⟩
  rw [wignerVal_eq_explicit, wignerVal_eq_explicit]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight r1) _ _ fun x => ?_
  simp only [Equiv.coe_addRight, QuquintParity.displace, Prod.fst_add, Prod.snd_add, star_mul]
  change (star (ψ (x + r1)) * star (QuquintRealignment.χ (dot (-r2) x))) *
      QuquintRealignment.χ (dot (2 • v) (x - u)) *
      (QuquintRealignment.χ (dot (-r2) (2 • u - x)) * ψ (2 • u - x + r1)) =
    star (ψ (x + r1)) * QuquintRealignment.χ (dot (2 • (v + r2)) (x + r1 - (u + r1))) *
      ψ (2 • (u + r1) - (x + r1))
  rw [star_chi'']
  have harg : 2 • u - x + r1 = 2 • (u + r1) - (x + r1) := by
    funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  have hph : -dot (-r2) x + dot (2 • v) (x - u) + dot (-r2) (2 • u - x) =
      dot (2 • (v + r2)) (x + r1 - (u + r1)) := by
    simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [harg]
  calc
    star (ψ (x + r1)) * QuquintRealignment.χ (-dot (-r2) x) *
        QuquintRealignment.χ (dot (2 • v) (x - u)) *
        (QuquintRealignment.χ (dot (-r2) (2 • u - x)) * ψ (2 • (u + r1) - (x + r1)))
        = star (ψ (x + r1)) *
            (QuquintRealignment.χ (-dot (-r2) x) * QuquintRealignment.χ (dot (2 • v) (x - u)) *
              QuquintRealignment.χ (dot (-r2) (2 • u - x))) * ψ (2 • (u + r1) - (x + r1)) := by ring
    _ = _ := by rw [← chi_add'', ← chi_add'', hph]

private lemma wignerVal_quadShear (ψ : F2 → ℂ) (A B D : ZMod 5) (r : F4) :
    wignerVal (quadShearUnitary A B D ψ) r =
      wignerVal ψ (r.1, ![r.2 0 + (A * r.1 0 + B * r.1 1), r.2 1 + (B * r.1 0 + D * r.1 1)]) := by
  rcases r with ⟨u, v⟩
  rw [wignerVal_eq_explicit, wignerVal_eq_explicit]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  unfold quadShearUnitary
  rw [star_mul, star_chi'']
  change (star (ψ x) * QuquintRealignment.χ (-(2 * (A * x 0 * x 0 + 2 * B * x 0 * x 1 + D * x 1 * x 1)))) *
      QuquintRealignment.χ (dot (2 • v) (x - u)) *
      (QuquintRealignment.χ (2 * (A * (2 • u - x) 0 * (2 • u - x) 0 +
        2 * B * (2 • u - x) 0 * (2 • u - x) 1 +
        D * (2 • u - x) 1 * (2 • u - x) 1)) * ψ (2 • u - x)) =
    star (ψ x) * QuquintRealignment.χ (dot (2 • ![v 0 + (A * u 0 + B * u 1),
        v 1 + (B * u 0 + D * u 1)]) (x - u)) * ψ (2 • u - x)
  have h5 : (5 : ZMod 5) = 0 := by decide
  have hph : -(2 * (A * x 0 * x 0 + 2 * B * x 0 * x 1 + D * x 1 * x 1)) + dot (2 • v) (x - u) +
      2 * (A * (2 • u - x) 0 * (2 • u - x) 0 + 2 * B * (2 • u - x) 0 * (2 • u - x) 1 +
        D * (2 • u - x) 1 * (2 • u - x) 1) =
      dot (2 • ![v 0 + (A * u 0 + B * u 1), v 1 + (B * u 0 + D * u 1)]) (x - u) := by
    simp only [dot, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination
      (2 * A * u 0 * (u 0 - x 0) + 2 * B * (2 * u 0 * u 1 - u 0 * x 1 - u 1 * x 0) +
       2 * D * u 1 * (u 1 - x 1)) * h5
  calc
    star (ψ x) * QuquintRealignment.χ (-(2 * (A * x 0 * x 0 + 2 * B * x 0 * x 1 + D * x 1 * x 1))) *
        QuquintRealignment.χ (dot (2 • v) (x - u)) *
        (QuquintRealignment.χ (2 * (A * (2 • u - x) 0 * (2 • u - x) 0 +
          2 * B * (2 • u - x) 0 * (2 • u - x) 1 +
          D * (2 • u - x) 1 * (2 • u - x) 1)) * ψ (2 • u - x))
        = star (ψ x) *
            (QuquintRealignment.χ (-(2 * (A * x 0 * x 0 + 2 * B * x 0 * x 1 + D * x 1 * x 1))) *
              QuquintRealignment.χ (dot (2 • v) (x - u)) *
              QuquintRealignment.χ (2 * (A * (2 • u - x) 0 * (2 • u - x) 0 +
                2 * B * (2 • u - x) 0 * (2 • u - x) 1 +
                D * (2 • u - x) 1 * (2 • u - x) 1))) * ψ (2 • u - x) := by ring
    _ = _ := by rw [← chi_add'', ← chi_add'', hph]

private lemma wignerVal_pft1 (ψ : F2 → ℂ) (r : F4) :
    wignerVal (pft1Unitary ψ) r = wignerVal ψ (![r.1 0, -r.2 1], ![r.2 0, r.1 1]) := by
  rcases r with ⟨u, v⟩
  rw [wignerVal_eq_explicit, wignerVal_eq_explicit]
  congr 1
  let s5 : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)
  have hs5_inv_sq : star s5⁻¹ * s5⁻¹ = (1 / 5 : ℂ) := by
    have hs : star s5 = s5 := by simp [s5]
    have hsq : s5 * s5 = 5 := by
      simp only [s5, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    rw [star_inv₀, hs, ← mul_inv, hsq]; norm_num
  let f2e : F2 ≃ ZMod 5 × ZMod 5 :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  have hsum_lhs :
      (∑ x : F2, star (pft1Unitary ψ x) * QuquintParity.χ (dot (2 • v) (x - u)) *
          pft1Unitary ψ (2 • u - x)) =
      ∑ x0 : ZMod 5, ∑ x1 : ZMod 5,
        star (pft1Unitary ψ ![x0, x1]) *
          QuquintRealignment.χ (2 * v 0 * (x0 - u 0) + 2 * v 1 * (x1 - u 1)) *
          pft1Unitary ψ ![2 * u 0 - x0, 2 * u 1 - x1] := by
    rw [← Fintype.sum_prod_type (f := fun p : ZMod 5 × ZMod 5 =>
        star (pft1Unitary ψ ![p.1, p.2]) *
          QuquintRealignment.χ (2 * v 0 * (p.1 - u 0) + 2 * v 1 * (p.2 - u 1)) *
          pft1Unitary ψ ![2 * u 0 - p.1, 2 * u 1 - p.2])]
    refine Fintype.sum_equiv f2e _ _ fun x => ?_
    have heta : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
    have h2u : 2 • u - x = ![2 * u 0 - x 0, 2 * u 1 - x 1] := by
      funext i; fin_cases i <;> simp [nsmul_eq_mul]
    have hdot : dot (2 • v) (x - u) = 2 * v 0 * (x 0 - u 0) + 2 * v 1 * (x 1 - u 1) := by
      simp [dot, Fin.sum_univ_two, nsmul_eq_mul]
    change star (pft1Unitary ψ x) * QuquintRealignment.χ (dot (2 • v) (x - u)) *
        pft1Unitary ψ (2 • u - x) =
      star (pft1Unitary ψ ![x 0, x 1]) *
        QuquintRealignment.χ (2 * v 0 * (x 0 - u 0) + 2 * v 1 * (x 1 - u 1)) *
        pft1Unitary ψ ![2 * u 0 - x 0, 2 * u 1 - x 1]
    rw [heta, h2u, hdot]
  have hsum_rhs :
      (∑ x : F2, star (ψ x) *
          QuquintParity.χ (dot (2 • ![v 0, u 1]) (x - ![u 0, -v 1])) *
          ψ (2 • ![u 0, -v 1] - x)) =
      ∑ x0 : ZMod 5, ∑ y1 : ZMod 5,
        star (ψ ![x0, y1]) *
          QuquintRealignment.χ (2 * v 0 * (x0 - u 0) + 2 * u 1 * (y1 + v 1)) *
          ψ ![2 * u 0 - x0, -(2 * v 1) - y1] := by
    rw [← Fintype.sum_prod_type (f := fun p : ZMod 5 × ZMod 5 =>
        star (ψ ![p.1, p.2]) *
          QuquintRealignment.χ (2 * v 0 * (p.1 - u 0) + 2 * u 1 * (p.2 + v 1)) *
          ψ ![2 * u 0 - p.1, -(2 * v 1) - p.2])]
    refine Fintype.sum_equiv f2e _ _ fun x => ?_
    have heta : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
    have h2u : 2 • ![u 0, -v 1] - x = ![2 * u 0 - x 0, -(2 * v 1) - x 1] := by
      funext i; fin_cases i <;> simp [nsmul_eq_mul]
    have hdot : dot (2 • ![v 0, u 1]) (x - ![u 0, -v 1]) =
        2 * v 0 * (x 0 - u 0) + 2 * u 1 * (x 1 + v 1) := by
      simp [dot, Fin.sum_univ_two, nsmul_eq_mul]
    change star (ψ x) * QuquintRealignment.χ (dot (2 • ![v 0, u 1]) (x - ![u 0, -v 1])) *
        ψ (2 • ![u 0, -v 1] - x) =
      star (ψ ![x 0, x 1]) *
        QuquintRealignment.χ (2 * v 0 * (x 0 - u 0) + 2 * u 1 * (x 1 + v 1)) *
        ψ ![2 * u 0 - x 0, -(2 * v 1) - x 1]
    rw [heta, h2u, hdot]
  rw [hsum_lhs, hsum_rhs]
  refine sum_congr rfl fun x0 _ => ?_
  have hexp (x1 : ZMod 5) :
      star (pft1Unitary ψ ![x0, x1]) *
        QuquintRealignment.χ (2 * v 0 * (x0 - u 0) + 2 * v 1 * (x1 - u 1)) *
        pft1Unitary ψ ![2 * u 0 - x0, 2 * u 1 - x1] =
      (1 / 5 : ℂ) * ∑ y1 : ZMod 5, ∑ z1 : ZMod 5,
        star (ψ ![x0, y1]) * ψ ![2 * u 0 - x0, z1] *
          QuquintRealignment.χ (2 * v 0 * (x0 - u 0) - 2 * v 1 * u 1 - 2 * u 1 * z1) *
          QuquintRealignment.χ ((y1 + z1 + 2 * v 1) * x1) := by
    unfold pft1Unitary
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_mul, star_sum, star_chi'']
    rw [show ((∑ y1 : ZMod 5, star (ψ ![x0, y1]) * QuquintRealignment.χ (-(-(x1 * y1)))) * star s5⁻¹) *
        QuquintRealignment.χ (2 * v 0 * (x0 - u 0) + 2 * v 1 * (x1 - u 1)) *
        (s5⁻¹ * ∑ z1 : ZMod 5, QuquintRealignment.χ (-((2 * u 1 - x1) * z1)) * ψ ![2 * u 0 - x0, z1]) =
        (star s5⁻¹ * s5⁻¹) *
          ((∑ y1 : ZMod 5, star (ψ ![x0, y1]) * QuquintRealignment.χ (x1 * y1)) *
           (∑ z1 : ZMod 5, QuquintRealignment.χ (-((2 * u 1 - x1) * z1)) * ψ ![2 * u 0 - x0, z1]) *
           QuquintRealignment.χ (2 * v 0 * (x0 - u 0) + 2 * v 1 * (x1 - u 1))) by
      simp only [neg_neg]; ring, hs5_inv_sq]
    congr 1
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun y1 _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun z1 _ => ?_
    have hph : x1 * y1 + -((2 * u 1 - x1) * z1) + (2 * v 0 * (x0 - u 0) + 2 * v 1 * (x1 - u 1)) =
        (2 * v 0 * (x0 - u 0) - 2 * v 1 * u 1 - 2 * u 1 * z1) + (y1 + z1 + 2 * v 1) * x1 := by ring
    calc
      star (ψ ![x0, y1]) * QuquintRealignment.χ (x1 * y1) *
          (QuquintRealignment.χ (-((2 * u 1 - x1) * z1)) * ψ ![2 * u 0 - x0, z1]) *
          QuquintRealignment.χ (2 * v 0 * (x0 - u 0) + 2 * v 1 * (x1 - u 1))
          = star (ψ ![x0, y1]) * ψ ![2 * u 0 - x0, z1] *
              (QuquintRealignment.χ (x1 * y1) * QuquintRealignment.χ (-((2 * u 1 - x1) * z1)) *
                QuquintRealignment.χ (2 * v 0 * (x0 - u 0) + 2 * v 1 * (x1 - u 1))) := by ring
      _ = _ := by rw [← chi_add'', ← chi_add'', hph, chi_add'']; ring
  simp_rw [hexp, ← mul_sum]
  rw [sum_comm]
  have hinner (y1 : ZMod 5) :
      (∑ x1 : ZMod 5, ∑ z1 : ZMod 5,
        star (ψ ![x0, y1]) * ψ ![2 * u 0 - x0, z1] *
          QuquintRealignment.χ (2 * v 0 * (x0 - u 0) - 2 * v 1 * u 1 - 2 * u 1 * z1) *
          QuquintRealignment.χ ((y1 + z1 + 2 * v 1) * x1)) =
      5 * (star (ψ ![x0, y1]) *
        QuquintRealignment.χ (2 * v 0 * (x0 - u 0) + 2 * u 1 * (y1 + v 1)) *
        ψ ![2 * u 0 - x0, -(2 * v 1) - y1]) := by
    rw [sum_comm]
    have hz (z1 : ZMod 5) :
        (∑ x1 : ZMod 5,
          star (ψ ![x0, y1]) * ψ ![2 * u 0 - x0, z1] *
            QuquintRealignment.χ (2 * v 0 * (x0 - u 0) - 2 * v 1 * u 1 - 2 * u 1 * z1) *
            QuquintRealignment.χ ((y1 + z1 + 2 * v 1) * x1)) =
        if z1 = -(2 * v 1) - y1 then
          5 * (star (ψ ![x0, y1]) * ψ ![2 * u 0 - x0, z1] *
            QuquintRealignment.χ (2 * v 0 * (x0 - u 0) - 2 * v 1 * u 1 - 2 * u 1 * z1))
        else 0 := by
      rw [← mul_sum, sum_chi_zmod'']
      have hiff : y1 + z1 + 2 * v 1 = 0 ↔ z1 = -(2 * v 1) - y1 := by
        constructor <;> (intro h; linear_combination h)
      by_cases h : z1 = -(2 * v 1) - y1
      · rw [if_pos (hiff.mpr h), if_pos h]; ring
      · rw [if_neg (fun h0 => h (hiff.mp h0)), if_neg h, mul_zero]
    simp_rw [hz]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    have hph : 2 * v 0 * (x0 - u 0) - 2 * v 1 * u 1 - 2 * u 1 * (-(2 * v 1) - y1) =
        2 * v 0 * (x0 - u 0) + 2 * u 1 * (y1 + v 1) := by ring
    rw [hph]; ring
  simp_rw [hinner, ← mul_sum, ← mul_assoc]
  norm_num

private lemma wignerVal_linear (ψ : F2 → ℂ) (L : F2 ≃ F2) (hadd : ∀ x y, L (x + y) = L x + L y) :
    ∃ g : F4 ≃ F4, ∀ r : F4, wignerVal (fun x => ψ (L x)) r = wignerVal ψ (g r) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let a := L (Pi.single 0 1) 0
  let b := L (Pi.single 1 1) 0
  let c := L (Pi.single 0 1) 1
  let d := L (Pi.single 1 1) 1
  have h0 : L 0 = 0 := by
    have := hadd 0 0; rw [add_zero] at this
    exact add_left_cancel (a := L 0) (by rw [add_zero]; exact this.symm)
  have hLeq (x : F2) : L x = ![a * x 0 + b * x 1, c * x 0 + d * x 1] := by
    have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
      funext i; fin_cases i <;> simp
    have hsmul (t : ZMod 5) (y : F2) : L (t • y) = t • L y := by
      have hn : ∀ n : ℕ, L (n • y) = n • L y := by
        intro n; induction n with
        | zero => simp [h0]
        | succ k ih => rw [succ_nsmul, succ_nsmul, hadd, ih]
      have hcast (z : F2) : (t.val : ℕ) • z = t • z := by
        funext i; simp only [Pi.smul_apply]
        simp only [nsmul_eq_mul, smul_eq_mul, ZMod.natCast_zmod_val]
      rw [← hcast y, ← hcast (L y), hn t.val]
    conv_lhs => rw [hx, hadd, hsmul, hsmul]
    funext i; fin_cases i <;> simp [a, b, c, d, mul_comm]
  have hdet : a * d - b * c ≠ 0 := by
    intro hd
    by_cases ha0 : a = 0 ∧ b = 0
    · by_cases hc : c = 0
      · have : L ![1, 0] = L 0 := by rw [hLeq, h0]; funext i; fin_cases i <;> simp [ha0.1, ha0.2, hc]
        have h1 := congrFun (L.injective this) 0; simp at h1
      · let w : F2 := ![d, -c]
        have hw0 : w ≠ 0 := fun e => hc (by have := congrFun e 1; simpa [w] using this)
        have : L w = L 0 := by
          rw [hLeq, h0]; funext i; fin_cases i <;> simp [w, ha0.1, ha0.2]; ring
        exact hw0 (L.injective this)
    · let w : F2 := ![b, -a]
      have hw0 : w ≠ 0 := by
        intro e; apply ha0
        exact ⟨neg_eq_zero.mp (by simpa [w] using congrFun e 1), by simpa [w] using congrFun e 0⟩
      have : L w = L 0 := by
        rw [hLeq, h0]; funext i; fin_cases i <;> simp [w]
        · ring
        · linear_combination -hd
      exact hw0 (L.injective this)
  have hinv : (a * d - b * c) * (a * d - b * c)⁻¹ = 1 := mul_inv_cancel₀ hdet
  let W : F2 ≃ F2 :=
    { toFun := fun v => ![(d * v 0 - c * v 1) * (a * d - b * c)⁻¹, (-b * v 0 + a * v 1) * (a * d - b * c)⁻¹]
      invFun := fun w => ![a * w 0 + c * w 1, b * w 0 + d * w 1]
      left_inv := fun v => by
        funext i; fin_cases i
        · change a * ((d * v 0 - c * v 1) * (a * d - b * c)⁻¹) +
            c * ((-b * v 0 + a * v 1) * (a * d - b * c)⁻¹) = v 0
          linear_combination v 0 * hinv
        · change b * ((d * v 0 - c * v 1) * (a * d - b * c)⁻¹) +
            d * ((-b * v 0 + a * v 1) * (a * d - b * c)⁻¹) = v 1
          linear_combination v 1 * hinv
      right_inv := fun w => by
        funext i; fin_cases i
        · change (d * (a * w 0 + c * w 1) - c * (b * w 0 + d * w 1)) * (a * d - b * c)⁻¹ = w 0
          linear_combination w 0 * hinv
        · change (-b * (a * w 0 + c * w 1) + a * (b * w 0 + d * w 1)) * (a * d - b * c)⁻¹ = w 1
          linear_combination w 1 * hinv }
  have hdual (v x : F2) : dot (W v) (L x) = dot v x := by
    rw [hLeq]
    simp only [W, Equiv.coe_fn_mk, dot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (v 0 * x 0 + v 1 * x 1) * hinv
  have hsub (x y : F2) : L (x - y) = L x - L y := by
    have := hadd (x - y) y; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
  have h2 (u : F2) : L (2 • u) = 2 • L u := by rw [two_nsmul, two_nsmul, hadd]
  refine ⟨L.prodCongr W, fun ⟨u, v⟩ => ?_⟩
  rw [wignerVal_eq_explicit, wignerVal_eq_explicit]
  congr 1
  refine Fintype.sum_equiv L _ _ fun x => ?_
  simp only [Equiv.prodCongr_apply, Prod.map_apply]
  have hdot : dot (2 • v) (x - u) = dot (2 • W v) (L x - L u) := by
    rw [← hsub, two_nsmul, two_nsmul]
    simp only [dot, Fin.sum_univ_two, Pi.add_apply]
    have hd := hdual v (x - u)
    simp only [dot, Fin.sum_univ_two] at hd
    linear_combination -2 * hd
  rw [hdot, hsub, h2]

/-- The Wigner cubic moment `wignerM3 ψ = Tr(C³)` is strictly invariant under the full two-ququint
Clifford group `U(1) · (Sp(4, 5) ⋉ HW(5)²)`. -/
theorem CliffordEquiv.wignerM3_eq {ψ φ : F2 → ℂ} (h : CliffordEquiv ψ φ) :
    wignerM3 ψ = wignerM3 φ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | phase ψ c hc => exact (wignerM3_of_perm (Equiv.refl F4) (wignerVal_phase ψ c hc)).symm
  | displace ψ r => exact (wignerM3_of_perm (Equiv.addRight r) (wignerVal_displace ψ r)).symm
  | linear ψ L hadd =>
      obtain ⟨g, hg⟩ := wignerVal_linear ψ L hadd
      exact (wignerM3_of_perm g hg).symm
  | quadShear ψ A B D =>
      let g : F4 ≃ F4 :=
        { toFun := fun p => (p.1, ![p.2 0 + (A * p.1 0 + B * p.1 1), p.2 1 + (B * p.1 0 + D * p.1 1)])
          invFun := fun p => (p.1, ![p.2 0 - (A * p.1 0 + B * p.1 1), p.2 1 - (B * p.1 0 + D * p.1 1)])
          left_inv := fun ⟨u, v⟩ => Prod.ext rfl (by funext i; fin_cases i <;> simp)
          right_inv := fun ⟨u, v⟩ => Prod.ext rfl (by funext i; fin_cases i <;> simp) }
      exact (wignerM3_of_perm g (wignerVal_quadShear ψ A B D)).symm
  | pft1 ψ =>
      let g : F4 ≃ F4 :=
        { toFun := fun p => (![p.1 0, -p.2 1], ![p.2 0, p.1 1])
          invFun := fun p => (![p.1 0, p.2 1], ![p.2 0, -p.1 1])
          left_inv := fun ⟨u, v⟩ => Prod.ext (by funext i; fin_cases i <;> simp)
            (by funext i; fin_cases i <;> simp)
          right_inv := fun ⟨u, v⟩ => Prod.ext (by funext i; fin_cases i <;> simp)
            (by funext i; fin_cases i <;> simp) }
      exact (wignerM3_of_perm g (wignerVal_pft1 ψ)).symm

/-- Headline theorem: `splitAlltop` and `irredCubic` are two **Clifford-inequivalent** normalized
two-ququint pure states that both attain exact stabilizer purity `49 / 625`. -/
theorem splitAlltop_not_cliffordEquiv_irredCubic :
    IsNormalized splitAlltop ∧
    IsNormalized irredCubic ∧
    purity splitAlltop = 49 / 625 ∧
    purity irredCubic = 49 / 625 ∧
    ¬ CliffordEquiv splitAlltop irredCubic := by
  refine ⟨isNormalized_cubicState 1 0 1 0, isNormalized_cubicState 1 1 1 3,
    purity_splitAlltop, purity_irredCubic, fun h => ?_⟩
  have hm := h.wignerM3_eq
  rw [wignerM3_splitAlltop, wignerM3_irredCubic] at hm
  norm_num at hm

end
end QuquintCubicMinimizers
