import CubicMinimizers

/-!
# Even-Weil `13 × 13` Gram matrix, exact Welch deficit, Lagrangian bounds, and flat-state rigidity
Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh).

Constructs the `25 × 13` even-pair amplitude matrix `weilV ψ` and its `13 × 13` Hermitian
positive-semidefinite Gram matrix `weilGram ψ = (weilV ψ)ᴴ * weilV ψ`, corresponding to the
13-dimensional even Weil irrep of `Sp(4, 𝔽₅)` on `U (|ψ⟩ ⊗ |ψ⟩)`.

Main verified theorems:
1. **Exact Gram representation of stabilizer purity (`weilGram_posSemidef`, `weilGram_trace`,
   `weilGram_trace_sq`)**:
   - `weilGram ψ` is `13 × 13` Hermitian positive semidefinite;
   - `Tr(weilGram ψ) = 1` for every normalized `ψ`;
   - `Tr((weilGram ψ)²) = purity ψ` **with exact equality** (not merely a lower bound).
2. **Exact Welch deficit and sharp `13`-dimensional eigenvalue envelope
   (`purity_sub_welch_eq_sum_weilEv_sq`, `purity_ge_one_thirteenth`, `weilEv_window_of_lt_49_625`)**:
   - `purity ψ - 1 / 13 = ∑ k : Fin 13, (weilEv ψ k - 1 / 13) ^ 2 ≥ 0`;
   - every strict violation `purity ψ < 49 / 625` forces EVERY eigenvalue into the sharp open window
     `1 / 25 < weilEv ψ k < 37 / 325` (`|weilEv ψ k - 1 / 13| < 12 / 325`).
3. **Universal even-kernel Rayleigh bounds and simultaneous `125`-Lagrangian collision envelope
   (`evenKernel_bounds_of_lt_49_625`, `collision_and_autocorr_bounds_of_lt_49_625`,
   `quadraticLagrangian_collision_bounds_of_lt_49_625`, `fourier_collision_bounds_of_lt_49_625`)**:
   - For every even unit kernel `α : F2 → ℂ` (`∀ i, α (-i) = α i`, `∑ i, ‖α i‖² = 1`),
     `purity ψ < 49 / 625` forces `1 / 25 < ∑ x, ‖∑ i, α i * ψ (x + i) * ψ (x - i)‖² < 37 / 325`.
   - Simultaneously yields `1 / 25 < c < 37 / 325`, `1 / 50 < C(u) < 37 / 650` (`u ≠ 0`),
     and `1 / 25 < c_q(ψ) < 37 / 325` for all `125` quadratic-shear Fourier Lagrangians
     (including the standard 2D Fourier transform `FT ψ`).
4. **Dual `25 × 25` Gram upper bound and probability self-convolution cap
   (`dual_gram_lt_37_325_of_lt_49_625`, `selfConv_lt_37_325_of_lt_49_625`)**:
   - For every unit vector `w : F2 → ℂ`, `‖(weilV ψ)ᴴ *ᵥ w‖² < 37 / 325`;
   - in particular, the probability self-convolution satisfies
     `∀ s : F2, ∑ a : F2, ‖ψ a‖² * ‖ψ (s - a)‖² < 37 / 325`.
5. **Exact flat-state purity lower bound and sharp spectral rigidity
   (`purity_ge_49_625_of_flat`, `weilGram_eq_diagonal_of_flat_49_625`,
   `weilGram_splitAlltop_eq_diagonal`, `weilGram_irredCubic_eq_diagonal`)**:
   - Every flat-amplitude state (`∀ x, ‖ψ x‖² = 1 / 25`) obeys `49 / 625 ≤ purity ψ`, with
     equality iff `weilGram ψ = diag(1 / 25, 2 / 25, ..., 2 / 25)`.
   - Both Clifford-inequivalent cubic minimizers `splitAlltop` and `irredCubic` attain
     `weilGram = diag(1 / 25, 2 / 25, ..., 2 / 25)`, proving the lower endpoint `1 / 25` of
     `weilEv_window_of_lt_49_625` is exactly sharp.
-/

open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintBipartite QuquintParity QuquintRealignment
  QuquintWignerMoments QuquintCubicMinimizers Finset
open scoped Matrix ComplexOrder

namespace QuquintWeilGram
noncomputable section

/-- The `12` nonzero representatives of `F2 / {±1}`. -/
def posRep : Fin 12 → F2
  | 0  => ![0, 1]
  | 1  => ![0, 2]
  | 2  => ![1, 0]
  | 3  => ![1, 1]
  | 4  => ![1, 2]
  | 5  => ![1, 3]
  | 6  => ![1, 4]
  | 7  => ![2, 0]
  | 8  => ![2, 1]
  | 9  => ![2, 2]
  | 10 => ![2, 3]
  | 11 => ![2, 4]

/-- The `13` representatives of `F2 / {±1}`, with index `0` representing `0 : F2`. -/
def halfRep : Fin 13 → F2
  | 0  => ![0, 0]
  | ⟨k + 1, hk⟩ => posRep ⟨k, by omega⟩

/-- Weight `1` on `k = 0` and `√2` on the `12` nonzero pairs `k ≠ 0`. -/
def halfWeight (k : Fin 13) : ℝ :=
  if k = 0 then 1 else Real.sqrt 2

/-- Squared weight `1` on `k = 0` and `2` on the `12` nonzero pairs `k ≠ 0`. -/
def halfWeightSq (k : Fin 13) : ℝ :=
  if k = 0 then 1 else 2

/-- The `25 × 13` even-pair amplitude matrix `V ψ x k = wt k * ψ(x + rep k) * ψ(x - rep k)`. -/
def weilV (ψ : F2 → ℂ) : Matrix F2 (Fin 13) ℂ :=
  fun x k => (halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k)

/-- The `13 × 13` Hermitian positive-semidefinite even-Weil Gram matrix `H ψ = Vᴴ V`. -/
def weilGram (ψ : F2 → ℂ) : Matrix (Fin 13) (Fin 13) ℂ :=
  (weilV ψ)ᴴ * weilV ψ

/-- Eigenvalues of the `13 × 13` even-Weil Gram matrix `weilGram ψ`. -/
def weilEv (ψ : F2 → ℂ) : Fin 13 → ℝ :=
  (Matrix.posSemidef_conjTranspose_mul_self (weilV ψ)).isHermitian.eigenvalues

private lemma zmod5_five : (5 : ZMod 5) = 0 := by decide
private lemma zmod5_six : (6 : ZMod 5) = 1 := by decide
private lemma zmod5_ten : (10 : ZMod 5) = 0 := by decide
private lemma zmod5_twelve : (12 : ZMod 5) = 2 := by decide

private lemma halfWeight_sq (k : Fin 13) : halfWeight k ^ 2 = halfWeightSq k := by
  unfold halfWeight halfWeightSq
  split_ifs
  · norm_num
  · exact Real.sq_sqrt (by norm_num)

private lemma halfWeight_nonneg (k : Fin 13) : 0 ≤ halfWeight k := by
  unfold halfWeight
  split_ifs
  · norm_num
  · exact Real.sqrt_nonneg 2

private lemma halfRep_zero : halfRep 0 = 0 := by
  ext i; fin_cases i <;> rfl

private def decodeF2 : Option (Fin 12 × Bool) → F2
  | none => ![0, 0]
  | some (j, false) => posRep j
  | some (j, true) => -posRep j

private def encodeF2 (x : F2) : Option (Fin 12 × Bool) :=
  match x 0, x 1 with
  | 0, 0 => none
  | 0, 1 => some (0, false)
  | 0, 2 => some (1, false)
  | 0, 3 => some (1, true)
  | 0, 4 => some (0, true)
  | 1, 0 => some (2, false)
  | 1, 1 => some (3, false)
  | 1, 2 => some (4, false)
  | 1, 3 => some (5, false)
  | 1, 4 => some (6, false)
  | 2, 0 => some (7, false)
  | 2, 1 => some (8, false)
  | 2, 2 => some (9, false)
  | 2, 3 => some (10, false)
  | 2, 4 => some (11, false)
  | 3, 0 => some (7, true)
  | 3, 1 => some (11, true)
  | 3, 2 => some (10, true)
  | 3, 3 => some (9, true)
  | 3, 4 => some (8, true)
  | 4, 0 => some (2, true)
  | 4, 1 => some (6, true)
  | 4, 2 => some (5, true)
  | 4, 3 => some (4, true)
  | 4, 4 => some (3, true)

private lemma decode_encode (x : F2) : decodeF2 (encodeF2 x) = x := by
  have h : ∀ a b : ZMod 5, decodeF2 (encodeF2 ![a, b]) = ![a, b] := by decide
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx]; exact h (x 0) (x 1)

private lemma encode_decode (p : Option (Fin 12 × Bool)) : encodeF2 (decodeF2 p) = p := by
  decide +revert

private def equivF2Half : Option (Fin 12 × Bool) ≃ F2 where
  toFun := decodeF2
  invFun := encodeF2
  left_inv := encode_decode
  right_inv := decode_encode

/-- Exact reduction of any even sum over `F2` (`f (-i) = f i`) to a weighted `Fin 13` sum. -/
private lemma sum_F2_even_real (f : F2 → ℝ) (heven : ∀ i : F2, f (-i) = f i) :
    (∑ i : F2, f i) = ∑ k : Fin 13, halfWeightSq k * f (halfRep k) := by
  rw [← Equiv.sum_comp equivF2Half f]
  rw [Fintype.sum_option]
  rw [Fintype.sum_prod_type]
  have hbool (j : Fin 12) :
      (∑ b : Bool, f (equivF2Half (some (j, b)))) = 2 * f (posRep j) := by
    simp only [Fintype.sum_bool, equivF2Half, Equiv.coe_fn_mk, decodeF2]
    rw [heven (posRep j)]; ring
  simp_rw [hbool]
  conv_rhs => rw [Fin.sum_univ_succ]
  have h0 : equivF2Half none = halfRep 0 := rfl
  have hw0 : halfWeightSq 0 = 1 := rfl
  rw [h0, hw0, one_mul]
  congr 1

private lemma sum_F2_even_complex (f : F2 → ℂ) (heven : ∀ i : F2, f (-i) = f i) :
    (∑ i : F2, f i) = ∑ k : Fin 13, (halfWeightSq k : ℂ) * f (halfRep k) := by
  rw [← Equiv.sum_comp equivF2Half f]
  rw [Fintype.sum_option]
  rw [Fintype.sum_prod_type]
  have hbool (j : Fin 12) :
      (∑ b : Bool, f (equivF2Half (some (j, b)))) = 2 * f (posRep j) := by
    simp only [Fintype.sum_bool, equivF2Half, Equiv.coe_fn_mk, decodeF2]
    rw [heven (posRep j)]; ring
  simp_rw [hbool]
  conv_rhs => rw [Fin.sum_univ_succ]
  have h0 : equivF2Half none = halfRep 0 := rfl
  have hw0 : (halfWeightSq 0 : ℂ) = 1 := by simp [halfWeightSq]
  rw [h0, hw0, one_mul]
  congr 1

private def sumDiffEquiv : F2 × F2 ≃ F2 × F2 where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun q := ((3 : ZMod 5) • (q.1 + q.2), (3 : ZMod 5) • (q.1 - q.2))
  left_inv p := by
    ext i <;> (simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring_nf; simp [zmod5_six])
  right_inv q := by
    ext i <;> (simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring_nf; simp [zmod5_six])

private def diffSumEquiv : F2 × F2 ≃ F2 × F2 where
  toFun p := (p.1 - p.2, p.1 + p.2)
  invFun q := ((3 : ZMod 5) • (q.2 + q.1), (3 : ZMod 5) • (q.2 - q.1))
  left_inv p := by
    ext i <;> (simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring_nf; simp [zmod5_six])
  right_inv q := by
    ext i <;> (simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring_nf; simp [zmod5_six])

private lemma omega_pow_five_wg : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma norm_omega_wg : ‖ω‖ = 1 := by
  unfold ω
  have h : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma chi_add_wg (a b : ZMod 5) : QuquintRealignment.χ (a + b) =
    QuquintRealignment.χ a * QuquintRealignment.χ b := by
  unfold QuquintRealignment.χ
  rw [ZMod.val_add, ← pow_add]
  have hdiv : a.val + b.val = 5 * ((a.val + b.val) / 5) + (a.val + b.val) % 5 :=
    (Nat.div_add_mod (a.val + b.val) 5).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, omega_pow_five_wg, one_pow, one_mul]

private lemma chi_zero_wg : QuquintRealignment.χ 0 = 1 := by simp [QuquintRealignment.χ]

private lemma norm_chi_wg (a : ZMod 5) : ‖QuquintRealignment.χ a‖ = 1 := by
  simp [QuquintRealignment.χ, norm_omega_wg]

private lemma star_chi_wg (a : ZMod 5) : star (QuquintRealignment.χ a) = QuquintRealignment.χ (-a) := by
  have h1 : QuquintRealignment.χ a * star (QuquintRealignment.χ a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_chi_wg]; simp
  have h2 : QuquintRealignment.χ a * QuquintRealignment.χ (-a) = 1 := by
    rw [← chi_add_wg, add_neg_cancel, chi_zero_wg]
  have hne : QuquintRealignment.χ a ≠ 0 := by
    intro h0; have := norm_chi_wg a; simp [h0] at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma chi_ne_one_wg {a : ZMod 5} (ha : a ≠ 0) : QuquintRealignment.χ a ≠ 1 := by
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
  have hlt : a.val < 5 := ZMod.val_lt a
  have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha ((ZMod.val_eq_zero a).mp h))
  omega

private lemma sum_chi_zmod5 (a : ZMod 5) :
    (∑ t : ZMod 5, QuquintRealignment.χ (a * t)) = if a = 0 then 5 else 0 := by
  split_ifs with ha
  · subst ha; simp [chi_zero_wg]
  · have hshift : QuquintRealignment.χ a * (∑ t : ZMod 5, QuquintRealignment.χ (a * t)) =
        ∑ t : ZMod 5, QuquintRealignment.χ (a * t) := by
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) _ _ fun t => ?_
      change QuquintRealignment.χ a * QuquintRealignment.χ (a * t) = QuquintRealignment.χ (a * (t + 1))
      rw [mul_add, mul_one, chi_add_wg]; ring
    have hsub : (QuquintRealignment.χ a - 1) * (∑ t : ZMod 5, QuquintRealignment.χ (a * t)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (chi_ne_one_wg ha))

private lemma sum_chi_dot_F2 (d : F2) :
    (∑ v : F2, QuquintRealignment.χ (dot v d)) = if d = 0 then 25 else 0 := by
  have heq : (∑ v : F2, QuquintRealignment.χ (dot v d)) =
      (∑ v0 : ZMod 5, QuquintRealignment.χ (d 0 * v0)) *
      (∑ v1 : ZMod 5, QuquintRealignment.χ (d 1 * v1)) := by
    rw [sum_mul]
    simp_rw [mul_sum]
    rw [← Fintype.sum_prod_type']
    let e : ZMod 5 × ZMod 5 ≃ F2 :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun v => (v 0, v 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun v => by ext i; fin_cases i <;> rfl }
    refine (Fintype.sum_equiv e _ _ fun p => ?_).symm
    simp only [e, Equiv.coe_fn_mk, dot, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, chi_add_wg]
    ring_nf
  rw [heq, sum_chi_zmod5, sum_chi_zmod5]
  by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0
  · have hd : d = 0 := by ext i; fin_cases i <;> assumption
    rw [if_pos h0, if_pos h1, if_pos hd]; norm_num
  · have hd : d ≠ 0 := fun h => h1 (by simp [h])
    rw [if_neg h1, mul_zero, if_neg hd]
  · have hd : d ≠ 0 := fun h => h0 (by simp [h])
    rw [if_neg h0, zero_mul, if_neg hd]
  · have hd : d ≠ 0 := fun h => h0 (by simp [h])
    rw [if_neg h0, zero_mul, if_neg hd]

private lemma dot_add_right_wg (v x y : F2) : dot v (x + y) = dot v x + dot v y := by
  simp only [dot, Fin.sum_univ_two, Pi.add_apply]; ring

private lemma dot_sub_right_wg (v x y : F2) : dot v (x - y) = dot v x - dot v y := by
  simp only [dot, Fin.sum_univ_two, Pi.sub_apply]; ring

private lemma dot_neg_right_wg (v x : F2) : dot v (-x) = -dot v x := by
  simp only [dot, Fin.sum_univ_two, Pi.neg_apply]; ring

/-- Parseval identity expressing `purity ψ` as the squared rectangle sum `∑ u, ∑ w, ‖R u w‖²`. -/
theorem purity_eq_sum_rect_sq (ψ : F2 → ℂ) :
    purity ψ = ∑ u : F2, ∑ w : F2,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
  have hrow (u : F2) :
      (∑ v : F2, ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4) =
      25 * ∑ w : F2,
        ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 := by
    let g : F2 → ℂ := fun x => star (ψ (x + u)) * ψ x
    let S : F2 → ℂ := fun w => ∑ x : F2, g (x + w) * star (g x)
    have hpt (v : F2) :
        (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2 : ℂ) =
        ∑ w : F2, S w * QuquintRealignment.χ (dot v w) := by
      have hterm : (∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x) =
          ∑ x : F2, g x * QuquintRealignment.χ (dot v x) :=
        sum_congr rfl fun x _ => by simp only [g, QuquintRealignment.χ]; ring
      rw [hterm, ← Complex.mul_conj', ← Complex.star_def, star_sum, sum_mul]
      simp_rw [mul_sum, star_mul, star_chi_wg]
      have hreidx :
          (∑ x : F2, ∑ y : F2, (g x * QuquintRealignment.χ (dot v x)) *
            (QuquintRealignment.χ (-dot v y) * star (g y))) =
          ∑ w : F2, ∑ y : F2, (g (y + w) * star (g y)) * QuquintRealignment.χ (dot v w) := by
        rw [sum_comm]
        have hinner (y : F2) :
            (∑ x : F2, (g x * QuquintRealignment.χ (dot v x)) *
              (QuquintRealignment.χ (-dot v y) * star (g y))) =
            ∑ w : F2, (g (y + w) * star (g y)) * QuquintRealignment.χ (dot v w) := by
          refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun w => ?_).symm
          change (g (y + w) * star (g y)) * QuquintRealignment.χ (dot v w) =
            (g (y + w) * QuquintRealignment.χ (dot v (y + w))) *
              (QuquintRealignment.χ (-dot v y) * star (g y))
          have hch : QuquintRealignment.χ (dot v (y + w)) * QuquintRealignment.χ (-dot v y) =
              QuquintRealignment.χ (dot v w) := by
            rw [← chi_add_wg, dot_add_right_wg]; ring_nf
          symm
          calc
            (g (y + w) * QuquintRealignment.χ (dot v (y + w))) *
                (QuquintRealignment.χ (-dot v y) * star (g y))
                = (g (y + w) * star (g y)) *
                  (QuquintRealignment.χ (dot v (y + w)) * QuquintRealignment.χ (-dot v y)) := by ring
            _ = (g (y + w) * star (g y)) * QuquintRealignment.χ (dot v w) := by rw [hch]
        simp_rw [hinner]
        exact sum_comm
      rw [hreidx]
      exact sum_congr rfl fun w _ => by rw [← sum_mul]
    have hC :
        (∑ v : F2, (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4 : ℂ)) =
        (25 : ℂ) * ∑ w : F2, (‖S w‖ ^ 2 : ℂ) := by
      have h4 (v : F2) :
          (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4 : ℂ) =
          (∑ w : F2, S w * QuquintRealignment.χ (dot v w)) *
          star (∑ w : F2, S w * QuquintRealignment.χ (dot v w)) := by
        rw [← hpt v, Complex.star_def, map_pow, Complex.conj_ofReal]
        ring
      simp_rw [h4, star_sum, sum_mul, mul_sum, star_mul, star_chi_wg]
      rw [sum_comm]
      have hswap :
          (∑ w₁ : F2, ∑ v : F2, ∑ w₂ : F2,
            S w₁ * QuquintRealignment.χ (dot v w₁) *
              (QuquintRealignment.χ (-dot v w₂) * star (S w₂))) =
          ∑ w₁ : F2, ∑ w₂ : F2,
            S w₁ * star (S w₂) * (∑ v : F2, QuquintRealignment.χ (dot v (w₁ - w₂))) := by
        refine sum_congr rfl fun w₁ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun w₂ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        have hch : QuquintRealignment.χ (dot v w₁) * QuquintRealignment.χ (-dot v w₂) =
            QuquintRealignment.χ (dot v (w₁ - w₂)) := by
          rw [← chi_add_wg, dot_sub_right_wg, sub_eq_add_neg]
        calc
          S w₁ * QuquintRealignment.χ (dot v w₁) * (QuquintRealignment.χ (-dot v w₂) * star (S w₂))
              = S w₁ * star (S w₂) * (QuquintRealignment.χ (dot v w₁) * QuquintRealignment.χ (-dot v w₂)) := by ring
          _ = S w₁ * star (S w₂) * QuquintRealignment.χ (dot v (w₁ - w₂)) := by rw [hch]
      rw [hswap]
      simp_rw [sum_chi_dot_F2]
      have hdiag (w₁ : F2) :
          (∑ w₂ : F2, S w₁ * star (S w₂) * (if w₁ - w₂ = 0 then (25 : ℂ) else 0)) =
          25 * (‖S w₁‖ ^ 2 : ℂ) := by
        rw [Finset.sum_eq_single w₁]
        · simp only [sub_self, ↓reduceIte]
          rw [Complex.star_def, Complex.mul_conj']; ring
        · intro w₂ _ hne
          have hsub : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne.symm
          simp [hsub]
        · intro h; exact absurd (mem_univ w₁) h
      simp_rw [hdiag]
    have hR := congrArg Complex.re hC
    simp only [Complex.re_sum, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, ← Complex.ofReal_pow, Complex.ofReal_re] at hR
    have hSeq (w : F2) :
        S w = ∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x)) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [g, star_mul, star_star]; ring
    simp_rw [hSeq] at hR
    exact hR
  unfold purity
  simp_rw [hrow, ← mul_sum]
  ring

/-! ### 1. Exact PSD Gram representation of `purity ψ` -/

theorem weilGram_posSemidef (ψ : F2 → ℂ) : (weilGram ψ).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (weilV ψ)

theorem weilGram_isHermitian (ψ : F2 → ℂ) : (weilGram ψ).IsHermitian :=
  (weilGram_posSemidef ψ).isHermitian

theorem weilGram_trace (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ((weilGram ψ).trace).re = 1 := by
  have hdiag (k : Fin 13) :
      ((weilGram ψ) k k).re =
      halfWeightSq k * ∑ x : F2, ‖ψ (x + halfRep k)‖ ^ 2 * ‖ψ (x - halfRep k)‖ ^ 2 := by
    simp only [weilGram, Matrix.mul_apply, Matrix.conjTranspose_apply, weilV,
      Complex.re_sum]
    have hpt (x : F2) :
        (star ((halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k)) *
          ((halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k))).re =
        halfWeightSq k * (‖ψ (x + halfRep k)‖ ^ 2 * ‖ψ (x - halfRep k)‖ ^ 2) := by
      have h1 : star ((halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k)) *
          ((halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k)) =
          ((‖(halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [h1, Complex.ofReal_re, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (halfWeight_nonneg k)]
      rw [mul_pow, mul_pow, halfWeight_sq k, mul_assoc]
    simp_rw [hpt, ← mul_sum]
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply]
  simp_rw [hdiag]
  have heven : ∀ i : F2,
      (∑ x : F2, ‖ψ (x + -i)‖ ^ 2 * ‖ψ (x - -i)‖ ^ 2) =
      ∑ x : F2, ‖ψ (x + i)‖ ^ 2 * ‖ψ (x - i)‖ ^ 2 := fun i =>
    sum_congr rfl fun x _ => by rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring
  rw [← sum_F2_even_real (fun i => ∑ x : F2, ‖ψ (x + i)‖ ^ 2 * ‖ψ (x - i)‖ ^ 2) heven]
  rw [sum_comm, ← Fintype.sum_prod_type']
  have hsd := Equiv.sum_comp sumDiffEquiv (fun q : F2 × F2 => ‖ψ q.1‖ ^ 2 * ‖ψ q.2‖ ^ 2)
  change (∑ p : F2 × F2, ‖ψ (p.1 + p.2)‖ ^ 2 * ‖ψ (p.1 - p.2)‖ ^ 2) =
      ∑ q : F2 × F2, ‖ψ q.1‖ ^ 2 * ‖ψ q.2‖ ^ 2 at hsd
  rw [hsd, Fintype.sum_prod_type]
  change (∑ x : F2, ∑ y : F2, ‖ψ x‖ ^ 2 * ‖ψ y‖ ^ 2) = 1
  have hn' : (∑ x : F2, ‖ψ x‖ ^ 2) = 1 := hn
  simp_rw [← mul_sum, hn', mul_one]
  exact hn'

/-- Exact Frobenius-norm-squared identity: `Tr((weilGram ψ)²) = purity ψ`. -/
theorem weilGram_trace_sq (ψ : F2 → ℂ) :
    ((weilGram ψ * weilGram ψ).trace).re = purity ψ := by
  have htr : ((weilGram ψ * weilGram ψ).trace).re =
      ∑ a : Fin 13, ∑ b : Fin 13, ‖(weilGram ψ) a b‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine sum_congr rfl fun b _ => ?_
    have hba : (weilGram ψ) b a = star ((weilGram ψ) a b) := by
      have hh := congrFun (congrFun (weilGram_isHermitian ψ).eq b) a
      simpa [Matrix.conjTranspose_apply] using hh.symm
    rw [hba, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr]
  let B : F2 → F2 → ℂ := fun x i => ψ (x + i) * ψ (x - i)
  let G : F2 → F2 → ℝ := fun i j => ‖∑ x : F2, star (B x i) * B x j‖ ^ 2
  have hEntry (a b : Fin 13) :
      ‖(weilGram ψ) a b‖ ^ 2 = halfWeightSq a * (halfWeightSq b * G (halfRep a) (halfRep b)) := by
    have hval : (weilGram ψ) a b =
        ((halfWeight a * halfWeight b : ℝ) : ℂ) * ∑ x : F2, star (B x (halfRep a)) * B x (halfRep b) := by
      simp only [weilGram, Matrix.mul_apply, Matrix.conjTranspose_apply, weilV, B, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [hval, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (halfWeight_nonneg a) (halfWeight_nonneg b)),
      mul_pow, mul_pow, halfWeight_sq a, halfWeight_sq b]
    dsimp only [G]; ring
  simp_rw [hEntry]
  have hB_even (x i : F2) : B x (-i) = B x i := by
    dsimp only [B]; rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring
  have hG_even_r (i j : F2) : G i (-j) = G i j := by
    dsimp only [G]; simp_rw [hB_even]
  have hG_even_l (i j : F2) : G (-i) j = G i j := by
    dsimp only [G]; simp_rw [hB_even]
  have hinner (a : Fin 13) :
      (∑ b : Fin 13, halfWeightSq a * (halfWeightSq b * G (halfRep a) (halfRep b))) =
      halfWeightSq a * ∑ j : F2, G (halfRep a) j := by
    rw [← mul_sum, sum_F2_even_real (fun j => G (halfRep a) j) (hG_even_r (halfRep a))]
  simp_rw [hinner]
  have houter_even : ∀ i : F2, (∑ j : F2, G (-i) j) = ∑ j : F2, G i j := fun i =>
    sum_congr rfl fun j _ => hG_even_l i j
  rw [← sum_F2_even_real (fun i => ∑ j : F2, G i j) houter_even]
  rw [← Fintype.sum_prod_type']
  have hrot (i j : F2) :
      G i j = ‖∑ x : F2, star (ψ (x + (i + j) + (i - j))) * ψ (x + (i + j)) *
        (ψ (x + (i - j)) * star (ψ x))‖ ^ 2 := by
    dsimp only [G, B]
    congr 2
    refine Fintype.sum_equiv (Equiv.addRight (-i)) _ _ fun x => ?_
    change star (ψ (x + i) * ψ (x - i)) * (ψ (x + j) * ψ (x - j)) =
      star (ψ (x + -i + (i + j) + (i - j))) * ψ (x + -i + (i + j)) *
        (ψ (x + -i + (i - j)) * star (ψ (x + -i)))
    simp only [star_mul]
    have h1 : x + -i + (i + j) + (i - j) = x + i := by abel
    have h2 : x + -i + (i + j) = x + j := by abel
    have h3 : x + -i + (i - j) = x - j := by abel
    have h4 : x + -i = x - i := (sub_eq_add_neg x i).symm
    rw [h1, h2, h3, h4]; ring
  have hGeq :
      (∑ p : F2 × F2, G p.1 p.2) =
      ∑ p : F2 × F2, ‖∑ x : F2, star (ψ (x + p.2 + p.1)) * ψ (x + p.2) *
        (ψ (x + p.1) * star (ψ x))‖ ^ 2 := by
    calc
      (∑ p : F2 × F2, G p.1 p.2)
          = ∑ p : F2 × F2, ‖∑ x : F2, star (ψ (x + (p.1 + p.2) + (p.1 - p.2))) *
              ψ (x + (p.1 + p.2)) * (ψ (x + (p.1 - p.2)) * star (ψ x))‖ ^ 2 :=
            sum_congr rfl fun p _ => hrot p.1 p.2
      _ = ∑ q : F2 × F2, ‖∑ x : F2, star (ψ (x + q.2 + q.1)) * ψ (x + q.2) *
              (ψ (x + q.1) * star (ψ x))‖ ^ 2 :=
            Equiv.sum_comp diffSumEquiv
              (fun q : F2 × F2 => ‖∑ x : F2, star (ψ (x + q.2 + q.1)) * ψ (x + q.2) *
                (ψ (x + q.1) * star (ψ x))‖ ^ 2)
  rw [hGeq, Fintype.sum_prod_type (f := fun p : F2 × F2 =>
    ‖∑ x : F2, star (ψ (x + p.2 + p.1)) * ψ (x + p.2) * (ψ (x + p.1) * star (ψ x))‖ ^ 2),
    purity_eq_sum_rect_sq ψ]

/-! ### 2. Exact spectral deficit, Welch bound, and sharp `13`-dimensional eigenvalue envelope -/

private lemma herm13_trace_pow_eq_sum_ev {A : Matrix (Fin 13) (Fin 13) ℂ}
    (hA : A.IsHermitian) (n : ℕ) :
    ((A ^ n).trace).re = ∑ k : Fin 13, (hA.eigenvalues k) ^ n := by
  let U : Matrix (Fin 13) (Fin 13) ℂ := (hA.eigenvectorUnitary : Matrix (Fin 13) (Fin 13) ℂ)
  have hspec : A = U * Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) * Uᴴ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using h
  have hUU : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hpow : ∀ m : ℕ, A ^ m = U * Matrix.diagonal (fun k => ((hA.eigenvalues k ^ m : ℝ) : ℂ)) * Uᴴ := by
    intro m
    induction m with
    | zero =>
      have hU1 : U * Uᴴ = 1 := by
        have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
        simpa [U, Matrix.star_eq_conjTranspose] using h
      simp [hU1]
    | succ m ih =>
      conv_lhs => rw [pow_succ, ih]; arg 2; rw [hspec]
      calc
        U * Matrix.diagonal (fun k => ((hA.eigenvalues k ^ m : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) * Uᴴ)
            = U * Matrix.diagonal (fun k => ((hA.eigenvalues k ^ m : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k => ((hA.eigenvalues k ^ m : ℝ) : ℂ)) *
              Matrix.diagonal (fun k => (hA.eigenvalues k : ℂ))) * Uᴴ := by
              rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => ((hA.eigenvalues k ^ (m + 1) : ℝ) : ℂ)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hdiag : (fun k : Fin 13 => ((hA.eigenvalues k ^ m : ℝ) : ℂ) * (hA.eigenvalues k : ℂ)) =
                  (fun k : Fin 13 => ((hA.eigenvalues k ^ (m + 1) : ℝ) : ℂ)) := by
                funext k; push_cast; rw [pow_succ]
              rw [hdiag]
  rw [hpow n, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_re _

theorem weilEv_nonneg (ψ : F2 → ℂ) (k : Fin 13) : 0 ≤ weilEv ψ k :=
  (weilGram_posSemidef ψ).eigenvalues_nonneg k

theorem weilEv_sum (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    ∑ k : Fin 13, weilEv ψ k = 1 := by
  have h := herm13_trace_pow_eq_sum_ev (Matrix.posSemidef_conjTranspose_mul_self (weilV ψ)).isHermitian 1
  simp only [pow_one] at h
  change ((weilGram ψ).trace).re = ∑ k : Fin 13, weilEv ψ k at h
  rw [weilGram_trace ψ hn] at h
  exact h.symm

theorem weilEv_sum_sq (ψ : F2 → ℂ) :
    ∑ k : Fin 13, weilEv ψ k ^ 2 = purity ψ := by
  have h := herm13_trace_pow_eq_sum_ev (Matrix.posSemidef_conjTranspose_mul_self (weilV ψ)).isHermitian 2
  rw [sq] at h
  change ((weilGram ψ * weilGram ψ).trace).re = ∑ k : Fin 13, weilEv ψ k ^ 2 at h
  rw [weilGram_trace_sq ψ] at h
  exact h.symm

/-- Exact Welch spectral deficit formula: `purity ψ - 1 / 13 = ∑ k : Fin 13, (weilEv ψ k - 1 / 13)²`. -/
theorem purity_sub_welch_eq_sum_weilEv_sq (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    purity ψ - 1 / 13 = ∑ k : Fin 13, (weilEv ψ k - 1 / 13) ^ 2 := by
  have hcard : ((univ : Finset (Fin 13)).card : ℝ) = 13 := by norm_num
  have hexp : (∑ k : Fin 13, (weilEv ψ k - 1 / 13) ^ 2) =
      (∑ k : Fin 13, weilEv ψ k ^ 2) - (2 / 13) * (∑ k : Fin 13, weilEv ψ k) +
      ((univ : Finset (Fin 13)).card : ℝ) * (1 / 13 : ℝ) ^ 2 := by
    have hpt (k : Fin 13) : (weilEv ψ k - 1 / 13) ^ 2 =
        weilEv ψ k ^ 2 - (2 / 13) * weilEv ψ k + (1 / 13 : ℝ) ^ 2 := by ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [hexp, weilEv_sum_sq ψ, weilEv_sum ψ hn, hcard]
  ring

/-- Universal Welch lower bound `1 / 13 ≤ purity ψ` in one line from `weilGram ψ`. -/
theorem purity_ge_one_thirteenth (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    1 / 13 ≤ purity ψ := by
  have hnn : 0 ≤ ∑ k : Fin 13, (weilEv ψ k - 1 / 13) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  linarith [purity_sub_welch_eq_sum_weilEv_sq ψ hn]

/-- Sharp `13`-dimensional eigenvalue envelope: whenever `purity ψ < 49 / 625`, every eigenvalue
of `weilGram ψ` satisfies `1 / 25 < weilEv ψ k < 37 / 325`. -/
theorem weilEv_window_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) (k₀ : Fin 13) :
    1 / 25 < weilEv ψ k₀ ∧ weilEv ψ k₀ < 37 / 325 := by
  let T : Finset (Fin 13) := (univ : Finset (Fin 13)).erase k₀
  have hTcard : (T.card : ℝ) = 12 := by
    have : T.card = 12 := by simp [T]
    exact_mod_cast this
  have hsumT : ∑ k ∈ T, (weilEv ψ k - 1 / 13) = -(weilEv ψ k₀ - 1 / 13) := by
    have h0 : ∑ k : Fin 13, (weilEv ψ k - 1 / 13) = 0 := by
      rw [sum_sub_distrib, weilEv_sum ψ hn, sum_const, card_univ, Fintype.card_fin]
      norm_num
    rw [← add_sum_erase _ _ (mem_univ k₀)] at h0
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := fun k => weilEv ψ k - 1 / 13)
  rw [hTcard, hsumT] at hcs
  have htot : (weilEv ψ k₀ - 1 / 13) ^ 2 + ∑ k ∈ T, (weilEv ψ k - 1 / 13) ^ 2 =
      purity ψ - 1 / 13 := by
    rw [purity_sub_welch_eq_sum_weilEv_sq ψ hn, ← add_sum_erase _ _ (mem_univ k₀)]
  have hsq : (weilEv ψ k₀ - 1 / 13) ^ 2 < (12 / 325 : ℝ) ^ 2 := by
    nlinarith only [hcs, htot, hbad]
  constructor <;> nlinarith only [hsq]

/-! ### 3. Universal even-kernel Rayleigh bounds and `125`-Lagrangian collision envelope -/

/-- Exact Rayleigh quotient representation in the eigenbasis of `weilGram ψ`. -/
theorem weilGram_rayleigh_bounds_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) (u : Fin 13 → ℂ) (hu : ∑ k : Fin 13, ‖u k‖ ^ 2 = 1) :
    1 / 25 < (star u ⬝ᵥ (weilGram ψ *ᵥ u)).re ∧
    (star u ⬝ᵥ (weilGram ψ *ᵥ u)).re < 37 / 325 := by
  let hH : (weilGram ψ).IsHermitian :=
    (Matrix.posSemidef_conjTranspose_mul_self (weilV ψ)).isHermitian
  let U : Matrix (Fin 13) (Fin 13) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 13) (Fin 13) ℂ)
  have hspec : weilGram ψ = U * Matrix.diagonal (fun k => (weilEv ψ k : ℂ)) * Uᴴ := by
    have hev : ∀ k : Fin 13, hH.eigenvalues k = weilEv ψ k := fun _ => rfl
    have h := hH.spectral_theorem
    simpa [U, hev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using h
  have hUU : U * Uᴴ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  let w : Fin 13 → ℂ := Uᴴ *ᵥ u
  have hw_norm : ∑ k : Fin 13, ‖w k‖ ^ 2 = 1 := by
    have h1 : (star w ⬝ᵥ w : ℂ) = star u ⬝ᵥ u := by
      dsimp only [w]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        Matrix.conjTranspose_conjTranspose, hUU, Matrix.vecMul_one]
    have hre := congrArg Complex.re h1
    have hdot (v : Fin 13 → ℂ) : (star v ⬝ᵥ v).re = ∑ k : Fin 13, ‖v k‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hdot w, hdot u, hu] at hre
    exact hre
  have hray : (star u ⬝ᵥ (weilGram ψ *ᵥ u)).re = ∑ k : Fin 13, weilEv ψ k * ‖w k‖ ^ 2 := by
    have hC : (star u ⬝ᵥ (weilGram ψ *ᵥ u) : ℂ) =
        star w ⬝ᵥ (Matrix.diagonal (fun k => (weilEv ψ k : ℂ)) *ᵥ w) := by
      rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      dsimp only [w]
      rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hC]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.re_sum]
    refine sum_congr rfl fun k _ => ?_
    have hm : star (w k) * ((weilEv ψ k : ℂ) * w k) =
        ((weilEv ψ k * ‖w k‖ ^ 2 : ℝ) : ℂ) := by
      have : star (w k) * w k = ((‖w k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      calc
        star (w k) * ((weilEv ψ k : ℂ) * w k) = (weilEv ψ k : ℂ) * (star (w k) * w k) := by ring
        _ = (weilEv ψ k : ℂ) * ((‖w k‖ ^ 2 : ℝ) : ℂ) := by rw [this]
        _ = ((weilEv ψ k * ‖w k‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hm, Complex.ofReal_re]
  rw [hray]
  have hex : ∃ k₀ : Fin 13, 0 < ‖w k₀‖ ^ 2 := by
    by_contra h
    push Not at h
    have h0 : ∑ k : Fin 13, ‖w k‖ ^ 2 ≤ 0 := sum_nonpos fun k _ => h k
    linarith [hw_norm]
  obtain ⟨k₀, hk₀⟩ := hex
  have hlo : (∑ k : Fin 13, (1 / 25 : ℝ) * ‖w k‖ ^ 2) < ∑ k : Fin 13, weilEv ψ k * ‖w k‖ ^ 2 := by
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k₀, mem_univ k₀, ?_⟩
    · exact mul_le_mul_of_nonneg_right (weilEv_window_of_lt_49_625 ψ hn hbad k).1.le (sq_nonneg _)
    · exact mul_lt_mul_of_pos_right (weilEv_window_of_lt_49_625 ψ hn hbad k₀).1 hk₀
  have hhi : (∑ k : Fin 13, weilEv ψ k * ‖w k‖ ^ 2) < ∑ k : Fin 13, (37 / 325 : ℝ) * ‖w k‖ ^ 2 := by
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k₀, mem_univ k₀, ?_⟩
    · exact mul_le_mul_of_nonneg_right (weilEv_window_of_lt_49_625 ψ hn hbad k).2.le (sq_nonneg _)
    · exact mul_lt_mul_of_pos_right (weilEv_window_of_lt_49_625 ψ hn hbad k₀).2 hk₀
  rw [← mul_sum, hw_norm, mul_one] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Exact identification of the even-kernel quadratic form with `weilGram ψ`'s Rayleigh quotient. -/
theorem evenKernel_bounds_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) (α : F2 → ℂ)
    (heven : ∀ i : F2, α (-i) = α i) (hα : ∑ i : F2, ‖α i‖ ^ 2 = 1) :
    1 / 25 < ∑ x : F2, ‖∑ i : F2, α i * ψ (x + i) * ψ (x - i)‖ ^ 2 ∧
    (∑ x : F2, ‖∑ i : F2, α i * ψ (x + i) * ψ (x - i)‖ ^ 2) < 37 / 325 := by
  let u : Fin 13 → ℂ := fun k => (halfWeight k : ℂ) * α (halfRep k)
  have hu : ∑ k : Fin 13, ‖u k‖ ^ 2 = 1 := by
    have hpt (k : Fin 13) : ‖u k‖ ^ 2 = halfWeightSq k * ‖α (halfRep k)‖ ^ 2 := by
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (halfWeight_nonneg k),
        mul_pow, halfWeight_sq k]
    simp_rw [hpt]
    have hneven : ∀ i : F2, ‖α (-i)‖ ^ 2 = ‖α i‖ ^ 2 := fun i => by rw [heven i]
    rw [← sum_F2_even_real (fun i => ‖α i‖ ^ 2) hneven]
    exact hα
  have hVu (x : F2) : (weilV ψ *ᵥ u) x = ∑ i : F2, α i * ψ (x + i) * ψ (x - i) := by
    have hf_even : ∀ i : F2, α (-i) * ψ (x + -i) * ψ (x - -i) = α i * ψ (x + i) * ψ (x - i) := by
      intro i; rw [heven i, sub_neg_eq_add, ← sub_eq_add_neg]; ring
    rw [sum_F2_even_complex (fun i => α i * ψ (x + i) * ψ (x - i)) hf_even]
    simp only [Matrix.mulVec, dotProduct, weilV, u]
    refine sum_congr rfl fun k _ => ?_
    have hw : (halfWeight k : ℂ) * (halfWeight k : ℂ) = (halfWeightSq k : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, halfWeight_sq k]
    calc
      (halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k) *
          ((halfWeight k : ℂ) * α (halfRep k))
          = ((halfWeight k : ℂ) * (halfWeight k : ℂ)) *
            (α (halfRep k) * ψ (x + halfRep k) * ψ (x - halfRep k)) := by ring
      _ = (halfWeightSq k : ℂ) * (α (halfRep k) * ψ (x + halfRep k) * ψ (x - halfRep k)) := by rw [hw]
  have hray : (star u ⬝ᵥ (weilGram ψ *ᵥ u)).re =
      ∑ x : F2, ‖∑ i : F2, α i * ψ (x + i) * ψ (x - i)‖ ^ 2 := by
    have hC : (star u ⬝ᵥ (weilGram ψ *ᵥ u) : ℂ) = star (weilV ψ *ᵥ u) ⬝ᵥ (weilV ψ *ᵥ u) := by
      unfold weilGram
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
    rw [hC]
    simp only [dotProduct, Pi.star_apply, hVu, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hray]
  exact weilGram_rayleigh_bounds_of_lt_49_625 ψ hn hbad u hu

/-- Simultaneous sharp bounds on the computational IPR `c = ∑ ‖ψ x‖⁴` and every nonzero
autocorrelation `C(u) = ∑ ‖ψ (x + u)‖² ‖ψ x‖²` from the diagonal of `weilGram ψ`. -/
theorem collision_and_autocorr_bounds_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) :
    (1 / 25 < ∑ x : F2, ‖ψ x‖ ^ 4 ∧ (∑ x : F2, ‖ψ x‖ ^ 4) < 37 / 325) ∧
    (∀ u : F2, u ≠ 0 →
      1 / 50 < ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 ∧
      (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) < 37 / 650) := by
  constructor
  · let α : F2 → ℂ := fun i => if i = 0 then 1 else 0
    have heven : ∀ i : F2, α (-i) = α i := fun i => by simp [α]
    have hα : ∑ i : F2, ‖α i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (0 : F2)]
      · simp [α]
      · intro i _ hi; simp [α, hi]
      · intro h; exact absurd (mem_univ 0) h
    have hval : (∑ x : F2, ‖∑ i : F2, α i * ψ (x + i) * ψ (x - i)‖ ^ 2) =
        ∑ x : F2, ‖ψ x‖ ^ 4 := by
      refine sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (0 : F2)]
      · simp only [α, ↓reduceIte, one_mul, add_zero, sub_zero, norm_mul]; ring
      · intro i _ hi; simp [α, hi]
      · intro h; exact absurd (mem_univ 0) h
    rw [← hval]
    exact evenKernel_bounds_of_lt_49_625 ψ hn hbad α heven hα
  · intro u hu
    let v : F2 := (3 : ZMod 5) • u
    have hv : v ≠ 0 := by
      intro h0
      have h2 : (2 : ZMod 5) • v = 0 := by simp [h0]
      have h23 : (2 : ZMod 5) • ((3 : ZMod 5) • u) = u := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring_nf; simp [zmod5_six]
      exact hu (h23 ▸ h2)
    have hne_neg : v ≠ -v := by
      intro h
      have h2 : (2 : ZMod 5) • v = 0 := by
        ext i
        have hi := congrFun h i
        simp only [Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
        linear_combination hi
      have h3 : (3 : ZMod 5) • ((2 : ZMod 5) • v) = v := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring_nf; simp [zmod5_six]
      exact hv (by rw [← h3, h2, smul_zero])
    let c2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let α : F2 → ℂ := fun i => if i = v ∨ i = -v then c2 else 0
    have heven : ∀ i : F2, α (-i) = α i := by
      intro i; dsimp only [α]
      have hiff : (-i = v ∨ -i = -v) ↔ (i = v ∨ i = -v) := by
        constructor <;> rintro (h | h)
        · right; rw [← neg_neg i, h]
        · left; exact neg_inj.mp h
        · right; rw [h]
        · left; rw [h, neg_neg]
      rw [if_congr hiff rfl rfl]
    have hα : ∑ i : F2, ‖α i‖ ^ 2 = 1 := by
      have hpair : (∑ i : F2, ‖α i‖ ^ 2) = ‖α v‖ ^ 2 + ‖α (-v)‖ ^ 2 := by
        rw [← Finset.sum_subset (show ({v, -v} : Finset F2) ⊆ univ from subset_univ _)]
        · rw [Finset.sum_pair hne_neg]
        · intro i _ hi
          simp only [mem_insert, mem_singleton, not_or] at hi
          simp [α, hi.1, hi.2]
      rw [hpair]
      have hc2 : ‖c2‖ ^ 2 = 1 / 2 := by
        dsimp only [c2]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
          Real.sq_sqrt (by norm_num)]
      simp only [α, true_or, or_true, ↓reduceIte, hc2]; norm_num
    have hval : (∑ x : F2, ‖∑ i : F2, α i * ψ (x + i) * ψ (x - i)‖ ^ 2) =
        2 * ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
      have hpt (x : F2) :
          ‖∑ i : F2, α i * ψ (x + i) * ψ (x - i)‖ ^ 2 =
          2 * (‖ψ (x + v)‖ ^ 2 * ‖ψ (x - v)‖ ^ 2) := by
        have hsum : (∑ i : F2, α i * ψ (x + i) * ψ (x - i)) =
            (2 * c2) * (ψ (x + v) * ψ (x - v)) := by
          rw [← Finset.sum_subset (show ({v, -v} : Finset F2) ⊆ univ from subset_univ _)]
          · rw [Finset.sum_pair hne_neg]
            simp only [α, true_or, or_true, ↓reduceIte, sub_neg_eq_add, ← sub_eq_add_neg]; ring
          · intro i _ hi
            simp only [mem_insert, mem_singleton, not_or] at hi
            simp [α, hi.1, hi.2]
        rw [hsum, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow]
        have h2c : ‖(2 : ℂ)‖ ^ 2 * ‖c2‖ ^ 2 = 2 := by
          dsimp only [c2]
          rw [Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            div_pow, one_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        rw [h2c]
      simp_rw [hpt, ← mul_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.addRight (-v)) _ _ fun x => ?_
      change ‖ψ (x + v)‖ ^ 2 * ‖ψ (x - v)‖ ^ 2 = ‖ψ ((x + -v) + u)‖ ^ 2 * ‖ψ (x + -v)‖ ^ 2
      have h2v : v + v = u := by
        ext i; simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring_nf; simp [zmod5_six]
      have h1 : x + -v + u = x + v := by rw [← h2v]; abel
      have h2 : x + -v = x - v := (sub_eq_add_neg x v).symm
      rw [h1, h2]
    have hb := evenKernel_bounds_of_lt_49_625 ψ hn hbad α heven hα
    rw [hval] at hb
    constructor <;> linarith [hb.1, hb.2]

private lemma sum_chi_dot_two_wg (d : F2) :
    (∑ x : F2, QuquintRealignment.χ (dot (2 • x) d)) = if d = 0 then 25 else 0 := by
  have h32 : (3 : ZMod 5) * 2 = 1 := by decide
  have h23 : (2 : ZMod 5) * 3 = 1 := by decide
  let e2 : F2 ≃ F2 :=
    { toFun := fun x => 2 • x
      invFun := fun y => 3 • y
      left_inv := fun x => by
        ext i; simp only [Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
        rw [← mul_assoc, h32, one_mul]
      right_inv := fun y => by
        ext i; simp only [Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
        rw [← mul_assoc, h23, one_mul] }
  have he : (∑ x : F2, QuquintRealignment.χ (dot (2 • x) d)) =
      ∑ y : F2, QuquintRealignment.χ (dot y d) :=
    Fintype.sum_equiv e2 _ _ fun _ => rfl
  rw [he]
  exact sum_chi_dot_F2 d

private lemma conv_eq_ft_sq_wg (φ : F2 → ℂ) (x : F2) :
    let φHat : F2 → ℂ := fun k => (1 / 5 : ℂ) * ∑ y : F2, QuquintRealignment.χ (-dot k y) * φ y
    (∑ i : F2, φ (x + i) * φ (x - i)) =
      ∑ k : F2, QuquintRealignment.χ (dot k (2 • x)) * φHat k ^ 2 := by
  intro φHat
  have hexp :
      (∑ k : F2, QuquintRealignment.χ (dot k (2 • x)) * φHat k ^ 2) =
      (1 / 25 : ℂ) * ∑ y : F2, ∑ z : F2,
        φ y * φ z * (∑ k : F2, QuquintRealignment.χ (dot k (2 • x - y - z))) := by
    have hk (k : F2) :
        QuquintRealignment.χ (dot k (2 • x)) * φHat k ^ 2 =
        (1 / 25 : ℂ) * ∑ y : F2, ∑ z : F2,
          φ y * φ z * QuquintRealignment.χ (dot k (2 • x - y - z)) := by
      dsimp only [φHat]
      rw [sq, mul_sum]
      simp_rw [sum_mul, mul_sum]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      have hch : QuquintRealignment.χ (dot k (2 • x)) *
          QuquintRealignment.χ (-dot k y) * QuquintRealignment.χ (-dot k z) =
          QuquintRealignment.χ (dot k (2 • x - y - z)) := by
        rw [← chi_add_wg, ← chi_add_wg, dot_sub_right_wg, dot_sub_right_wg]; ring_nf
      calc
        QuquintRealignment.χ (dot k (2 • x)) *
            ((1 / 5 : ℂ) * (QuquintRealignment.χ (-dot k y) * φ y) *
              ((1 / 5 : ℂ) * (QuquintRealignment.χ (-dot k z) * φ z)))
            = (1 / 25 : ℂ) * (φ y * φ z *
                (QuquintRealignment.χ (dot k (2 • x)) *
                  QuquintRealignment.χ (-dot k y) * QuquintRealignment.χ (-dot k z))) := by ring
        _ = (1 / 25 : ℂ) * (φ y * φ z * QuquintRealignment.χ (dot k (2 • x - y - z))) := by rw [hch]
    simp_rw [hk, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
  rw [hexp]
  simp_rw [sum_chi_dot_F2]
  have hinner (y : F2) :
      (∑ z : F2, φ y * φ z * (if 2 • x - y - z = 0 then (25 : ℂ) else 0)) =
      25 * (φ y * φ (2 • x - y)) := by
    rw [Finset.sum_eq_single (2 • x - y)]
    · simp only [sub_self, ↓reduceIte]; ring
    · intro z _ hne
      have hsub : 2 • x - y - z ≠ 0 := sub_ne_zero.mpr hne.symm
      rw [if_neg hsub, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  simp_rw [hinner, ← mul_sum]
  have h25 : (1 / 25 : ℂ) * (25 * ∑ y : F2, φ y * φ (2 • x - y)) =
      ∑ y : F2, φ y * φ (2 • x - y) := by ring
  rw [h25]
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun i => ?_
  change φ (x + i) * φ (x - i) = φ (x + i) * φ (2 • x - (x + i))
  have hsub : 2 • x - (x + i) = x - i := by
    ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [hsub]

private lemma parseval_conv_eq_ft_pow4_wg (φ : F2 → ℂ) :
    let φHat : F2 → ℂ := fun k => (1 / 5 : ℂ) * ∑ y : F2, QuquintRealignment.χ (-dot k y) * φ y
    (∑ x : F2, ‖(1 / 5 : ℂ) * ∑ i : F2, φ (x + i) * φ (x - i)‖ ^ 2) =
      ∑ k : F2, ‖φHat k‖ ^ 4 := by
  intro φHat
  have hC :
      (∑ x : F2, (‖(1 / 5 : ℂ) * ∑ i : F2, φ (x + i) * φ (x - i)‖ ^ 2 : ℂ)) =
      ∑ k : F2, (‖φHat k‖ ^ 4 : ℂ) := by
    have hterm (x : F2) :
        (‖(1 / 5 : ℂ) * ∑ i : F2, φ (x + i) * φ (x - i)‖ ^ 2 : ℂ) =
        (1 / 25 : ℂ) *
          ((∑ k : F2, QuquintRealignment.χ (dot k (2 • x)) * φHat k ^ 2) *
            star (∑ k : F2, QuquintRealignment.χ (dot k (2 • x)) * φHat k ^ 2)) := by
      rw [conv_eq_ft_sq_wg φ x, ← Complex.mul_conj', ← Complex.star_def, star_mul]
      have h15 : star (1 / 5 : ℂ) = 1 / 5 := by simp
      rw [h15]; ring
    have hmain :
        (∑ x : F2,
          (∑ k : F2, QuquintRealignment.χ (dot k (2 • x)) * φHat k ^ 2) *
            star (∑ k : F2, QuquintRealignment.χ (dot k (2 • x)) * φHat k ^ 2)) =
        25 * ∑ k : F2, (‖φHat k‖ ^ 4 : ℂ) := by
      simp_rw [star_sum, sum_mul, mul_sum, star_mul, star_chi_wg]
      rw [sum_comm]
      have hswap :
          (∑ k₁ : F2, ∑ x : F2, ∑ k₂ : F2,
            QuquintRealignment.χ (dot k₁ (2 • x)) * φHat k₁ ^ 2 *
              (star (φHat k₂ ^ 2) * QuquintRealignment.χ (-dot k₂ (2 • x)))) =
          ∑ k₁ : F2, ∑ k₂ : F2,
            φHat k₁ ^ 2 * star (φHat k₂ ^ 2) *
              (∑ x : F2, QuquintRealignment.χ (dot (2 • x) (k₁ - k₂))) := by
        refine sum_congr rfl fun k₁ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun k₂ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        have hch : QuquintRealignment.χ (dot k₁ (2 • x)) * QuquintRealignment.χ (-dot k₂ (2 • x)) =
            QuquintRealignment.χ (dot (2 • x) (k₁ - k₂)) := by
          rw [← chi_add_wg]
          congr 1
          simp only [dot, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply]
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          ring
        calc
          QuquintRealignment.χ (dot k₁ (2 • x)) * φHat k₁ ^ 2 *
              (star (φHat k₂ ^ 2) * QuquintRealignment.χ (-dot k₂ (2 • x)))
              = φHat k₁ ^ 2 * star (φHat k₂ ^ 2) *
                (QuquintRealignment.χ (dot k₁ (2 • x)) * QuquintRealignment.χ (-dot k₂ (2 • x))) := by ring
          _ = φHat k₁ ^ 2 * star (φHat k₂ ^ 2) * QuquintRealignment.χ (dot (2 • x) (k₁ - k₂)) := by rw [hch]
      rw [hswap]
      simp_rw [sum_chi_dot_two_wg]
      have hdiag (k₁ : F2) :
          (∑ k₂ : F2, φHat k₁ ^ 2 * star (φHat k₂ ^ 2) * (if k₁ - k₂ = 0 then (25 : ℂ) else 0)) =
          25 * (‖φHat k₁‖ ^ 4 : ℂ) := by
        rw [Finset.sum_eq_single k₁]
        · simp only [sub_self, ↓reduceIte]
          have h4 : φHat k₁ ^ 2 * star (φHat k₁ ^ 2) = (‖φHat k₁‖ ^ 4 : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj', norm_pow]; push_cast; ring
          rw [h4]; ring
        · intro k₂ _ hne
          have hsub : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hne.symm
          rw [if_neg hsub, mul_zero]
        · intro h; exact absurd (mem_univ k₁) h
      simp_rw [hdiag]
    simp_rw [hterm]
    rw [← mul_sum, hmain]
    ring
  have hR := congrArg Complex.re hC
  simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] at hR
  exact hR

/-- Simultaneous sharp collision bounds `1 / 25 < c_q(ψ) < 37 / 325` for all `125` quadratic-shear
Fourier Lagrangians `q(x) = a x₀² + 2 b x₀ x₁ + c x₁²` (`a, b, c ∈ ZMod 5`). -/
theorem quadraticLagrangian_collision_bounds_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) (a b c : ZMod 5) :
    let q : F2 → ZMod 5 := fun x => a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2
    let φ : F2 → ℂ := fun x => QuquintRealignment.χ (3 * q x) * ψ x
    let φHat : F2 → ℂ := fun k => (1 / 5 : ℂ) * ∑ y : F2, QuquintRealignment.χ (-dot k y) * φ y
    1 / 25 < ∑ k : F2, ‖φHat k‖ ^ 4 ∧ (∑ k : F2, ‖φHat k‖ ^ 4) < 37 / 325 := by
  intro q φ φHat
  let α : F2 → ℂ := fun i => (1 / 5 : ℂ) * QuquintRealignment.χ (q i)
  have hq_even (i : F2) : q (-i) = q i := by
    dsimp only [q]; simp only [Pi.neg_apply]; ring
  have heven : ∀ i : F2, α (-i) = α i := fun i => by simp only [α, hq_even]
  have hα : ∑ i : F2, ‖α i‖ ^ 2 = 1 := by
    have hpt (i : F2) : ‖α i‖ ^ 2 = 1 / 25 := by
      dsimp only [α]
      rw [norm_mul, norm_chi_wg, mul_one, norm_div, norm_one, Complex.norm_ofNat]; norm_num
    simp_rw [hpt, sum_const, card_univ, show Fintype.card F2 = 25 by simp [F2, ZMod.card],
      nsmul_eq_mul]
    norm_num
  have hq_id (x i : F2) : q i = 3 * q (x + i) + 3 * q (x - i) - q x := by
    dsimp only [q]; simp only [Pi.add_apply, Pi.sub_apply]
    ring_nf; simp [zmod5_five, zmod5_six, zmod5_ten, zmod5_twelve]
  have hconv (x : F2) :
      ‖∑ i : F2, α i * ψ (x + i) * ψ (x - i)‖ ^ 2 =
      ‖(1 / 5 : ℂ) * ∑ i : F2, φ (x + i) * φ (x - i)‖ ^ 2 := by
    have hfac : (∑ i : F2, α i * ψ (x + i) * ψ (x - i)) =
        QuquintRealignment.χ (-q x) * ((1 / 5 : ℂ) * ∑ i : F2, φ (x + i) * φ (x - i)) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [α, φ]
      have hch : QuquintRealignment.χ (q i) =
          QuquintRealignment.χ (-q x) * QuquintRealignment.χ (3 * q (x + i)) *
            QuquintRealignment.χ (3 * q (x - i)) := by
        rw [← chi_add_wg, ← chi_add_wg, hq_id x i]; ring_nf
      rw [hch]; ring
    rw [hfac, norm_mul, norm_chi_wg, one_mul]
  have hb := evenKernel_bounds_of_lt_49_625 ψ hn hbad α heven hα
  simp_rw [hconv] at hb
  rw [parseval_conv_eq_ft_pow4_wg φ] at hb
  exact hb

/-- Specialization `a = b = c = 0`: sharp 2D Fourier-basis collision window `1/25 < c(FT ψ) < 37/325`. -/
theorem fourier_collision_bounds_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) :
    let ψHat : F2 → ℂ := fun k => (1 / 5 : ℂ) * ∑ y : F2, QuquintRealignment.χ (-dot k y) * ψ y
    1 / 25 < ∑ k : F2, ‖ψHat k‖ ^ 4 ∧ (∑ k : F2, ‖ψHat k‖ ^ 4) < 37 / 325 := by
  have h := quadraticLagrangian_collision_bounds_of_lt_49_625 ψ hn hbad 0 0 0
  simpa [chi_zero_wg] using h

/-! ### 4. Dual `25 × 25` Gram cap and probability self-convolution upper bound -/

/-- Dual Gram operator-norm cap: whenever `purity ψ < 49 / 625`, every unit vector `w : F2 → ℂ`
satisfies `‖(weilV ψ)ᴴ *ᵥ w‖² < 37 / 325`. -/
theorem dual_gram_lt_37_325_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) (w : F2 → ℂ) (hw : ∑ x : F2, ‖w x‖ ^ 2 = 1) :
    ∑ k : Fin 13, ‖((weilV ψ)ᴴ *ᵥ w) k‖ ^ 2 < 37 / 325 := by
  let z : Fin 13 → ℂ := (weilV ψ)ᴴ *ᵥ w
  set nz : ℝ := ∑ k : Fin 13, ‖z k‖ ^ 2
  by_cases hnz : nz = 0
  · rw [hnz]; norm_num
  have hnz_pos : 0 < nz := lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hnz)
  have hinner : (nz : ℂ) = star w ⬝ᵥ (weilV ψ *ᵥ z) := by
    have h1 : (nz : ℂ) = star z ⬝ᵥ z := by
      simp only [nz, dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [h1]
    have h2 : star z ⬝ᵥ z = star w ⬝ᵥ (weilV ψ *ᵥ z) := by
      have hz : star z = star w ᵥ* weilV ψ := by
        dsimp only [z]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hz, ← Matrix.dotProduct_mulVec]
    exact h2
  have hcs_norm : nz ^ 2 ≤ (∑ x : F2, ‖w x‖ ^ 2) * ∑ x : F2, ‖(weilV ψ *ᵥ z) x‖ ^ 2 := by
    have hle1 : nz ≤ ∑ x : F2, ‖w x‖ * ‖(weilV ψ *ᵥ z) x‖ := by
      have hn1 : nz = ‖(nz : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnz_pos.le]
      rw [hn1, hinner]
      calc
        ‖star w ⬝ᵥ (weilV ψ *ᵥ z)‖
            = ‖∑ x : F2, star (w x) * (weilV ψ *ᵥ z) x‖ := rfl
        _ ≤ ∑ x : F2, ‖star (w x) * (weilV ψ *ᵥ z) x‖ := norm_sum_le _ _
        _ = ∑ x : F2, ‖w x‖ * ‖(weilV ψ *ᵥ z) x‖ :=
              sum_congr rfl fun x _ => by rw [norm_mul, norm_star]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F2)
      (fun x => ‖w x‖) (fun x => ‖(weilV ψ *ᵥ z) x‖)
    have hsq : nz ^ 2 ≤ (∑ x : F2, ‖w x‖ * ‖(weilV ψ *ᵥ z) x‖) ^ 2 :=
      pow_le_pow_left₀ hnz_pos.le hle1 2
    exact hsq.trans hcs
  rw [hw, one_mul] at hcs_norm
  let u : Fin 13 → ℂ := fun k => ((1 / Real.sqrt nz : ℝ) : ℂ) * z k
  have hu : ∑ k : Fin 13, ‖u k‖ ^ 2 = 1 := by
    have hpt (k : Fin 13) : ‖u k‖ ^ 2 = (1 / nz) * ‖z k‖ ^ 2 := by
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        mul_pow, div_pow, one_pow, Real.sq_sqrt hnz_pos.le]
    simp_rw [hpt, ← mul_sum]
    change (1 / nz) * nz = 1
    field_simp [hnz]
  have hVz_eq : ∑ x : F2, ‖(weilV ψ *ᵥ z) x‖ ^ 2 = nz * (star u ⬝ᵥ (weilGram ψ *ᵥ u)).re := by
    have h1 : ∑ x : F2, ‖(weilV ψ *ᵥ z) x‖ ^ 2 = (star z ⬝ᵥ (weilGram ψ *ᵥ z)).re := by
      have hC : (star z ⬝ᵥ (weilGram ψ *ᵥ z) : ℂ) = star (weilV ψ *ᵥ z) ⬝ᵥ (weilV ψ *ᵥ z) := by
        unfold weilGram
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      rw [hC]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : (star u ⬝ᵥ (weilGram ψ *ᵥ u)).re = (1 / nz) * (star z ⬝ᵥ (weilGram ψ *ᵥ z)).re := by
      have hC : (star u ⬝ᵥ (weilGram ψ *ᵥ u) : ℂ) =
          ((1 / nz : ℝ) : ℂ) * (star z ⬝ᵥ (weilGram ψ *ᵥ z)) := by
        have hsc : u = ((1 / Real.sqrt nz : ℝ) : ℂ) • z := rfl
        have hstar_u : star u = ((1 / Real.sqrt nz : ℝ) : ℂ) • star z := by
          funext k; simp [u]
        rw [hstar_u, hsc, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
        have hsq : (1 / Real.sqrt nz) * (1 / Real.sqrt nz) = 1 / nz := by
          rw [← sq, div_pow, one_pow, Real.sq_sqrt hnz_pos.le]
        rw [hsq]
      rw [hC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [h1, h2]
    field_simp [hnz]
  have hray := (weilGram_rayleigh_bounds_of_lt_49_625 ψ hn hbad u hu).2
  rw [hVz_eq] at hcs_norm
  nlinarith only [hcs_norm, hray, hnz_pos]

/-- Probability self-convolution cap: whenever `purity ψ < 49 / 625`, every shift `s : F2`
satisfies `∑ a : F2, ‖ψ a‖² * ‖ψ (s - a)‖² < 37 / 325`. -/
theorem selfConv_lt_37_325_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) (s : F2) :
    ∑ a : F2, ‖ψ a‖ ^ 2 * ‖ψ (s - a)‖ ^ 2 < 37 / 325 := by
  let x₀ : F2 := (3 : ZMod 5) • s
  have h2x0 : 2 • x₀ = s := by
    ext i; simp only [x₀, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    ring_nf; simp [zmod5_six]
  let w : F2 → ℂ := Pi.single x₀ (1 : ℂ)
  have hw : ∑ x : F2, ‖w x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single x₀]
    · simp [w]
    · intro x _ hne; simp [w, Pi.single_eq_of_ne hne]
    · intro h; exact absurd (mem_univ x₀) h
  have hval : (∑ k : Fin 13, ‖((weilV ψ)ᴴ *ᵥ w) k‖ ^ 2) =
      ∑ a : F2, ‖ψ a‖ ^ 2 * ‖ψ (s - a)‖ ^ 2 := by
    have hk (k : Fin 13) :
        ‖((weilV ψ)ᴴ *ᵥ w) k‖ ^ 2 =
        halfWeightSq k * (‖ψ (x₀ + halfRep k)‖ ^ 2 * ‖ψ (x₀ - halfRep k)‖ ^ 2) := by
      have hdot : ((weilV ψ)ᴴ *ᵥ w) k = star (weilV ψ x₀ k) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
        rw [Finset.sum_eq_single x₀]
        · simp [w]
        · intro x _ hne; simp [w, Pi.single_eq_of_ne hne]
        · intro h; exact absurd (mem_univ x₀) h
      rw [hdot, norm_star, weilV, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (halfWeight_nonneg k), mul_pow, mul_pow, halfWeight_sq k, mul_assoc]
    simp_rw [hk]
    have heven : ∀ i : F2, ‖ψ (x₀ + -i)‖ ^ 2 * ‖ψ (x₀ - -i)‖ ^ 2 =
        ‖ψ (x₀ + i)‖ ^ 2 * ‖ψ (x₀ - i)‖ ^ 2 := fun i => by
      rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring
    rw [← sum_F2_even_real (fun i => ‖ψ (x₀ + i)‖ ^ 2 * ‖ψ (x₀ - i)‖ ^ 2) heven]
    refine Fintype.sum_equiv (Equiv.addLeft x₀) _ _ fun i => ?_
    change ‖ψ (x₀ + i)‖ ^ 2 * ‖ψ (x₀ - i)‖ ^ 2 = ‖ψ (x₀ + i)‖ ^ 2 * ‖ψ (s - (x₀ + i))‖ ^ 2
    have hsub : s - (x₀ + i) = x₀ - i := by
      rw [← h2x0]
      ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    rw [hsub]
  rw [← hval]
  exact dual_gram_lt_37_325_of_lt_49_625 ψ hn hbad w hw

/-! ### 5. Exact flat-state lower bound and sharp spectral rigidity at `49 / 625` -/

private lemma weilGram_diag_of_flat (ψ : F2 → ℂ) (hflat : ∀ x : F2, ‖ψ x‖ ^ 2 = 1 / 25)
    (k : Fin 13) :
    (weilGram ψ) k k = if k = 0 then (1 / 25 : ℂ) else (2 / 25 : ℂ) := by
  simp only [weilGram, Matrix.mul_apply, Matrix.conjTranspose_apply, weilV]
  have hpt (x : F2) :
      star ((halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k)) *
        ((halfWeight k : ℂ) * ψ (x + halfRep k) * ψ (x - halfRep k)) =
      ((halfWeightSq k / 625 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    congr 1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (halfWeight_nonneg k),
      mul_pow, mul_pow, halfWeight_sq k, hflat, hflat]
    ring
  simp_rw [hpt, sum_const, card_univ, show Fintype.card F2 = 25 by simp [F2, ZMod.card],
    nsmul_eq_mul]
  unfold halfWeightSq
  split_ifs <;> norm_num

/-- Every flat-amplitude state (`∀ x, ‖ψ x‖² = 1 / 25`) satisfies `49 / 625 ≤ purity ψ`, proved
in 5 lines from the diagonal Frobenius norm of `weilGram ψ`. -/
theorem purity_ge_49_625_of_flat (ψ : F2 → ℂ) (hflat : ∀ x : F2, ‖ψ x‖ ^ 2 = 1 / 25) :
    49 / 625 ≤ purity ψ := by
  have htr : purity ψ = ∑ a : Fin 13, ∑ b : Fin 13, ‖(weilGram ψ) a b‖ ^ 2 := by
    rw [← weilGram_trace_sq ψ, Matrix.trace, Complex.re_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine sum_congr rfl fun b _ => ?_
    have hba : (weilGram ψ) b a = star ((weilGram ψ) a b) := by
      have hh := congrFun (congrFun (weilGram_isHermitian ψ).eq b) a
      simpa [Matrix.conjTranspose_apply] using hh.symm
    rw [hba, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hdiag_le : (∑ a : Fin 13, ‖(weilGram ψ) a a‖ ^ 2) ≤ purity ψ := by
    rw [htr]
    refine sum_le_sum fun a _ => ?_
    exact Finset.single_le_sum (f := fun b => ‖(weilGram ψ) a b‖ ^ 2) (fun b _ => sq_nonneg _) (mem_univ a)
  have hdiag_val : (∑ a : Fin 13, ‖(weilGram ψ) a a‖ ^ 2) = 49 / 625 := by
    have hpt (a : Fin 13) : ‖(weilGram ψ) a a‖ ^ 2 = if a = 0 then (1 / 625 : ℝ) else 4 / 625 := by
      rw [weilGram_diag_of_flat ψ hflat a]
      split_ifs <;> norm_num
    simp_rw [hpt, Fin.sum_univ_succ]
    simp only [↓reduceIte, Fin.succ_ne_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  linarith

/-- Sharp spectral rigidity: a flat-amplitude state attains `purity ψ = 49 / 625` if and only if
its `13 × 13` even-Weil Gram matrix is exact diagonal `diag(1 / 25, 2 / 25, ..., 2 / 25)`. -/
theorem weilGram_eq_diagonal_of_flat_49_625 (ψ : F2 → ℂ)
    (hflat : ∀ x : F2, ‖ψ x‖ ^ 2 = 1 / 25) (hpur : purity ψ = 49 / 625) :
    weilGram ψ = Matrix.diagonal (fun k : Fin 13 => if k = 0 then (1 / 25 : ℂ) else (2 / 25 : ℂ)) := by
  have htr : (∑ a : Fin 13, ∑ b : Fin 13, ‖(weilGram ψ) a b‖ ^ 2) = 49 / 625 := by
    rw [← hpur, ← weilGram_trace_sq ψ, Matrix.trace, Complex.re_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine sum_congr rfl fun b _ => ?_
    have hba : (weilGram ψ) b a = star ((weilGram ψ) a b) := by
      have hh := congrFun (congrFun (weilGram_isHermitian ψ).eq b) a
      simpa [Matrix.conjTranspose_apply] using hh.symm
    rw [hba, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hdiag_val : (∑ a : Fin 13, ‖(weilGram ψ) a a‖ ^ 2) = 49 / 625 := by
    have hpt (a : Fin 13) : ‖(weilGram ψ) a a‖ ^ 2 = if a = 0 then (1 / 625 : ℝ) else 4 / 625 := by
      rw [weilGram_diag_of_flat ψ hflat a]
      split_ifs <;> norm_num
    simp_rw [hpt, Fin.sum_univ_succ]
    simp only [↓reduceIte, Fin.succ_ne_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hoff_sum : (∑ a : Fin 13, ∑ b ∈ univ.erase a, ‖(weilGram ψ) a b‖ ^ 2) = 0 := by
    have hsplit : (∑ a : Fin 13, ∑ b : Fin 13, ‖(weilGram ψ) a b‖ ^ 2) =
        (∑ a : Fin 13, ‖(weilGram ψ) a a‖ ^ 2) +
        ∑ a : Fin 13, ∑ b ∈ univ.erase a, ‖(weilGram ψ) a b‖ ^ 2 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun a _ => (add_sum_erase _ _ (mem_univ a)).symm
    linarith
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, weilGram_diag_of_flat ψ hflat a]
  · rw [Matrix.diagonal_apply_ne _ hab]
    have ha0 : (∑ b' ∈ univ.erase a, ‖(weilGram ψ) a b'‖ ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).mp
        hoff_sum a (mem_univ a)
    have hb0 : ‖(weilGram ψ) a b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp ha0 b
        (mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb0)

/-- Exact sharp witness 1: `weilGram splitAlltop = diag(1 / 25, 2 / 25, ..., 2 / 25)`. -/
theorem weilGram_splitAlltop_eq_diagonal :
    weilGram splitAlltop =
      Matrix.diagonal (fun k : Fin 13 => if k = 0 then (1 / 25 : ℂ) else (2 / 25 : ℂ)) := by
  refine weilGram_eq_diagonal_of_flat_49_625 splitAlltop (fun x => ?_) purity_splitAlltop
  dsimp only [splitAlltop, cubicState]
  rw [norm_div, norm_chi_wg, Complex.norm_ofNat]; norm_num

/-- Exact sharp witness 2: `weilGram irredCubic = diag(1 / 25, 2 / 25, ..., 2 / 25)`. -/
theorem weilGram_irredCubic_eq_diagonal :
    weilGram irredCubic =
      Matrix.diagonal (fun k : Fin 13 => if k = 0 then (1 / 25 : ℂ) else (2 / 25 : ℂ)) := by
  refine weilGram_eq_diagonal_of_flat_49_625 irredCubic (fun x => ?_) purity_irredCubic
  dsimp only [irredCubic, cubicState]
  rw [norm_div, norm_chi_wg, Complex.norm_ofNat]; norm_num

end
end QuquintWeilGram
