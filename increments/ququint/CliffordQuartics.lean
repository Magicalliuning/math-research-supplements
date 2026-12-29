import CubicMinimizers

/-!
# Exact 5-dimensional Clifford(2, 5) quartic algebra on `Sym⁴(ℂ²⁵)`
Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh).

Establishes the complete Gross–Nezami–Walter `Sym⁴(ℂ²⁵)` Clifford-invariant quartic structure
for two-ququint pure states on `(ℤ/5ℤ)²`:

1. **Exact quartic sum-of-squares factorization of `Q ψ = Tr(C⁴)` (`Q_eq_quartic_sos`)**:
   `Q ψ = ∑ U, ∑ V, ‖∑ t, ψ (3•t + V - 2•U) * ψ t * ψ (V - t) * ψ (2•t - V + 3•U)‖²`,
   proved via an explicit `4 × 4` linear bijection over `𝔽₅`.
2. **The fifth Clifford(2, 5) quartic invariant `cliffordE2 ψ`**:
   `cliffordE2 ψ = (1/25) * Re (∑ a : F4, symmWeyl ψ a ^ 3 * symmWeyl ψ (2 • a))`,
   where `symmWeyl ψ (u, v) = χ(3 * dot u v) * ⟨ψ | W_{u, v} | ψ⟩` satisfies
   `symmWeyl ψ (-a) = star (symmWeyl ψ a)` and `‖symmWeyl ψ a‖² = weylPow ψ a`.
   - Reality: `(∑ a : F4, symmWeyl ψ a ^ 3 * symmWeyl ψ (2 • a)).im = 0`.
   - Sharp universal Hölder/AM-GM bound: `|cliffordE2 ψ| ≤ purity ψ`.
3. **Exact `Sym⁴(ℂ²⁵)` orthogonal-involution realizations & four Clifford spectral inequalities**:
   Representing `purity ψ`, `wignerM3 ψ`, and `cliffordE2 ψ` as exact inner products of
   `ket4 ψ : F2⁴ → ℂ` with the commuting `𝔽₅⁴` Householder reflections `O3`, `O1_k`, `O2_k`:
   - `-(1 : ℝ) ≤ purity ψ + 4 * (wignerM3 ψ + cliffordE2 ψ)`
   - `wignerM3 ψ + cliffordE2 ψ ≤ 1 + purity ψ`
   - `purity ψ - (wignerM3 ψ - cliffordE2 ψ) ≤ 1`
   - `purity ψ + 4 * (wignerM3 ψ - cliffordE2 ψ) ≤ 1`
-/

open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintBipartite QuquintParity QuquintRealignment
  QuquintWignerMoments QuquintCubicMinimizers Finset
open scoped Matrix

namespace QuquintCliffordQuartics
noncomputable section

/-- Symmetric Weyl expectation `c_{u, v} = χ(3 * (u · v)) * ⟨ψ | W_{u, v} | ψ⟩`. -/
def symmWeyl (ψ : F2 → ℂ) (a : F4) : ℂ :=
  QuquintRealignment.χ (3 * dot a.1 a.2) *
    ∑ x : F2, star (ψ (x + a.1)) * QuquintRealignment.χ (dot a.2 x) * ψ x

/-- Fifth Clifford(2, 5) quartic invariant `E₂(ψ) = (1/25) Re ∑_a c_a³ c_{2a}`. -/
def cliffordE2 (ψ : F2 → ℂ) : ℝ :=
  (1 / 25 : ℝ) * (∑ a : F4, symmWeyl ψ a ^ 3 * symmWeyl ψ (2 • a)).re

/-- Four-copy state vector `|ψ⟩^{⊗ 4}` on `F2 × F2 × F2 × F2`. -/
abbrev T4 := F2 × F2 × F2 × F2

def ket4 (ψ : F2 → ℂ) (q : T4) : ℂ :=
  ψ q.1 * ψ q.2.1 * ψ q.2.2.1 * ψ q.2.2.2

private lemma omega_pow_five''' : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma norm_omega''' : ‖ω‖ = 1 := by
  unfold ω
  have h : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma chi_add''' (a b : ZMod 5) : QuquintRealignment.χ (a + b) =
    QuquintRealignment.χ a * QuquintRealignment.χ b := by
  unfold QuquintRealignment.χ
  rw [ZMod.val_add, ← pow_add]
  have hdiv : a.val + b.val = 5 * ((a.val + b.val) / 5) + (a.val + b.val) % 5 :=
    (Nat.div_add_mod (a.val + b.val) 5).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, omega_pow_five''', one_pow, one_mul]

private lemma chi_zero''' : QuquintRealignment.χ 0 = 1 := by simp [QuquintRealignment.χ]

private lemma norm_chi''' (a : ZMod 5) : ‖QuquintRealignment.χ a‖ = 1 := by
  simp [QuquintRealignment.χ, norm_omega''']

private lemma star_chi''' (a : ZMod 5) : star (QuquintRealignment.χ a) = QuquintRealignment.χ (-a) := by
  have h1 : QuquintRealignment.χ a * star (QuquintRealignment.χ a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_chi''']; simp
  have h2 : QuquintRealignment.χ a * QuquintRealignment.χ (-a) = 1 := by
    rw [← chi_add''', add_neg_cancel, chi_zero''']
  have hne : QuquintRealignment.χ a ≠ 0 := by
    intro h0; have := norm_chi''' a; simp [h0] at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma chi_ne_one''' {a : ZMod 5} (ha : a ≠ 0) : QuquintRealignment.χ a ≠ 1 := by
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

private lemma sum_chi_zmod''' (a : ZMod 5) :
    (∑ t : ZMod 5, QuquintRealignment.χ (a * t)) = if a = 0 then 5 else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [chi_zero''']
  · rw [if_neg ha]
    have hshift : QuquintRealignment.χ a * (∑ t : ZMod 5, QuquintRealignment.χ (a * t)) =
        ∑ t : ZMod 5, QuquintRealignment.χ (a * t) := by
      rw [mul_sum]
      calc
        ∑ t : ZMod 5, QuquintRealignment.χ a * QuquintRealignment.χ (a * t)
            = ∑ t : ZMod 5, QuquintRealignment.χ (a * (t + 1)) :=
              sum_congr rfl fun t _ => by rw [← chi_add''']; congr 1; ring
        _ = ∑ t : ZMod 5, QuquintRealignment.χ (a * t) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) _ _ fun _ => rfl
    have hmul : (QuquintRealignment.χ a - 1) * (∑ t : ZMod 5, QuquintRealignment.χ (a * t)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (chi_ne_one''' ha))

private lemma sum_chi_f2''' (z : F2) :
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
            simp only [e, dot, Fin.sum_univ_two, chi_add''']
            rw [mul_comm (v 0), mul_comm (v 1)]
            rfl
      _ = ∑ v0 : ZMod 5, ∑ v1 : ZMod 5, QuquintRealignment.χ (z 0 * v0) * QuquintRealignment.χ (z 1 * v1) :=
            Fintype.sum_prod_type _
      _ = (∑ v0 : ZMod 5, QuquintRealignment.χ (z 0 * v0)) *
          (∑ v1 : ZMod 5, QuquintRealignment.χ (z 1 * v1)) := by
            rw [sum_mul]; refine sum_congr rfl fun v0 _ => by rw [mul_sum]
  rw [hsplit, sum_chi_zmod''', sum_chi_zmod''']
  by_cases hz : z = 0
  · subst hz; norm_num
  · rw [if_neg hz]
    have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra h; push Not at h; apply hz
      funext i; fin_cases i <;> [exact h.1; exact h.2]
    rcases hne with h0 | h1
    · simp [h0]
    · simp [h1]

/-! ### 1. Exact quartic sum-of-squares factorization of `Q ψ = Tr(C⁴)` -/

/-- Exact sum-of-squares factorization of the realignment quartic trace `Q ψ = Tr(C⁴)`. -/
theorem Q_eq_quartic_sos (ψ : F2 → ℂ) :
    Q ψ = ∑ U : F2, ∑ V : F2,
      ‖∑ t : F2, ψ (3 • t + V - 2 • U) * ψ t * ψ (V - t) * ψ (2 • t - V + 3 • U)‖ ^ 2 := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  have htr4 : (realign ψ ^ 4).trace =
      ∑ q : T4,
        (ψ (2 • q.1 + q.2.1) * ψ (2 • q.2.1 + q.2.2.1) *
          ψ (2 • q.2.2.1 + q.2.2.2) * ψ (2 • q.2.2.2 + q.1)) *
        (star (ψ (q.1 + 2 • q.2.1)) * star (ψ (q.2.1 + 2 • q.2.2.1)) *
          star (ψ (q.2.2.1 + 2 • q.2.2.2)) * star (ψ (q.2.2.2 + 2 • q.1))) := by
    have hp4 : realign ψ ^ 4 = ((realign ψ * realign ψ) * realign ψ) * realign ψ := by
      rw [pow_succ, pow_succ, pow_succ, pow_one]
    rw [hp4]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    simp_rw [sum_mul]
    rw [sum_comm]
    conv_lhs => arg 2; ext b; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    unfold realign; ring
  have hsos_c :
      ((∑ U : F2, ∑ V : F2,
        ‖∑ t : F2, ψ (3 • t + V - 2 • U) * ψ t * ψ (V - t) * ψ (2 • t - V + 3 • U)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : T4,
        (ψ (3 • p.2.2.1 + p.2.1 - 2 • p.1) * ψ p.2.2.1 * ψ (p.2.1 - p.2.2.1) *
          ψ (2 • p.2.2.1 - p.2.1 + 3 • p.1)) *
        (star (ψ (3 • p.2.2.2 + p.2.1 - 2 • p.1)) * star (ψ p.2.2.2) *
          star (ψ (p.2.1 - p.2.2.2)) * star (ψ (2 • p.2.2.2 - p.2.1 + 3 • p.1))) := by
    rw [Complex.ofReal_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun U _ => ?_
    rw [Complex.ofReal_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun V _ => ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, sum_mul,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t' _ => ?_
    simp only [star_mul]; ring
  let e : T4 ≃ T4 :=
    { toFun := fun q =>
        (2 • q.1 + q.2.1 + 2 • q.2.2.1 + q.2.2.2,
         q.1 + 2 • q.2.1 + q.2.2.1 + 2 • q.2.2.2,
         2 • q.2.1 + q.2.2.1,
         q.1 + 2 • q.2.1)
      invFun := fun p =>
        (2 • p.1 + 4 • p.2.1 + 2 • p.2.2.1 + 3 • p.2.2.2,
         4 • p.1 + 3 • p.2.1 + 4 • p.2.2.1 + 4 • p.2.2.2,
         2 • p.1 + 4 • p.2.1 + 3 • p.2.2.1 + 2 • p.2.2.2,
         4 • p.1 + p.2.1 + p.2.2.1 + p.2.2.2)
      left_inv := fun ⟨s, r, p, q⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (2 * s i + 4 * r i + 2 * p i + 2 * q i) * h5
        · funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (3 * s i + 5 * r i + 3 * p i + 2 * q i) * h5
        · funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (2 * s i + 4 * r i + 2 * p i + 2 * q i) * h5
        · funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (2 * s i + 2 * r i + 2 * p i + q i) * h5
      right_inv := fun ⟨U, V, t, t'⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (3 * U i + 4 * V i + 3 * t i + 3 * t' i) * h5
        · funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (4 * U i + 3 * V i + 3 * t i + 3 * t' i) * h5
        · funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (2 * U i + 2 * V i + 2 * t i + 2 * t' i) * h5
        · funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (2 * U i + 2 * V i + 2 * t i + 2 * t' i) * h5 }
  have heq : (realign ψ ^ 4).trace =
      ((∑ U : F2, ∑ V : F2,
        ‖∑ t : F2, ψ (3 • t + V - 2 • U) * ψ t * ψ (V - t) * ψ (2 • t - V + 3 • U)‖ ^ 2 : ℝ) : ℂ) := by
    rw [htr4, hsos_c]
    refine Fintype.sum_equiv e _ _ fun ⟨s, r, p, q⟩ => ?_
    simp only [e, Equiv.coe_fn_mk]
    have ha1 : 3 • (2 • r + p) + (s + 2 • r + p + 2 • q) - 2 • (2 • s + r + 2 • p + q) = 2 • s + r := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (-s i + r i) * h5
    have ha2 : (s + 2 • r + p + 2 • q) - (2 • r + p) = 2 • q + s := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    have ha3 : 2 • (2 • r + p) - (s + 2 • r + p + 2 • q) + 3 • (2 • s + r + 2 • p + q) = 2 • p + q := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (s i + r i + p i) * h5
    have hb1 : 3 • (s + 2 • r) + (s + 2 • r + p + 2 • q) - 2 • (2 • s + r + 2 • p + q) = r + 2 • p := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (r i - p i) * h5
    have hb2 : (s + 2 • r + p + 2 • q) - (s + 2 • r) = p + 2 • q := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    have hb3 : 2 • (s + 2 • r) - (s + 2 • r + p + 2 • q) + 3 • (2 • s + r + 2 • p + q) = q + 2 • s := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (s i + r i + p i) * h5
    rw [ha1, ha2, ha3, hb1, hb2, hb3]; ring
  have hre := congrArg Complex.re heq
  rw [realign_trace_pow4 ψ, Complex.ofReal_re] at hre
  exact hre

/-! ### 2. Properties of `symmWeyl` and `cliffordE2`, including `|cliffordE2 ψ| ≤ purity ψ` -/

theorem norm_symmWeyl_sq (ψ : F2 → ℂ) (a : F4) : ‖symmWeyl ψ a‖ ^ 2 = weylPow ψ a := by
  unfold symmWeyl weylPow QuquintRealignment.χ
  rw [norm_mul, mul_pow, show ‖ω ^ (3 * dot a.1 a.2).val‖ = 1 by rw [norm_pow, norm_omega''', one_pow]]
  ring

theorem symmWeyl_neg (ψ : F2 → ℂ) (a : F4) : symmWeyl ψ (-a) = star (symmWeyl ψ a) := by
  rcases a with ⟨u, v⟩
  unfold symmWeyl
  simp only [Prod.fst_neg, Prod.snd_neg, star_mul, star_sum, star_chi''']
  rw [mul_comm (∑ x : F2, _), mul_sum, mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight, star_star]
  have h5 : (5 : ZMod 5) = 0 := by decide
  have harg : x + -u + u = x := by funext i; simp only [Pi.add_apply, Pi.neg_apply]; ring
  have hph : -(3 * dot u v) + -(dot v (x + -u)) = 3 * dot (-u) (-v) + dot (-v) x := by
    simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply]
    linear_combination (-u 0 * v 0 - u 1 * v 1) * h5
  rw [harg]
  symm
  calc
    QuquintRealignment.χ (-(3 * dot u v)) *
        (star (ψ (x + -u)) * (QuquintRealignment.χ (-(dot v (x + -u))) * ψ x))
        = (QuquintRealignment.χ (-(3 * dot u v)) * QuquintRealignment.χ (-(dot v (x + -u)))) *
            (star (ψ (x + -u)) * ψ x) := by ring
    _ = QuquintRealignment.χ (3 * dot (-u) (-v) + dot (-v) x) * (star (ψ (x + -u)) * ψ x) := by
          rw [← chi_add''', hph]
    _ = QuquintRealignment.χ (3 * dot (-u) (-v)) *
          (star (ψ (x + -u)) * QuquintRealignment.χ (dot (-v) x) * ψ x) := by
          rw [chi_add''']; ring

theorem cliffordE2_im_eq_zero (ψ : F2 → ℂ) :
    (∑ a : F4, symmWeyl ψ a ^ 3 * symmWeyl ψ (2 • a)).im = 0 := by
  set S : ℂ := ∑ a : F4, symmWeyl ψ a ^ 3 * symmWeyl ψ (2 • a)
  have hreal : star S = S := by
    dsimp only [S]
    rw [star_sum]
    refine Fintype.sum_equiv (Equiv.neg F4) _ _ fun a => ?_
    simp only [Equiv.neg_apply, star_mul, star_pow, ← symmWeyl_neg, smul_neg]
    ring
  have h : (star S).im = S.im := congrArg Complex.im hreal
  rw [Complex.star_def, Complex.conj_im] at h
  linarith

/-- Sharp universal bound: `|cliffordE2 ψ| ≤ purity ψ`. -/
theorem abs_cliffordE2_le_purity (ψ : F2 → ℂ) : |cliffordE2 ψ| ≤ purity ψ := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  let e2 : F4 ≃ F4 :=
    { toFun := fun a => 2 • a
      invFun := fun a => 3 • a
      left_inv := fun ⟨u, v⟩ => Prod.ext
        (by funext i; change (3 : ℕ) • ((2 : ℕ) • u) i = u i; simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]; linear_combination u i * h5)
        (by funext i; change (3 : ℕ) • ((2 : ℕ) • v) i = v i; simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]; linear_combination v i * h5)
      right_inv := fun ⟨u, v⟩ => Prod.ext
        (by funext i; change (2 : ℕ) • ((3 : ℕ) • u) i = u i; simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]; linear_combination u i * h5)
        (by funext i; change (2 : ℕ) • ((3 : ℕ) • v) i = v i; simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]; linear_combination v i * h5) }
  have htri : |(∑ a : F4, symmWeyl ψ a ^ 3 * symmWeyl ψ (2 • a)).re| ≤
      ∑ a : F4, ‖symmWeyl ψ a‖ ^ 3 * ‖symmWeyl ψ (2 • a)‖ := by
    calc
      |(∑ a : F4, symmWeyl ψ a ^ 3 * symmWeyl ψ (2 • a)).re|
          ≤ ‖∑ a : F4, symmWeyl ψ a ^ 3 * symmWeyl ψ (2 • a)‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ a : F4, ‖symmWeyl ψ a ^ 3 * symmWeyl ψ (2 • a)‖ := norm_sum_le _ _
      _ = ∑ a : F4, ‖symmWeyl ψ a‖ ^ 3 * ‖symmWeyl ψ (2 • a)‖ :=
            sum_congr rfl fun a _ => by rw [norm_mul, norm_pow]
  have hamgm (a : F4) : ‖symmWeyl ψ a‖ ^ 3 * ‖symmWeyl ψ (2 • a)‖ ≤
      (3 / 4 : ℝ) * weylPow ψ a ^ 2 + (1 / 4 : ℝ) * weylPow ψ (2 • a) ^ 2 := by
    rw [← norm_symmWeyl_sq ψ a, ← norm_symmWeyl_sq ψ (2 • a)]
    set x := ‖symmWeyl ψ a‖
    set y := ‖symmWeyl ψ (2 • a)‖
    have hx : 0 ≤ x := norm_nonneg _
    have hy : 0 ≤ y := norm_nonneg _
    have hid : (3 / 4 : ℝ) * (x ^ 2) ^ 2 + (1 / 4 : ℝ) * (y ^ 2) ^ 2 - x ^ 3 * y =
        (1 / 4 : ℝ) * (x - y) ^ 2 * (3 * x ^ 2 + 2 * x * y + y ^ 2) := by ring
    have hfac : 0 ≤ (1 / 4 : ℝ) * (x - y) ^ 2 * (3 * x ^ 2 + 2 * x * y + y ^ 2) := by
      have hq : 0 ≤ 3 * x ^ 2 + 2 * x * y + y ^ 2 := by nlinarith
      positivity
    linarith
  have hsum_le : (∑ a : F4, ‖symmWeyl ψ a‖ ^ 3 * ‖symmWeyl ψ (2 • a)‖) ≤
      ∑ a : F4, weylPow ψ a ^ 2 := by
    have h1 := sum_le_sum fun a (_ : a ∈ univ) => hamgm a
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h1
    have h2 : (∑ a : F4, weylPow ψ (2 • a) ^ 2) = ∑ a : F4, weylPow ψ a ^ 2 :=
      Fintype.sum_equiv e2 _ (fun a => weylPow ψ a ^ 2) fun _ => rfl
    rw [h2] at h1
    linarith
  have hp := purity_eq_weylPow ψ
  unfold cliffordE2
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 25)]
  linarith [htri, hsum_le, hp]

/-! ### 3. `Sym⁴(ℂ²⁵)` orthogonal-involution realizations & four Clifford spectral inequalities -/

/-- Householder involution `O3` on `F2⁴`: `y_i = 3(x₀+x₁+x₂+x₃) - x_i`. -/
def O3 : T4 ≃ T4 where
  toFun q :=
    let s := q.1 + q.2.1 + q.2.2.1 + q.2.2.2
    (3 • s - q.1, 3 • s - q.2.1, 3 • s - q.2.2.1, 3 • s - q.2.2.2)
  invFun q :=
    let s := q.1 + q.2.1 + q.2.2.1 + q.2.2.2
    (3 • s - q.1, 3 • s - q.2.1, 3 • s - q.2.2.1, 3 • s - q.2.2.2)
  left_inv := fun ⟨a, b, c, d⟩ => by
    have h5 : (5 : ZMod 5) = 0 := by decide
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (6 * a i + 6 * b i + 6 * c i + 6 * d i) * h5
  right_inv := fun ⟨a, b, c, d⟩ => by
    have h5 : (5 : ZMod 5) = 0 := by decide
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (6 * a i + 6 * b i + 6 * c i + 6 * d i) * h5

/-- Three-index Householder reflection `O1_k` fixing coordinate `k ∈ {0, 1, 2, 3}`. -/
def O1_3 : T4 ≃ T4 where
  toFun q :=
    let s := q.1 + q.2.1 + q.2.2.1
    (4 • s - q.1, 4 • s - q.2.1, 4 • s - q.2.2.1, q.2.2.2)
  invFun q :=
    let s := q.1 + q.2.1 + q.2.2.1
    (4 • s - q.1, 4 • s - q.2.1, 4 • s - q.2.2.1, q.2.2.2)
  left_inv := fun ⟨a, b, c, d⟩ => by
    have h5 : (5 : ZMod 5) = 0 := by decide
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
    · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (8 * a i + 8 * b i + 8 * c i) * h5
  right_inv := fun ⟨a, b, c, d⟩ => by
    have h5 : (5 : ZMod 5) = 0 := by decide
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
    · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (8 * a i + 8 * b i + 8 * c i) * h5

def O1_0 : T4 ≃ T4 where
  toFun q :=
    let s := q.2.1 + q.2.2.1 + q.2.2.2
    (q.1, 4 • s - q.2.1, 4 • s - q.2.2.1, 4 • s - q.2.2.2)
  invFun q :=
    let s := q.2.1 + q.2.2.1 + q.2.2.2
    (q.1, 4 • s - q.2.1, 4 • s - q.2.2.1, 4 • s - q.2.2.2)
  left_inv := fun ⟨a, b, c, d⟩ => by
    have h5 : (5 : ZMod 5) = 0 := by decide
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (8 * b i + 8 * c i + 8 * d i) * h5
  right_inv := fun ⟨a, b, c, d⟩ => by
    have h5 : (5 : ZMod 5) = 0 := by decide
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (8 * b i + 8 * c i + 8 * d i) * h5

def O1_1 : T4 ≃ T4 where
  toFun q :=
    let s := q.1 + q.2.2.1 + q.2.2.2
    (4 • s - q.1, q.2.1, 4 • s - q.2.2.1, 4 • s - q.2.2.2)
  invFun q :=
    let s := q.1 + q.2.2.1 + q.2.2.2
    (4 • s - q.1, q.2.1, 4 • s - q.2.2.1, 4 • s - q.2.2.2)
  left_inv := fun ⟨a, b, c, d⟩ => by
    have h5 : (5 : ZMod 5) = 0 := by decide
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
    · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (8 * a i + 8 * c i + 8 * d i) * h5
  right_inv := fun ⟨a, b, c, d⟩ => by
    have h5 : (5 : ZMod 5) = 0 := by decide
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
    · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (8 * a i + 8 * c i + 8 * d i) * h5

def O1_2 : T4 ≃ T4 where
  toFun q :=
    let s := q.1 + q.2.1 + q.2.2.2
    (4 • s - q.1, 4 • s - q.2.1, q.2.2.1, 4 • s - q.2.2.2)
  invFun q :=
    let s := q.1 + q.2.1 + q.2.2.2
    (4 • s - q.1, 4 • s - q.2.1, q.2.2.1, 4 • s - q.2.2.2)
  left_inv := fun ⟨a, b, c, d⟩ => by
    have h5 : (5 : ZMod 5) = 0 := by decide
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_)) <;>
    · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (8 * a i + 8 * b i + 8 * d i) * h5
  right_inv := fun ⟨a, b, c, d⟩ => by
    have h5 : (5 : ZMod 5) = 0 := by decide
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_)) <;>
    · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (8 * a i + 8 * b i + 8 * d i) * h5

/-- Exact realization of `purity ψ` as `⟨ket4 ψ ∘ O3, ket4 ψ⟩`. -/
theorem inner_ket4_O3 (ψ : F2 → ℂ) :
    (∑ q : T4, star (ket4 ψ (O3 q)) * ket4 ψ q) = ((purity ψ : ℝ) : ℂ) := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  have hpur_c : ((25 * purity ψ : ℝ) : ℂ) =
      ∑ u : F2, ∑ v : F2,
        (∑ x : F2, star (ψ (x + u)) * QuquintRealignment.χ (dot v x) * ψ x) *
        (∑ y : F2, star (ψ (y + u)) * QuquintRealignment.χ (dot v y) * ψ y) *
        star (∑ z : F2, star (ψ (z + u)) * QuquintRealignment.χ (dot v z) * ψ z) *
        star (∑ w : F2, star (ψ (w + u)) * QuquintRealignment.χ (dot v w) * ψ w) := by
    rw [purity_eq_weylPow, Fintype.sum_prod_type, Complex.ofReal_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun v _ => ?_
    have hnsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
    have h4 : ((weylPow ψ (u, v) ^ 2 : ℝ) : ℂ) = ((weylPow ψ (u, v) : ℝ) : ℂ) * ((weylPow ψ (u, v) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h4]
    unfold weylPow
    change ((‖∑ x : F2, star (ψ (x + u)) * QuquintRealignment.χ (dot v x) * ψ x‖ ^ 2 : ℝ) : ℂ) *
        ((‖∑ x : F2, star (ψ (x + u)) * QuquintRealignment.χ (dot v x) * ψ x‖ ^ 2 : ℝ) : ℂ) = _
    rw [hnsq]; ring
  have hexp :
      (∑ u : F2, ∑ v : F2,
        (∑ x : F2, star (ψ (x + u)) * QuquintRealignment.χ (dot v x) * ψ x) *
        (∑ y : F2, star (ψ (y + u)) * QuquintRealignment.χ (dot v y) * ψ y) *
        star (∑ z : F2, star (ψ (z + u)) * QuquintRealignment.χ (dot v z) * ψ z) *
        star (∑ w : F2, star (ψ (w + u)) * QuquintRealignment.χ (dot v w) * ψ w)) =
      25 * ∑ q : T4, star (ket4 ψ (O3 q)) * ket4 ψ q := by
    have hinner (u : F2) :
        (∑ v : F2,
          (∑ x : F2, star (ψ (x + u)) * QuquintRealignment.χ (dot v x) * ψ x) *
          (∑ y : F2, star (ψ (y + u)) * QuquintRealignment.χ (dot v y) * ψ y) *
          star (∑ z : F2, star (ψ (z + u)) * QuquintRealignment.χ (dot v z) * ψ z) *
          star (∑ w : F2, star (ψ (w + u)) * QuquintRealignment.χ (dot v w) * ψ w)) =
        ∑ q : T4,
          (star (ψ (q.1 + u)) * star (ψ (q.2.1 + u)) * star (ψ q.2.2.1) * star (ψ q.2.2.2)) *
          (ψ q.1 * ψ q.2.1 * ψ (q.2.2.1 + u) * ψ (q.2.2.2 + u)) *
          (if q.1 + q.2.1 - q.2.2.1 - q.2.2.2 = 0 then (25 : ℂ) else 0) := by
      have hterm (v : F2) :
          (∑ x : F2, star (ψ (x + u)) * QuquintRealignment.χ (dot v x) * ψ x) *
          (∑ y : F2, star (ψ (y + u)) * QuquintRealignment.χ (dot v y) * ψ y) *
          star (∑ z : F2, star (ψ (z + u)) * QuquintRealignment.χ (dot v z) * ψ z) *
          star (∑ w : F2, star (ψ (w + u)) * QuquintRealignment.χ (dot v w) * ψ w) =
          ∑ q : T4,
            (star (ψ (q.1 + u)) * star (ψ (q.2.1 + u)) * star (ψ q.2.2.1) * star (ψ q.2.2.2)) *
            (ψ q.1 * ψ q.2.1 * ψ (q.2.2.1 + u) * ψ (q.2.2.2 + u)) *
            QuquintRealignment.χ (dot v (q.1 + q.2.1 - q.2.2.1 - q.2.2.2)) := by
        have hassoc :
            ((∑ x : F2, star (ψ (x + u)) * QuquintRealignment.χ (dot v x) * ψ x) *
              (∑ y : F2, star (ψ (y + u)) * QuquintRealignment.χ (dot v y) * ψ y)) *
              star (∑ z : F2, star (ψ (z + u)) * QuquintRealignment.χ (dot v z) * ψ z) *
              star (∑ w : F2, star (ψ (w + u)) * QuquintRealignment.χ (dot v w) * ψ w) =
            (∑ x : F2, star (ψ (x + u)) * QuquintRealignment.χ (dot v x) * ψ x) *
              ((∑ y : F2, star (ψ (y + u)) * QuquintRealignment.χ (dot v y) * ψ y) *
                ((∑ z : F2, star (star (ψ (z + u)) * QuquintRealignment.χ (dot v z) * ψ z)) *
                  (∑ w : F2, star (star (ψ (w + u)) * QuquintRealignment.χ (dot v w) * ψ w)))) := by
          rw [star_sum]; ring
        rw [hassoc, Fintype.sum_prod_type, sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type, sum_mul, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [Fintype.sum_prod_type, sum_mul, mul_sum, mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun w _ => ?_
        simp only [star_mul, star_star, star_chi''']
        have hph : dot v x + dot v y + -(dot v z) + -(dot v w) = dot v (x + y - z - w) := by
          simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply]; ring
        calc
          star (ψ (x + u)) * QuquintRealignment.χ (dot v x) * ψ x *
              (star (ψ (y + u)) * QuquintRealignment.χ (dot v y) * ψ y *
                (star (ψ z) * (QuquintRealignment.χ (-dot v z) * ψ (z + u)) *
                  (star (ψ w) * (QuquintRealignment.χ (-dot v w) * ψ (w + u)))))
              = (star (ψ (x + u)) * star (ψ (y + u)) * star (ψ z) * star (ψ w)) *
                (ψ x * ψ y * ψ (z + u) * ψ (w + u)) *
                (QuquintRealignment.χ (dot v x) * QuquintRealignment.χ (dot v y) *
                  QuquintRealignment.χ (-dot v z) * QuquintRealignment.χ (-dot v w)) := by ring
          _ = _ := by rw [← chi_add''', ← chi_add''', ← chi_add''', hph]
      simp_rw [hterm]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← mul_sum, sum_chi_f2''']
    simp_rw [hinner]
    have hshift (u : F2) :
        (∑ q : T4,
          (star (ψ (q.1 + u)) * star (ψ (q.2.1 + u)) * star (ψ q.2.2.1) * star (ψ q.2.2.2)) *
          (ψ q.1 * ψ q.2.1 * ψ (q.2.2.1 + u) * ψ (q.2.2.2 + u)) *
          (if q.1 + q.2.1 - q.2.2.1 - q.2.2.2 = 0 then (25 : ℂ) else 0)) =
        ∑ q : T4,
          star (ket4 ψ (O3 q)) * ket4 ψ q *
          (if u = 3 • (q.2.2.1 + q.2.2.2 - q.1 - q.2.1) then (25 : ℂ) else 0) := by
      let eu : T4 ≃ T4 :=
        { toFun := fun q => (q.1, q.2.1, q.2.2.1 + u, q.2.2.2 + u)
          invFun := fun q => (q.1, q.2.1, q.2.2.1 - u, q.2.2.2 - u)
          left_inv := fun ⟨a, b, c, d⟩ => Prod.ext rfl (Prod.ext rfl (Prod.ext
            (by funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring)
            (by funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring)))
          right_inv := fun ⟨a, b, c, d⟩ => Prod.ext rfl (Prod.ext rfl (Prod.ext
            (by funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring)
            (by funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring))) }
      refine Fintype.sum_equiv eu _ _ fun ⟨x, y, z, w⟩ => ?_
      simp only [eu, Equiv.coe_fn_mk]
      have hiff : x + y - z - w = 0 ↔ u = 3 • (z + u + (w + u) - x - y) := by
        constructor
        · intro h0
          funext i; have hi := congrFun h0 i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination 3 * hi - u i * h5
        · intro hu
          funext i; have hi := congrFun hu i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
          simp only [nsmul_eq_mul, Nat.cast_ofNat] at hi
          linear_combination 2 * hi + (-x i - y i + z i + w i + 2 * u i) * h5
      by_cases hcond : u = 3 • (z + u + (w + u) - x - y)
      · rw [if_pos (hiff.mpr hcond), if_pos hcond]
        congr 1
        have hs0 : x + y - z - w = 0 := hiff.mpr hcond
        have h1 : 3 • (x + y + (z + u) + (w + u)) - x = y + u := by
          funext i; have hi := congrFun hs0 i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination -3 * hi + (x i + y i + u i) * h5
        have h2 : 3 • (x + y + (z + u) + (w + u)) - y = x + u := by
          funext i; have hi := congrFun hs0 i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination -3 * hi + (x i + y i + u i) * h5
        have h3 : 3 • (x + y + (z + u) + (w + u)) - (z + u) = w := by
          funext i; have hi := congrFun hs0 i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination 3 * hi + (z i + w i + u i) * h5
        have h4 : 3 • (x + y + (z + u) + (w + u)) - (w + u) = z := by
          funext i; have hi := congrFun hs0 i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination 3 * hi + (z i + w i + u i) * h5
        unfold ket4 O3
        simp only [Equiv.coe_fn_mk, h1, h2, h3, h4, star_mul]
        ring
      · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond, mul_zero, mul_zero]
    simp_rw [hshift]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  rw [hexp] at hpur_c
  have h25 : (25 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h25
  simpa [Complex.ofReal_mul] using hpur_c.symm

/-- Exact realization of `wignerM3 ψ` as `⟨ket4 ψ ∘ O1_3, ket4 ψ⟩` (for normalized `ψ`). -/
theorem inner_ket4_O1_3 (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ q : T4, star (ket4 ψ (O1_3 q)) * ket4 ψ q) = ((wignerM3 ψ : ℝ) : ℂ) := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  have hnorm : (∑ w : F2, star (ψ w) * ψ w) = 1 := by
    have h1 : (∑ w : F2, star (ψ w) * ψ w) = ((∑ w : F2, ‖ψ w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [h1, hn]; simp
  have hfac :
      (∑ q : T4, star (ket4 ψ (O1_3 q)) * ket4 ψ q) =
      (∑ p : F2 × F2 × F2,
        star (ψ (4 • (p.1 + p.2.1 + p.2.2) - p.1)) *
        star (ψ (4 • (p.1 + p.2.1 + p.2.2) - p.2.1)) *
        star (ψ (4 • (p.1 + p.2.1 + p.2.2) - p.2.2)) *
        (ψ p.1 * ψ p.2.1 * ψ p.2.2)) *
      (∑ w : F2, star (ψ w) * ψ w) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold ket4 O1_3; simp only [Equiv.coe_fn_mk, star_mul]; ring
  rw [hfac, hnorm, mul_one]
  -- Match triple sum with (realign ψ ^ 3).trace via (s, t, r) ↦ (2s+t, 2t+r, 2r+s)
  have htr3 : (realign ψ ^ 3).trace =
      ∑ q : F2 × F2 × F2,
        star (ψ (q.1 + 2 • q.2.1)) * star (ψ (q.2.1 + 2 • q.2.2)) * star (ψ (q.2.2 + 2 • q.1)) *
        (ψ (2 • q.1 + q.2.1) * ψ (2 • q.2.1 + q.2.2) * ψ (2 • q.2.2 + q.1)) := by
    rw [pow_three, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    refine sum_congr rfl fun r _ => ?_
    unfold realign; ring
  let e : (F2 × F2 × F2) ≃ (F2 × F2 × F2) :=
    { toFun := fun q => (2 • q.1 + q.2.1, 2 • q.2.1 + q.2.2, 2 • q.2.2 + q.1)
      invFun := fun p =>
        (p.1 + 2 • p.2.1 + 4 • p.2.2, 4 • p.1 + p.2.1 + 2 • p.2.2, 2 • p.1 + 4 • p.2.1 + p.2.2)
      left_inv := fun ⟨s, t, r⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (2 * r i + s i + t i) * h5
        · funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (r i + 2 * s i + t i) * h5
        · funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (r i + s i + 2 * t i) * h5
      right_inv := fun ⟨a, b, c⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (a i + b i + 2 * c i) * h5
        · funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (2 * a i + b i + c i) * h5
        · funext i; simp only [Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (a i + 2 * b i + c i) * h5 }
  have hmatch : (realign ψ ^ 3).trace =
      ∑ p : F2 × F2 × F2,
        star (ψ (4 • (p.1 + p.2.1 + p.2.2) - p.1)) *
        star (ψ (4 • (p.1 + p.2.1 + p.2.2) - p.2.1)) *
        star (ψ (4 • (p.1 + p.2.1 + p.2.2) - p.2.2)) *
        (ψ p.1 * ψ p.2.1 * ψ p.2.2) := by
    rw [htr3]
    refine Fintype.sum_equiv e _ _ fun ⟨s, t, r⟩ => ?_
    simp only [e, Equiv.coe_fn_mk]
    have h1 : 4 • (2 • s + t + (2 • t + r) + (2 • r + s)) - (2 • s + t) = t + 2 • r := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (2 * s i + 2 * t i + 2 * r i) * h5
    have h2 : 4 • (2 • s + t + (2 • t + r) + (2 • r + s)) - (2 • t + r) = r + 2 • s := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (2 * s i + 2 * t i + 2 * r i) * h5
    have h3 : 4 • (2 • s + t + (2 • t + r) + (2 • r + s)) - (2 • r + s) = s + 2 • t := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination (2 * s i + 2 * t i + 2 * r i) * h5
    rw [h1, h2, h3]; ring
  rw [← hmatch]
  have hreal : star ((realign ψ ^ 3).trace) = (realign ψ ^ 3).trace := by
    have hH : (realign ψ ^ 3).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_pow, (realign_isHermitian ψ).eq]
    rw [← Matrix.trace_conjTranspose, hH.eq]
  have him : ((realign ψ ^ 3).trace).im = 0 := by
    set S := (realign ψ ^ 3).trace
    have h : (star S).im = S.im := congrArg Complex.im hreal
    rw [Complex.star_def, Complex.conj_im] at h; linarith
  apply Complex.ext
  · rw [Complex.ofReal_re, realign_trace_cube_eq_wigner_cube]
  · rw [Complex.ofReal_im, him]

/-- Exact realization of `cliffordE2 ψ` as `⟨ket4 ψ ∘ (O3 ∘ O1_3), ket4 ψ⟩`. -/
theorem inner_ket4_O2_3 (ψ : F2 → ℂ) :
    (∑ q : T4, star (ket4 ψ (O3 (O1_3 q))) * ket4 ψ q) = ((cliffordE2 ψ : ℝ) : ℂ) := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  have hc_eq : ((25 * cliffordE2 ψ : ℝ) : ℂ) =
      ∑ a : F4, symmWeyl ψ a ^ 3 * symmWeyl ψ (2 • a) := by
    apply Complex.ext
    · unfold cliffordE2; simp
    · rw [Complex.ofReal_im, cliffordE2_im_eq_zero]
  have hexp :
      (∑ a : F4, symmWeyl ψ a ^ 3 * symmWeyl ψ (2 • a)) =
      25 * ∑ q : T4, star (ket4 ψ (O3 (O1_3 q))) * ket4 ψ q := by
    rw [Fintype.sum_prod_type]
    have hinner (u : F2) :
        (∑ v : F2, symmWeyl ψ (u, v) ^ 3 * symmWeyl ψ (2 • (u, v))) =
        ∑ q : T4,
          (star (ψ (q.1 + u)) * star (ψ (q.2.1 + u)) * star (ψ (q.2.2.1 + u)) *
            star (ψ (q.2.2.2 + 2 • u))) * ket4 ψ q *
          (if q.1 + q.2.1 + q.2.2.1 + 2 • q.2.2.2 + u = 0 then (25 : ℂ) else 0) := by
      have hterm (v : F2) :
          symmWeyl ψ (u, v) ^ 3 * symmWeyl ψ (2 • (u, v)) =
          ∑ q : T4,
            (star (ψ (q.1 + u)) * star (ψ (q.2.1 + u)) * star (ψ (q.2.2.1 + u)) *
              star (ψ (q.2.2.2 + 2 • u))) * ket4 ψ q *
            QuquintRealignment.χ (dot v (q.1 + q.2.1 + q.2.2.1 + 2 • q.2.2.2 + u)) := by
        unfold symmWeyl
        simp only [Prod.smul_fst, Prod.smul_snd]
        rw [pow_three]
        have hpull :
            (QuquintRealignment.χ (3 * dot u v) *
              ∑ x : F2, star (ψ (x + u)) * QuquintRealignment.χ (dot v x) * ψ x) *
            ((QuquintRealignment.χ (3 * dot u v) *
              ∑ y : F2, star (ψ (y + u)) * QuquintRealignment.χ (dot v y) * ψ y) *
             (QuquintRealignment.χ (3 * dot u v) *
              ∑ z : F2, star (ψ (z + u)) * QuquintRealignment.χ (dot v z) * ψ z)) *
            (QuquintRealignment.χ (3 * dot (2 • u) (2 • v)) *
              ∑ w : F2, star (ψ (w + 2 • u)) * QuquintRealignment.χ (dot (2 • v) w) * ψ w) =
            (QuquintRealignment.χ (3 * dot u v) * QuquintRealignment.χ (3 * dot u v) *
              QuquintRealignment.χ (3 * dot u v) * QuquintRealignment.χ (3 * dot (2 • u) (2 • v))) *
            ((∑ x : F2, star (ψ (x + u)) * QuquintRealignment.χ (dot v x) * ψ x) *
             ((∑ y : F2, star (ψ (y + u)) * QuquintRealignment.χ (dot v y) * ψ y) *
              ((∑ z : F2, star (ψ (z + u)) * QuquintRealignment.χ (dot v z) * ψ z) *
               (∑ w : F2, star (ψ (w + 2 • u)) * QuquintRealignment.χ (dot (2 • v) w) * ψ w)))) := by ring
        rw [hpull, Fintype.sum_prod_type, sum_mul, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type, sum_mul, mul_sum, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [Fintype.sum_prod_type, sum_mul, mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum, mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun w _ => ?_
        have hph : 3 * dot u v + 3 * dot u v + 3 * dot u v + 3 * dot (2 • u) (2 • v) +
            (dot v x + dot v y + dot v z + dot (2 • v) w) =
            dot v (x + y + z + 2 • w + u) := by
          simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply]
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (4 * u 0 * v 0 + 4 * u 1 * v 1) * h5
        unfold ket4
        calc
          QuquintRealignment.χ (3 * dot u v) * QuquintRealignment.χ (3 * dot u v) *
              QuquintRealignment.χ (3 * dot u v) * QuquintRealignment.χ (3 * dot (2 • u) (2 • v)) *
              (star (ψ (x + u)) * QuquintRealignment.χ (dot v x) * ψ x *
                (star (ψ (y + u)) * QuquintRealignment.χ (dot v y) * ψ y *
                  (star (ψ (z + u)) * QuquintRealignment.χ (dot v z) * ψ z *
                    (star (ψ (w + 2 • u)) * QuquintRealignment.χ (dot (2 • v) w) * ψ w))))
              = (star (ψ (x + u)) * star (ψ (y + u)) * star (ψ (z + u)) * star (ψ (w + 2 • u))) *
                (ψ x * ψ y * ψ z * ψ w) *
                ((QuquintRealignment.χ (3 * dot u v) * QuquintRealignment.χ (3 * dot u v) *
                  QuquintRealignment.χ (3 * dot u v) * QuquintRealignment.χ (3 * dot (2 • u) (2 • v))) *
                 (QuquintRealignment.χ (dot v x) * QuquintRealignment.χ (dot v y) *
                  QuquintRealignment.χ (dot v z) * QuquintRealignment.χ (dot (2 • v) w))) := by ring
          _ = _ := by simp_rw [← chi_add''']; rw [hph]
      simp_rw [hterm]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← mul_sum, sum_chi_f2''']
    simp_rw [hinner]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun ⟨a, b, c, d⟩ _ => ?_
    have hiff (u : F2) : a + b + c + 2 • d + u = 0 ↔ u = -(a + b + c + 2 • d) := by
      constructor
      · intro h0; funext i; have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
        linear_combination hi
      · intro hu; subst hu; funext i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply]; ring
    have hcollapse :
        (∑ u : F2,
          (star (ψ (a + u)) * star (ψ (b + u)) * star (ψ (c + u)) * star (ψ (d + 2 • u))) *
            ket4 ψ (a, b, c, d) *
            (if a + b + c + 2 • d + u = 0 then (25 : ℂ) else 0)) =
        25 * (star (ket4 ψ (O3 (O1_3 (a, b, c, d)))) * ket4 ψ (a, b, c, d)) := by
      have hite (u : F2) :
          (star (ψ (a + u)) * star (ψ (b + u)) * star (ψ (c + u)) * star (ψ (d + 2 • u))) *
            ket4 ψ (a, b, c, d) * (if a + b + c + 2 • d + u = 0 then (25 : ℂ) else 0) =
          if u = -(a + b + c + 2 • d) then
            25 * ((star (ψ (a + u)) * star (ψ (b + u)) * star (ψ (c + u)) *
              star (ψ (d + 2 • u))) * ket4 ψ (a, b, c, d))
          else 0 := by
        by_cases h : u = -(a + b + c + 2 • d)
        · rw [if_pos (hiff u |>.mpr h), if_pos h]; ring
        · rw [if_neg (fun h0 => h ((hiff u).mp h0)), if_neg h, mul_zero]
      simp_rw [hite]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      set u0 := -(a + b + c + 2 • d)
      have hO : O3 (O1_3 (a, b, c, d)) = (a + u0, b + u0, c + u0, d + 2 • u0) := by
        unfold O3 O1_3
        simp only [Equiv.coe_fn_mk]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · funext i; simp only [u0, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply]
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (6 * a i + 6 * b i + 6 * c i + d i) * h5
        · funext i; simp only [u0, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply]
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (6 * a i + 6 * b i + 6 * c i + d i) * h5
        · funext i; simp only [u0, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply]
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (6 * a i + 6 * b i + 6 * c i + d i) * h5
        · funext i; simp only [u0, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply]
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          linear_combination (7 * a i + 7 * b i + 7 * c i + d i) * h5
      rw [hO]
      unfold ket4
      simp only [star_mul]; ring
    exact hcollapse
  rw [hexp] at hc_eq
  have h25 : (25 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h25
  simpa [Complex.ofReal_mul] using hc_eq.symm

/-! ### Exact `S₄`-symmetry helpers & the four `Sym⁴(ℂ²⁵)` Clifford spectral inequalities -/

private lemma inner_ket4_self (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ q : T4, star (ket4 ψ q) * ket4 ψ q) = 1 := by
  have h1 : (∑ x : F2, star (ψ x) * ψ x) = 1 := by
    have ha : (∑ x : F2, star (ψ x) * ψ x) = ((∑ x : F2, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [ha, hn]; simp
  rw [Fintype.sum_prod_type]
  have hf (a : F2) : (∑ q : F2 × F2 × F2, star (ket4 ψ (a, q)) * ket4 ψ (a, q)) =
      (star (ψ a) * ψ a) * 1 := by
    rw [Fintype.sum_prod_type]
    have hf2 (b : F2) : (∑ q : F2 × F2, star (ket4 ψ (a, b, q)) * ket4 ψ (a, b, q)) =
        (star (ψ a) * ψ a) * (star (ψ b) * ψ b) * 1 := by
      rw [Fintype.sum_prod_type]
      have hf3 (c : F2) : (∑ d : F2, star (ket4 ψ (a, b, c, d)) * ket4 ψ (a, b, c, d)) =
          (star (ψ a) * ψ a) * (star (ψ b) * ψ b) * (star (ψ c) * ψ c) * 1 := by
        rw [← h1, mul_sum]
        refine sum_congr rfl fun d _ => ?_
        unfold ket4; simp only [star_mul]; ring
      simp_rw [hf3, mul_one, ← mul_sum, h1, mul_one]
    simp_rw [hf2, mul_one, ← mul_sum, h1, mul_one]
  simp_rw [hf, mul_one, h1]

private lemma inner_ket4_O1_all (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ q : T4, star (ket4 ψ (O1_0 q)) * ket4 ψ q) = ((wignerM3 ψ : ℝ) : ℂ) ∧
    (∑ q : T4, star (ket4 ψ (O1_1 q)) * ket4 ψ q) = ((wignerM3 ψ : ℝ) : ℂ) ∧
    (∑ q : T4, star (ket4 ψ (O1_2 q)) * ket4 ψ q) = ((wignerM3 ψ : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← inner_ket4_O1_3 ψ hn]
    let e : T4 ≃ T4 :=
      { toFun := fun q => (q.2.2.2, q.2.1, q.2.2.1, q.1)
        invFun := fun q => (q.2.2.2, q.2.1, q.2.2.1, q.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    refine Fintype.sum_equiv e _ _ fun ⟨a, b, c, d⟩ => ?_
    unfold ket4 O1_0 O1_3; simp only [e, Equiv.coe_fn_mk, star_mul]
    have hs : d + b + c = b + c + d := by funext i; simp only [Pi.add_apply]; ring
    rw [hs]; ring
  · rw [← inner_ket4_O1_3 ψ hn]
    let e : T4 ≃ T4 :=
      { toFun := fun q => (q.1, q.2.2.2, q.2.2.1, q.2.1)
        invFun := fun q => (q.1, q.2.2.2, q.2.2.1, q.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    refine Fintype.sum_equiv e _ _ fun ⟨a, b, c, d⟩ => ?_
    unfold ket4 O1_1 O1_3; simp only [e, Equiv.coe_fn_mk, star_mul]
    have hs : a + d + c = a + c + d := by funext i; simp only [Pi.add_apply]; ring
    rw [hs]; ring
  · rw [← inner_ket4_O1_3 ψ hn]
    let e : T4 ≃ T4 :=
      { toFun := fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1)
        invFun := fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    refine Fintype.sum_equiv e _ _ fun ⟨a, b, c, d⟩ => ?_
    unfold ket4 O1_2 O1_3; simp only [e, Equiv.coe_fn_mk, star_mul]; ring

private lemma inner_ket4_O2_all (ψ : F2 → ℂ) :
    (∑ q : T4, star (ket4 ψ (O3 (O1_0 q))) * ket4 ψ q) = ((cliffordE2 ψ : ℝ) : ℂ) ∧
    (∑ q : T4, star (ket4 ψ (O3 (O1_1 q))) * ket4 ψ q) = ((cliffordE2 ψ : ℝ) : ℂ) ∧
    (∑ q : T4, star (ket4 ψ (O3 (O1_2 q))) * ket4 ψ q) = ((cliffordE2 ψ : ℝ) : ℂ) := by
  have hO3_perm (a b c d : F2) :
      ∀ (x y z w : F2), x + y + z + w = a + b + c + d →
        3 • (x + y + z + w) = 3 • (a + b + c + d) := fun _ _ _ _ h => congrArg (3 • ·) h
  refine ⟨?_, ?_, ?_⟩
  · rw [← inner_ket4_O2_3 ψ]
    let e : T4 ≃ T4 :=
      { toFun := fun q => (q.2.2.2, q.2.1, q.2.2.1, q.1)
        invFun := fun q => (q.2.2.2, q.2.1, q.2.2.1, q.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    refine Fintype.sum_equiv e _ _ fun ⟨a, b, c, d⟩ => ?_
    unfold ket4 O3 O1_0 O1_3; simp only [e, Equiv.coe_fn_mk, star_mul]
    have hs1 : d + b + c = b + c + d := by funext i; simp only [Pi.add_apply]; ring
    rw [hs1]
    have hs2 : 4 • (b + c + d) - d + (4 • (b + c + d) - b) + (4 • (b + c + d) - c) + a =
        a + (4 • (b + c + d) - b) + (4 • (b + c + d) - c) + (4 • (b + c + d) - d) := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
    rw [hs2]; ring
  · rw [← inner_ket4_O2_3 ψ]
    let e : T4 ≃ T4 :=
      { toFun := fun q => (q.1, q.2.2.2, q.2.2.1, q.2.1)
        invFun := fun q => (q.1, q.2.2.2, q.2.2.1, q.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    refine Fintype.sum_equiv e _ _ fun ⟨a, b, c, d⟩ => ?_
    unfold ket4 O3 O1_1 O1_3; simp only [e, Equiv.coe_fn_mk, star_mul]
    have hs1 : a + d + c = a + c + d := by funext i; simp only [Pi.add_apply]; ring
    rw [hs1]
    have hs2 : 4 • (a + c + d) - a + (4 • (a + c + d) - d) + (4 • (a + c + d) - c) + b =
        4 • (a + c + d) - a + b + (4 • (a + c + d) - c) + (4 • (a + c + d) - d) := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
    rw [hs2]; ring
  · rw [← inner_ket4_O2_3 ψ]
    let e : T4 ≃ T4 :=
      { toFun := fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1)
        invFun := fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    refine Fintype.sum_equiv e _ _ fun ⟨a, b, c, d⟩ => ?_
    unfold ket4 O3 O1_2 O1_3; simp only [e, Equiv.coe_fn_mk, star_mul]
    have hs2 : 4 • (a + b + d) - a + (4 • (a + b + d) - b) + (4 • (a + b + d) - d) + c =
        4 • (a + b + d) - a + (4 • (a + b + d) - b) + c + (4 • (a + b + d) - d) := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
    rw [hs2]; ring

private lemma O3_comm_O1_0 (q : T4) : O3 (O1_0 q) = O1_0 (O3 q) := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  rcases q with ⟨a, b, c, d⟩; unfold O3 O1_0; simp only [Equiv.coe_fn_mk]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (6 * b i + 6 * c i + 6 * d i) * h5
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (-6 * a i) * h5
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (-6 * a i) * h5
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (-6 * a i) * h5

private lemma O3_comm_O1_1 (q : T4) : O3 (O1_1 q) = O1_1 (O3 q) := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  rcases q with ⟨a, b, c, d⟩; unfold O3 O1_1; simp only [Equiv.coe_fn_mk]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (-6 * b i) * h5
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (6 * a i + 6 * c i + 6 * d i) * h5
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (-6 * b i) * h5
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (-6 * b i) * h5

private lemma O3_comm_O1_2 (q : T4) : O3 (O1_2 q) = O1_2 (O3 q) := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  rcases q with ⟨a, b, c, d⟩; unfold O3 O1_2; simp only [Equiv.coe_fn_mk]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (-6 * c i) * h5
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (-6 * c i) * h5
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (6 * a i + 6 * b i + 6 * d i) * h5
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (-6 * c i) * h5

private lemma O3_comm_O1_3 (q : T4) : O3 (O1_3 q) = O1_3 (O3 q) := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  rcases q with ⟨a, b, c, d⟩; unfold O3 O1_3; simp only [Equiv.coe_fn_mk]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (-6 * d i) * h5
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (-6 * d i) * h5
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (-6 * d i) * h5
  · funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (6 * a i + 6 * b i + 6 * c i) * h5

/-- Pointwise identity: `ket4 ψ (O1_0 (O1_3 q)) = ket4 ψ (O3 (O1_0 q))`. -/
private lemma ket4_O1_0_O1_3 (ψ : F2 → ℂ) (q : T4) :
    ket4 ψ (O1_0 (O1_3 q)) = ket4 ψ (O3 (O1_0 q)) := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  rcases q with ⟨a, b, c, d⟩
  unfold ket4 O1_0 O1_3 O3; simp only [Equiv.coe_fn_mk]
  have h0 : 4 • (a + b + c) - a = 3 • (a + (4 • (b + c + d) - b) + (4 • (b + c + d) - c) +
      (4 • (b + c + d) - d)) - (4 • (b + c + d) - d) := by
    funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (-5 * b i - 5 * c i - 6 * d i) * h5
  have h1 : 4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - (4 • (a + b + c) - b) =
      3 • (a + (4 • (b + c + d) - b) + (4 • (b + c + d) - c) + (4 • (b + c + d) - d)) -
        (4 • (b + c + d) - b) := by
    funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (5 * a i - b i - c i - 5 * d i) * h5
  have h2 : 4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - (4 • (a + b + c) - c) =
      3 • (a + (4 • (b + c + d) - b) + (4 • (b + c + d) - c) + (4 • (b + c + d) - d)) -
        (4 • (b + c + d) - c) := by
    funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (5 * a i - b i - c i - 5 * d i) * h5
  have h3 : 4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - d =
      3 • (a + (4 • (b + c + d) - b) + (4 • (b + c + d) - c) + (4 • (b + c + d) - d)) - a := by
    funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (6 * a i - b i - c i - 6 * d i) * h5
  rw [h0, h1, h2, h3]; ring

/-- Coordinate permutation invariance helper: `∑ q, star (ket4 ψ (O1_j q)) * ket4 ψ (O1_k q) = cliffordE2 ψ`
for `j ≠ k`. -/
private lemma inner_O1_distinct (ψ : F2 → ℂ) :
    (∑ q : T4, star (ket4 ψ (O1_0 q)) * ket4 ψ (O1_1 q)) = ((cliffordE2 ψ : ℝ) : ℂ) ∧
    (∑ q : T4, star (ket4 ψ (O1_0 q)) * ket4 ψ (O1_2 q)) = ((cliffordE2 ψ : ℝ) : ℂ) ∧
    (∑ q : T4, star (ket4 ψ (O1_0 q)) * ket4 ψ (O1_3 q)) = ((cliffordE2 ψ : ℝ) : ℂ) ∧
    (∑ q : T4, star (ket4 ψ (O1_1 q)) * ket4 ψ (O1_2 q)) = ((cliffordE2 ψ : ℝ) : ℂ) ∧
    (∑ q : T4, star (ket4 ψ (O1_1 q)) * ket4 ψ (O1_3 q)) = ((cliffordE2 ψ : ℝ) : ℂ) ∧
    (∑ q : T4, star (ket4 ψ (O1_2 q)) * ket4 ψ (O1_3 q)) = ((cliffordE2 ψ : ℝ) : ℂ) := by
  have h03 : (∑ q : T4, star (ket4 ψ (O1_0 q)) * ket4 ψ (O1_3 q)) = ((cliffordE2 ψ : ℝ) : ℂ) := by
    rw [← (inner_ket4_O2_all ψ).1]
    refine (Fintype.sum_equiv O1_3 _ _ fun q => ?_).symm
    have hinv : O1_3 (O1_3 q) = q := O1_3.left_inv q
    rw [hinv, ket4_O1_0_O1_3]
  have hperm (e : T4 ≃ T4) (g1 g2 : T4 ≃ T4)
      (h1 : ∀ q, ket4 ψ (g1 (e q)) = ket4 ψ (O1_0 q))
      (h2 : ∀ q, ket4 ψ (g2 (e q)) = ket4 ψ (O1_3 q)) :
      (∑ q : T4, star (ket4 ψ (g1 q)) * ket4 ψ (g2 q)) = ((cliffordE2 ψ : ℝ) : ℂ) := by
    rw [← h03]
    exact (Fintype.sum_equiv e _ _ fun q => by rw [h1 q, h2 q]).symm
  refine ⟨?_, ?_, h03, ?_, ?_, ?_⟩
  · -- (0, 1): swap coords 1 and 3
    refine hperm
      { toFun := fun q => (q.1, q.2.2.2, q.2.2.1, q.2.1)
        invFun := fun q => (q.1, q.2.2.2, q.2.2.1, q.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl } O1_0 O1_1
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O1_0; simp only [Equiv.coe_fn_mk]
        have hs : d + c + b = b + c + d := by funext i; simp only [Pi.add_apply]; ring
        rw [hs]; ring)
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O1_1 O1_3; simp only [Equiv.coe_fn_mk]
        have hs : a + c + b = a + b + c := by funext i; simp only [Pi.add_apply]; ring
        rw [hs]; ring)
  · -- (0, 2): swap coords 2 and 3
    refine hperm
      { toFun := fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1)
        invFun := fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl } O1_0 O1_2
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O1_0; simp only [Equiv.coe_fn_mk]
        have hs : b + d + c = b + c + d := by funext i; simp only [Pi.add_apply]; ring
        rw [hs]; ring)
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O1_2 O1_3; simp only [Equiv.coe_fn_mk]; ring)
  · -- (1, 2): swap 0<->1 and 2<->3
    refine hperm
      { toFun := fun q => (q.2.1, q.1, q.2.2.2, q.2.2.1)
        invFun := fun q => (q.2.1, q.1, q.2.2.2, q.2.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl } O1_1 O1_2
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O1_1 O1_0; simp only [Equiv.coe_fn_mk]
        have hs : b + d + c = b + c + d := by funext i; simp only [Pi.add_apply]; ring
        rw [hs]; ring)
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O1_2 O1_3; simp only [Equiv.coe_fn_mk]
        have hs : b + a + c = a + b + c := by funext i; simp only [Pi.add_apply]; ring
        rw [hs]; ring)
  · -- (1, 3): swap 0<->1
    refine hperm
      { toFun := fun q => (q.2.1, q.1, q.2.2.1, q.2.2.2)
        invFun := fun q => (q.2.1, q.1, q.2.2.1, q.2.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl } O1_1 O1_3
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O1_1 O1_0; simp only [Equiv.coe_fn_mk]; ring)
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O1_3; simp only [Equiv.coe_fn_mk]
        have hs : b + a + c = a + b + c := by funext i; simp only [Pi.add_apply]; ring
        rw [hs]; ring)
  · -- (2, 3): swap 0<->2
    refine hperm
      { toFun := fun q => (q.2.2.1, q.2.1, q.1, q.2.2.2)
        invFun := fun q => (q.2.2.1, q.2.1, q.1, q.2.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl } O1_2 O1_3
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O1_2 O1_0; simp only [Equiv.coe_fn_mk]
        have hs : c + b + d = b + c + d := by funext i; simp only [Pi.add_apply]; ring
        rw [hs]; ring)
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O1_3; simp only [Equiv.coe_fn_mk]
        have hs : c + b + a = a + b + c := by funext i; simp only [Pi.add_apply]; ring
        rw [hs]; ring)

private lemma inner_O1_O2_distinct (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ q : T4, star (ket4 ψ (O1_0 q)) * ket4 ψ (O3 (O1_1 q))) = ((wignerM3 ψ : ℝ) : ℂ) ∧
    (∑ q : T4, star (ket4 ψ (O1_0 q)) * ket4 ψ (O3 (O1_2 q))) = ((wignerM3 ψ : ℝ) : ℂ) ∧
    (∑ q : T4, star (ket4 ψ (O1_0 q)) * ket4 ψ (O3 (O1_3 q))) = ((wignerM3 ψ : ℝ) : ℂ) ∧
    (∑ q : T4, star (ket4 ψ (O1_1 q)) * ket4 ψ (O3 (O1_2 q))) = ((wignerM3 ψ : ℝ) : ℂ) ∧
    (∑ q : T4, star (ket4 ψ (O1_1 q)) * ket4 ψ (O3 (O1_3 q))) = ((wignerM3 ψ : ℝ) : ℂ) ∧
    (∑ q : T4, star (ket4 ψ (O1_2 q)) * ket4 ψ (O3 (O1_3 q))) = ((wignerM3 ψ : ℝ) : ℂ) := by
  have hO3_invol : ∀ q : T4, O3 (O3 q) = q := O3.left_inv
  have hO1_3_invol : ∀ q : T4, O1_3 (O1_3 q) = q := O1_3.left_inv
  have h03 : (∑ q : T4, star (ket4 ψ (O1_0 q)) * ket4 ψ (O3 (O1_3 q))) = ((wignerM3 ψ : ℝ) : ℂ) := by
    rw [← (inner_ket4_O1_all ψ hn).1]
    refine (Fintype.sum_equiv (O1_3.trans O3) _ _ fun q => ?_).symm
    have hinv : O3 (O1_3 (O3 (O1_3 q))) = q := by
      rw [O3_comm_O1_3, hO3_invol, hO1_3_invol]
    simp only [Equiv.trans_apply, hinv]
    rw [← O3_comm_O1_0]
    have hO3_symm : ket4 ψ (O3 (O1_0 (O1_3 q))) = ket4 ψ (O1_0 q) := by
      have h5 : (5 : ZMod 5) = 0 := by decide
      rcases q with ⟨a, b, c, d⟩
      unfold ket4 O3 O1_0 O1_3; simp only [Equiv.coe_fn_mk]
      have h0 : 3 • (4 • (a + b + c) - a +
          (4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - (4 • (a + b + c) - b)) +
          (4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - (4 • (a + b + c) - c)) +
          (4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - d)) -
          (4 • (a + b + c) - a) = 4 • (b + c + d) - d := by
        funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
        linear_combination (54 * a i + 47 * b i + 47 * c i + 6 * d i) * h5
      have h1 : 3 • (4 • (a + b + c) - a +
          (4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - (4 • (a + b + c) - b)) +
          (4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - (4 • (a + b + c) - c)) +
          (4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - d)) -
          (4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - (4 • (a + b + c) - b)) =
          4 • (b + c + d) - b := by
        funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
        linear_combination (49 * a i + 43 * b i + 43 * c i + 5 * d i) * h5
      have h2 : 3 • (4 • (a + b + c) - a +
          (4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - (4 • (a + b + c) - b)) +
          (4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - (4 • (a + b + c) - c)) +
          (4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - d)) -
          (4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - (4 • (a + b + c) - c)) =
          4 • (b + c + d) - c := by
        funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
        linear_combination (49 * a i + 43 * b i + 43 * c i + 5 * d i) * h5
      have h3 : 3 • (4 • (a + b + c) - a +
          (4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - (4 • (a + b + c) - b)) +
          (4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - (4 • (a + b + c) - c)) +
          (4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - d)) -
          (4 • (4 • (a + b + c) - b + (4 • (a + b + c) - c) + d) - d) = a := by
        funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
        linear_combination (48 * a i + 43 * b i + 43 * c i + 6 * d i) * h5
      rw [h0, h1, h2, h3]; ring
    rw [hO3_symm]
  have hperm (e : T4 ≃ T4) (g1 g2 : T4 ≃ T4)
      (h1 : ∀ q, ket4 ψ (g1 (e q)) = ket4 ψ (O1_0 q))
      (h2 : ∀ q, ket4 ψ (O3 (g2 (e q))) = ket4 ψ (O3 (O1_3 q))) :
      (∑ q : T4, star (ket4 ψ (g1 q)) * ket4 ψ (O3 (g2 q))) = ((wignerM3 ψ : ℝ) : ℂ) := by
    rw [← h03]
    exact (Fintype.sum_equiv e _ _ fun q => by rw [h1 q, h2 q]).symm
  refine ⟨?_, ?_, h03, ?_, ?_, ?_⟩
  · refine hperm
      { toFun := fun q => (q.1, q.2.2.2, q.2.2.1, q.2.1)
        invFun := fun q => (q.1, q.2.2.2, q.2.2.1, q.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl } O1_0 O1_1
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O1_0; simp only [Equiv.coe_fn_mk]
        have hs : d + c + b = b + c + d := by funext i; simp only [Pi.add_apply]; ring
        rw [hs]; ring)
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O3 O1_1 O1_3; simp only [Equiv.coe_fn_mk]
        have hs1 : a + c + b = a + b + c := by funext i; simp only [Pi.add_apply]; ring
        rw [hs1]
        have hs2 : 4 • (a + b + c) - a + d + (4 • (a + b + c) - c) + (4 • (a + b + c) - b) =
            4 • (a + b + c) - a + (4 • (a + b + c) - b) + (4 • (a + b + c) - c) + d := by
          funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
        rw [hs2]; ring)
  · refine hperm
      { toFun := fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1)
        invFun := fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl } O1_0 O1_2
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O1_0; simp only [Equiv.coe_fn_mk]
        have hs : b + d + c = b + c + d := by funext i; simp only [Pi.add_apply]; ring
        rw [hs]; ring)
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O3 O1_2 O1_3; simp only [Equiv.coe_fn_mk]
        have hs2 : 4 • (a + b + c) - a + (4 • (a + b + c) - b) + d + (4 • (a + b + c) - c) =
            4 • (a + b + c) - a + (4 • (a + b + c) - b) + (4 • (a + b + c) - c) + d := by
          funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
        rw [hs2]; ring)
  · refine hperm
      { toFun := fun q => (q.2.1, q.1, q.2.2.2, q.2.2.1)
        invFun := fun q => (q.2.1, q.1, q.2.2.2, q.2.2.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl } O1_1 O1_2
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O1_1 O1_0; simp only [Equiv.coe_fn_mk]
        have hs : b + d + c = b + c + d := by funext i; simp only [Pi.add_apply]; ring
        rw [hs]; ring)
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O3 O1_2 O1_3; simp only [Equiv.coe_fn_mk]
        have hs1 : b + a + c = a + b + c := by funext i; simp only [Pi.add_apply]; ring
        rw [hs1]
        have hs2 : 4 • (a + b + c) - b + (4 • (a + b + c) - a) + d + (4 • (a + b + c) - c) =
            4 • (a + b + c) - a + (4 • (a + b + c) - b) + (4 • (a + b + c) - c) + d := by
          funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
        rw [hs2]; ring)
  · refine hperm
      { toFun := fun q => (q.2.1, q.1, q.2.2.1, q.2.2.2)
        invFun := fun q => (q.2.1, q.1, q.2.2.1, q.2.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl } O1_1 O1_3
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O1_1 O1_0; simp only [Equiv.coe_fn_mk]; ring)
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O3 O1_3; simp only [Equiv.coe_fn_mk]
        have hs1 : b + a + c = a + b + c := by funext i; simp only [Pi.add_apply]; ring
        rw [hs1]
        have hs2 : 4 • (a + b + c) - b + (4 • (a + b + c) - a) + (4 • (a + b + c) - c) + d =
            4 • (a + b + c) - a + (4 • (a + b + c) - b) + (4 • (a + b + c) - c) + d := by
          funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
        rw [hs2]; ring)
  · refine hperm
      { toFun := fun q => (q.2.2.1, q.2.1, q.1, q.2.2.2)
        invFun := fun q => (q.2.2.1, q.2.1, q.1, q.2.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl } O1_2 O1_3
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O1_2 O1_0; simp only [Equiv.coe_fn_mk]
        have hs : c + b + d = b + c + d := by funext i; simp only [Pi.add_apply]; ring
        rw [hs]; ring)
      (fun ⟨a, b, c, d⟩ => by
        unfold ket4 O3 O1_3; simp only [Equiv.coe_fn_mk]
        have hs1 : c + b + a = a + b + c := by funext i; simp only [Pi.add_apply]; ring
        rw [hs1]
        have hs2 : 4 • (a + b + c) - c + (4 • (a + b + c) - b) + (4 • (a + b + c) - a) + d =
            4 • (a + b + c) - a + (4 • (a + b + c) - b) + (4 • (a + b + c) - c) + d := by
          funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
        rw [hs2]; ring)

/-- Unified quadratic form identity for the four `Sym⁴(ℂ²⁵)` Clifford spectral projections. -/
private lemma sym4_quad_nonneg (ψ : F2 → ℂ) (hn : IsNormalized ψ) (α β : ℝ) :
    0 ≤ (1 + α ^ 2) + 2 * α * purity ψ +
      2 * β * ((1 + α ^ 2) * wignerM3 ψ + 2 * α * cliffordE2 ψ) +
      β ^ 2 * ((1 + α ^ 2) * (1 / 4 + 3 / 4 * cliffordE2 ψ) +
        2 * α * (1 / 4 * purity ψ + 3 / 4 * wignerM3 ψ)) := by
  let f : T4 → ℂ := ket4 ψ
  let f3 : T4 → ℂ := fun q => ket4 ψ (O3 q)
  let f1 : T4 → ℂ := fun q => (1 / 4 : ℂ) *
    (ket4 ψ (O1_0 q) + ket4 ψ (O1_1 q) + ket4 ψ (O1_2 q) + ket4 ψ (O1_3 q))
  let f2 : T4 → ℂ := fun q => (1 / 4 : ℂ) *
    (ket4 ψ (O3 (O1_0 q)) + ket4 ψ (O3 (O1_1 q)) + ket4 ψ (O3 (O1_2 q)) + ket4 ψ (O3 (O1_3 q)))
  let ip (u v : T4 → ℂ) : ℂ := ∑ q : T4, star (u q) * v q
  have hsym (u v : T4 → ℂ) (r : ℝ) (h : ip u v = (r : ℂ)) : ip v u = (r : ℂ) := by
    have hs : star (ip u v) = ip v u := by
      dsimp only [ip]; rw [star_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [star_mul, star_star, mul_comm]
    rw [← hs, h]; simp
  have hff : ip f f = 1 := inner_ket4_self ψ hn
  have hf3f3 : ip f3 f3 = 1 := by
    dsimp only [ip, f3]; exact (Fintype.sum_equiv O3 _ _ fun _ => rfl).trans hff
  have hf3f : ip f3 f = ((purity ψ : ℝ) : ℂ) := inner_ket4_O3 ψ
  have hff3 : ip f f3 = ((purity ψ : ℝ) : ℂ) := hsym f3 f _ hf3f
  have ho1 := inner_ket4_O1_all ψ hn
  have ho13 := inner_ket4_O1_3 ψ hn
  have ho2 := inner_ket4_O2_all ψ
  have ho23 := inner_ket4_O2_3 ψ
  have hO3_invol : ∀ q : T4, O3 (O3 q) = q := O3.left_inv
  have hf1f : ip f1 f = ((wignerM3 ψ : ℝ) : ℂ) := by
    dsimp only [ip, f1, f]
    have hpt (q : T4) : star ((1 / 4 : ℂ) * (ket4 ψ (O1_0 q) + ket4 ψ (O1_1 q) +
        ket4 ψ (O1_2 q) + ket4 ψ (O1_3 q))) * ket4 ψ q =
        (1 / 4 : ℂ) * (star (ket4 ψ (O1_0 q)) * ket4 ψ q + star (ket4 ψ (O1_1 q)) * ket4 ψ q +
          star (ket4 ψ (O1_2 q)) * ket4 ψ q + star (ket4 ψ (O1_3 q)) * ket4 ψ q) := by
      simp only [star_mul, star_add, star_div₀, star_one, star_ofNat]; ring
    simp only [hpt, ← mul_sum, sum_add_distrib, ho1.1, ho1.2.1, ho1.2.2, ho13]; ring
  have hff1 : ip f f1 = ((wignerM3 ψ : ℝ) : ℂ) := hsym f1 f _ hf1f
  have hf2f : ip f2 f = ((cliffordE2 ψ : ℝ) : ℂ) := by
    dsimp only [ip, f2, f]
    have hpt (q : T4) : star ((1 / 4 : ℂ) * (ket4 ψ (O3 (O1_0 q)) + ket4 ψ (O3 (O1_1 q)) +
        ket4 ψ (O3 (O1_2 q)) + ket4 ψ (O3 (O1_3 q)))) * ket4 ψ q =
        (1 / 4 : ℂ) * (star (ket4 ψ (O3 (O1_0 q))) * ket4 ψ q + star (ket4 ψ (O3 (O1_1 q))) * ket4 ψ q +
          star (ket4 ψ (O3 (O1_2 q))) * ket4 ψ q + star (ket4 ψ (O3 (O1_3 q))) * ket4 ψ q) := by
      simp only [star_mul, star_add, star_div₀, star_one, star_ofNat]; ring
    simp only [hpt, ← mul_sum, sum_add_distrib, ho2.1, ho2.2.1, ho2.2.2, ho23]; ring
  have hff2 : ip f f2 = ((cliffordE2 ψ : ℝ) : ℂ) := hsym f2 f _ hf2f
  have hf2f3 : ip f2 f3 = ((wignerM3 ψ : ℝ) : ℂ) := by
    rw [← hf1f]; dsimp only [ip, f1, f2, f3, f]
    refine (Fintype.sum_equiv O3 _ _ fun q => ?_).symm
    rw [O3_comm_O1_0, O3_comm_O1_1, O3_comm_O1_2, O3_comm_O1_3, hO3_invol]
  have hf3f2 : ip f3 f2 = ((wignerM3 ψ : ℝ) : ℂ) := hsym f2 f3 _ hf2f3
  have hf1f3 : ip f1 f3 = ((cliffordE2 ψ : ℝ) : ℂ) := by
    rw [← hf2f]; dsimp only [ip, f1, f2, f3, f]
    refine (Fintype.sum_equiv O3 _ _ fun q => ?_).symm
    rw [O3_comm_O1_0, O3_comm_O1_1, O3_comm_O1_2, O3_comm_O1_3, hO3_invol]
  have hf3f1 : ip f3 f1 = ((cliffordE2 ψ : ℝ) : ℂ) := hsym f1 f3 _ hf1f3
  have hd := inner_O1_distinct ψ
  have hdiag (g : T4 ≃ T4) : (∑ q : T4, star (ket4 ψ (g q)) * ket4 ψ (g q)) = 1 :=
    (Fintype.sum_equiv g _ _ fun _ => rfl).trans hff
  have hf1f1 : ip f1 f1 = ((1 / 4 + 3 / 4 * cliffordE2 ψ : ℝ) : ℂ) := by
    dsimp only [ip, f1]
    have hpt (q : T4) : star ((1 / 4 : ℂ) * (ket4 ψ (O1_0 q) + ket4 ψ (O1_1 q) +
        ket4 ψ (O1_2 q) + ket4 ψ (O1_3 q))) *
        ((1 / 4 : ℂ) * (ket4 ψ (O1_0 q) + ket4 ψ (O1_1 q) +
          ket4 ψ (O1_2 q) + ket4 ψ (O1_3 q))) =
        (1 / 16 : ℂ) *
          ((star (ket4 ψ (O1_0 q)) * ket4 ψ (O1_0 q) + star (ket4 ψ (O1_1 q)) * ket4 ψ (O1_1 q) +
            star (ket4 ψ (O1_2 q)) * ket4 ψ (O1_2 q) + star (ket4 ψ (O1_3 q)) * ket4 ψ (O1_3 q)) +
           (star (ket4 ψ (O1_0 q)) * ket4 ψ (O1_1 q) + star (ket4 ψ (O1_1 q)) * ket4 ψ (O1_0 q)) +
           (star (ket4 ψ (O1_0 q)) * ket4 ψ (O1_2 q) + star (ket4 ψ (O1_2 q)) * ket4 ψ (O1_0 q)) +
           (star (ket4 ψ (O1_0 q)) * ket4 ψ (O1_3 q) + star (ket4 ψ (O1_3 q)) * ket4 ψ (O1_0 q)) +
           (star (ket4 ψ (O1_1 q)) * ket4 ψ (O1_2 q) + star (ket4 ψ (O1_2 q)) * ket4 ψ (O1_1 q)) +
           (star (ket4 ψ (O1_1 q)) * ket4 ψ (O1_3 q) + star (ket4 ψ (O1_3 q)) * ket4 ψ (O1_1 q)) +
           (star (ket4 ψ (O1_2 q)) * ket4 ψ (O1_3 q) + star (ket4 ψ (O1_3 q)) * ket4 ψ (O1_2 q))) := by
      simp only [star_mul, star_add, star_div₀, star_one, star_ofNat]; ring
    have hsymS : ∀ (u v : T4 → ℂ) (r : ℝ),
        (∑ q : T4, star (u q) * v q) = (r : ℂ) → (∑ q : T4, star (v q) * u q) = (r : ℂ) := hsym
    simp only [hpt, ← mul_sum, sum_add_distrib, hdiag O1_0, hdiag O1_1, hdiag O1_2, hdiag O1_3,
      hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2,
      hsymS _ _ _ hd.1, hsymS _ _ _ hd.2.1, hsymS _ _ _ hd.2.2.1,
      hsymS _ _ _ hd.2.2.2.1, hsymS _ _ _ hd.2.2.2.2.1, hsymS _ _ _ hd.2.2.2.2.2]
    push_cast; ring
  have hf2f2 : ip f2 f2 = ((1 / 4 + 3 / 4 * cliffordE2 ψ : ℝ) : ℂ) := by
    rw [← hf1f1]; dsimp only [ip, f1, f2]
    refine (Fintype.sum_equiv O3 _ _ fun q => ?_).symm
    rw [O3_comm_O1_0, O3_comm_O1_1, O3_comm_O1_2, O3_comm_O1_3, hO3_invol]
  have hd12 := inner_O1_O2_distinct ψ hn
  have hdiag12 (g : T4 ≃ T4) (hc : ∀ q, O3 (g q) = g (O3 q)) :
      (∑ q : T4, star (ket4 ψ (g q)) * ket4 ψ (O3 (g q))) = ((purity ψ : ℝ) : ℂ) := by
    rw [← hff3]; dsimp only [ip, f, f3]
    refine Fintype.sum_equiv g _ _ fun q => ?_
    rw [hc q]
  have hsym12 (g1 g2 : T4 ≃ T4) (h1 : ∀ q, O3 (g1 q) = g1 (O3 q)) (h2 : ∀ q, O3 (g2 q) = g2 (O3 q))
      (he : (∑ q : T4, star (ket4 ψ (g1 q)) * ket4 ψ (O3 (g2 q))) = ((wignerM3 ψ : ℝ) : ℂ)) :
      (∑ q : T4, star (ket4 ψ (g2 q)) * ket4 ψ (O3 (g1 q))) = ((wignerM3 ψ : ℝ) : ℂ) := by
    have h := hsym (fun q => ket4 ψ (g1 q)) (fun q => ket4 ψ (O3 (g2 q))) _ he
    rw [← h]; dsimp only [ip]
    refine (Fintype.sum_equiv O3 _ _ fun q => ?_).symm
    rw [← h2, ← h1, hO3_invol]
  have hf1f2 : ip f1 f2 = ((1 / 4 * purity ψ + 3 / 4 * wignerM3 ψ : ℝ) : ℂ) := by
    dsimp only [ip, f1, f2]
    have hpt (q : T4) : star ((1 / 4 : ℂ) * (ket4 ψ (O1_0 q) + ket4 ψ (O1_1 q) +
        ket4 ψ (O1_2 q) + ket4 ψ (O1_3 q))) *
        ((1 / 4 : ℂ) * (ket4 ψ (O3 (O1_0 q)) + ket4 ψ (O3 (O1_1 q)) +
          ket4 ψ (O3 (O1_2 q)) + ket4 ψ (O3 (O1_3 q)))) =
        (1 / 16 : ℂ) *
          ((star (ket4 ψ (O1_0 q)) * ket4 ψ (O3 (O1_0 q)) + star (ket4 ψ (O1_1 q)) * ket4 ψ (O3 (O1_1 q)) +
            star (ket4 ψ (O1_2 q)) * ket4 ψ (O3 (O1_2 q)) + star (ket4 ψ (O1_3 q)) * ket4 ψ (O3 (O1_3 q))) +
           (star (ket4 ψ (O1_0 q)) * ket4 ψ (O3 (O1_1 q)) + star (ket4 ψ (O1_1 q)) * ket4 ψ (O3 (O1_0 q))) +
           (star (ket4 ψ (O1_0 q)) * ket4 ψ (O3 (O1_2 q)) + star (ket4 ψ (O1_2 q)) * ket4 ψ (O3 (O1_0 q))) +
           (star (ket4 ψ (O1_0 q)) * ket4 ψ (O3 (O1_3 q)) + star (ket4 ψ (O1_3 q)) * ket4 ψ (O3 (O1_0 q))) +
           (star (ket4 ψ (O1_1 q)) * ket4 ψ (O3 (O1_2 q)) + star (ket4 ψ (O1_2 q)) * ket4 ψ (O3 (O1_1 q))) +
           (star (ket4 ψ (O1_1 q)) * ket4 ψ (O3 (O1_3 q)) + star (ket4 ψ (O1_3 q)) * ket4 ψ (O3 (O1_1 q))) +
           (star (ket4 ψ (O1_2 q)) * ket4 ψ (O3 (O1_3 q)) + star (ket4 ψ (O1_3 q)) * ket4 ψ (O3 (O1_2 q)))) := by
      simp only [star_mul, star_add, star_div₀, star_one, star_ofNat]; ring
    simp only [hpt, ← mul_sum, sum_add_distrib,
      hdiag12 O1_0 O3_comm_O1_0, hdiag12 O1_1 O3_comm_O1_1, hdiag12 O1_2 O3_comm_O1_2,
      hdiag12 O1_3 O3_comm_O1_3,
      hd12.1, hd12.2.1, hd12.2.2.1, hd12.2.2.2.1, hd12.2.2.2.2.1, hd12.2.2.2.2.2,
      hsym12 O1_0 O1_1 O3_comm_O1_0 O3_comm_O1_1 hd12.1,
      hsym12 O1_0 O1_2 O3_comm_O1_0 O3_comm_O1_2 hd12.2.1,
      hsym12 O1_0 O1_3 O3_comm_O1_0 O3_comm_O1_3 hd12.2.2.1,
      hsym12 O1_1 O1_2 O3_comm_O1_1 O3_comm_O1_2 hd12.2.2.2.1,
      hsym12 O1_1 O1_3 O3_comm_O1_1 O3_comm_O1_3 hd12.2.2.2.2.1,
      hsym12 O1_2 O1_3 O3_comm_O1_2 O3_comm_O1_3 hd12.2.2.2.2.2]
    push_cast; ring
  have hf2f1 : ip f2 f1 = ((1 / 4 * purity ψ + 3 / 4 * wignerM3 ψ : ℝ) : ℂ) := hsym f1 f2 _ hf1f2
  let v : T4 → ℂ := fun q => (f q + (α : ℂ) * f3 q) + (β : ℂ) * (f1 q + (α : ℂ) * f2 q)
  have hnn : 0 ≤ ∑ q : T4, ‖v q‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hvv : ((∑ q : T4, ‖v q‖ ^ 2 : ℝ) : ℂ) = ip v v := by
    rw [Complex.ofReal_sum]; dsimp only [ip]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  have hexp : ip v v =
      (((1 + α ^ 2) + 2 * α * purity ψ +
        2 * β * ((1 + α ^ 2) * wignerM3 ψ + 2 * α * cliffordE2 ψ) +
        β ^ 2 * ((1 + α ^ 2) * (1 / 4 + 3 / 4 * cliffordE2 ψ) +
          2 * α * (1 / 4 * purity ψ + 3 / 4 * wignerM3 ψ)) : ℝ) : ℂ) := by
    have hip_add_l (u₁ u₂ w : T4 → ℂ) : ip (fun q => u₁ q + u₂ q) w = ip u₁ w + ip u₂ w := by
      dsimp only [ip]; simp only [star_add, add_mul, sum_add_distrib]
    have hip_add_r (u w₁ w₂ : T4 → ℂ) : ip u (fun q => w₁ q + w₂ q) = ip u w₁ + ip u w₂ := by
      dsimp only [ip]; simp only [mul_add, sum_add_distrib]
    have hip_smul_l (c : ℝ) (u w : T4 → ℂ) : ip (fun q => (c : ℂ) * u q) w = (c : ℂ) * ip u w := by
      dsimp only [ip]; rw [mul_sum]; refine sum_congr rfl fun q _ => ?_
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    have hip_smul_r (c : ℝ) (u w : T4 → ℂ) : ip u (fun q => (c : ℂ) * w q) = (c : ℂ) * ip u w := by
      dsimp only [ip]; rw [mul_sum]; refine sum_congr rfl fun q _ => by ring
    dsimp only [v]
    simp only [hip_add_l, hip_add_r, hip_smul_l, hip_smul_r]
    rw [hff, hf3f3, hf3f, hff3, hf1f, hff1, hf2f, hff2, hf2f3, hf3f2, hf1f3, hf3f1,
      hf1f1, hf2f2, hf1f2, hf2f1]
    push_cast; ring
  have hre := congrArg Complex.re (hvv.trans hexp)
  simp only [Complex.ofReal_re] at hre
  linarith only [hre, hnn]

/-- `Sym⁴(ℂ²⁵)` Clifford spectral bound (`P_{++} ≽ 0`): `-1 ≤ P + 4(M₃ + E₂)`. -/
theorem clifford_sym4_bound_pp (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    -(1 : ℝ) ≤ purity ψ + 4 * (wignerM3 ψ + cliffordE2 ψ) := by
  have h := sym4_quad_nonneg ψ hn 1 4; linarith

/-- `Sym⁴(ℂ²⁵)` Clifford spectral bound (`P_{+-} ≽ 0`): `M₃ + E₂ ≤ 1 + P`. -/
theorem clifford_sym4_bound_pm (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    wignerM3 ψ + cliffordE2 ψ ≤ 1 + purity ψ := by
  have h := sym4_quad_nonneg ψ hn 1 (-1); linarith

/-- `Sym⁴(ℂ²⁵)` Clifford spectral bound (`P_{-+} ≽ 0`): `P - (M₃ - E₂) ≤ 1`. -/
theorem clifford_sym4_bound_mp (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    purity ψ - (wignerM3 ψ - cliffordE2 ψ) ≤ 1 := by
  have h := sym4_quad_nonneg ψ hn (-1) 1; linarith

/-- `Sym⁴(ℂ²⁵)` Clifford spectral bound (`P_{--} ≽ 0`): `P + 4(M₃ - E₂) ≤ 1`. -/
theorem clifford_sym4_bound_mm (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    purity ψ + 4 * (wignerM3 ψ - cliffordE2 ψ) ≤ 1 := by
  have h := sym4_quad_nonneg ψ hn (-1) (-4); linarith

end
end QuquintCliffordQuartics
