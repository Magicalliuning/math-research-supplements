import CubicMinimizers

-- Source by Liuning Peng with Antigravity. Proof repairs with OpenAI Codex, 30 December 2026.

/-!
# Exact 30-Symplectic-Bipartition Partition & 4-Term Pythagorean Purity Lower Bound
Liuning Peng (@Magicalliuning), with Antigravity (Gemini Neon XHigh).

Partitions all `600` non-vertical Weyl labels `(u ≠ 0, v ∈ F₂)` on `(ℤ/5ℤ)²` into `30` pairwise
disjoint `20`-element blocks arising from `30` controlled-phase symplectic ququint–ququint
bipartitions `P(i, s)` (`i ∈ Fin 6` indexing the `6` lines of `F₂`, `s ∈ ZMod 5` indexing the
`5` controlled-phase twists `CZ_s` along each line).

Main verified theorems:
1. **Exact `30`-bipartition Schmidt purity identity (`bipartPurity_eq_weyl_sum`)**:
   For every `(i, s) : Fin 6 × ZMod 5`, the `5 × 5` partial-trace Schmidt purity `bipartPurity ψ i s`
   of the controlled-phase twisted state `φ_{i,s}(a, b) = χ(-s a b) ψ(a e_i + b h_i)` satisfies
   `5 * bipartPurity ψ i s = 5 * axisMarg ψ i + ∑_{t ≠ 0, k} weylPow ψ (t • e_i, k • f_i + (s*t) • g_i)`.
2. **Exact mean identity for each line (`sum_bipartPurity_line`, `sum_lineMarg`)**:
   - `∑ s : ZMod 5, bipartPurity ψ i s = 5 * (lineMarg ψ i + axisMarg ψ i - ipr ψ)` for every `i : Fin 6`;
   - `∑ i : Fin 6, lineMarg ψ i = 1 + 5 * ipr ψ`.
3. **Master 4-term Pythagorean purity lower bound (`purity_ge_four_term_pythagorean`)**:
   For every normalized state `ψ : F2 → ℂ`:
   `(13 c² - 2 c + 1) / 12 + axisVar ψ + margVar ψ + twistVar ψ ≤ purity ψ`,
   where `c = ipr ψ`, `axisVar` is the `24`-label vertical axis variance, `margVar` is the
   `6`-direction marginal variance `(1/4) ∑_{i : Fin 6} (μ_i - (1 + 5c)/6)²`, and `twistVar` is
   the `30`-bipartition `CZ`-twist variance `(1/20) ∑_{i, s} (γ_{i,s} - (μ_i + μ_{f_i} - c))²`.
4. **Simultaneous sharp structural constraints (`four_term_deficit_of_lt_49_625`,
   `lineMarg_window_of_lt_49_625`, `thirty_bipart_sphere_of_lt_49_625`)**:
   Every strict violation `purity ψ < 49 / 625` obeys:
   - `1 / 25 < c ∧ c < 37 / 325`;
   - `axisVar ψ + margVar ψ + twistVar ψ < (13 / 12) * (c - 1 / 25) * (37 / 325 - c) ≤ 12 / 8125`;
   - `∀ i : Fin 6, (lineMarg ψ i - (1 + 5 * c) / 6) ^ 2 < 8 / 1625`;
   - `∑ i : Fin 6, ∑ s : ZMod 5, (bipartPurity ψ i s - (lineMarg ψ i + axisMarg ψ i - c)) ^ 2 < 48 / 1625`.
5. **Exact sharpness witnesses (`four_term_tight_splitAlltop`, `four_term_tight_irredCubic`)**:
   Both Clifford-inequivalent cubic minimizers `splitAlltop` and `irredCubic` attain exact equality
   with `ipr = 1 / 25`, `axisVar = margVar = twistVar = 0`, and `purity = 49 / 625`.
-/

open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintBipartite QuquintParity QuquintRealignment
  QuquintWignerMoments QuquintCubicMinimizers Finset
open scoped Matrix ComplexOrder

namespace QuquintThirtyBipartitions
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma sum_subtype_ne_zero {α : Type*} [Fintype α] [DecidableEq α] [Zero α]
    (f : α → ℝ) :
    (∑ x : {x : α // x ≠ 0}, f x.1) = ∑ x ∈ (univ : Finset α).erase 0, f x := by
  refine Finset.sum_bij (fun x _ => x.1)
    (fun x _ => mem_erase.mpr ⟨x.2, mem_univ _⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun y hy => ⟨⟨y, (mem_erase.mp hy).1⟩, mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Direction vectors `e_0, ..., e_5` spanning the `6` lines through `0` in `F₂ = (ℤ/5ℤ)²`. -/
def eVec : Fin 6 → F2
  | 0 => ![0, 1]
  | 1 => ![1, 0]
  | 2 => ![1, 1]
  | 3 => ![1, 2]
  | 4 => ![1, 3]
  | 5 => ![1, 4]

/-- Dual axis vectors `f_i` satisfying `dot (fVec i) (eVec i) = 1`. -/
def fVec : Fin 6 → F2
  | 0 => ![0, 1]
  | _ => ![1, 0]

/-- Orthogonal vectors `g_i` satisfying `dot (gVec i) (eVec i) = 0`. -/
def gVec : Fin 6 → F2
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 4]
  | 3 => ![2, 4]
  | 4 => ![3, 4]
  | 5 => ![4, 4]

/-- Complementary coordinate vectors `h_i` satisfying `dot (fVec i) (hVec i) = 0` and
`dot (gVec i) (hVec i) = 1`. -/
def hVec : Fin 6 → F2
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | _ => ![0, 4]

/-- Coordinate map `(a, b) ↦ a • eVec i + b • hVec i` for line `i : Fin 6`. -/
def coordFun (i : Fin 6) (p : ZMod 5 × ZMod 5) : F2 :=
  p.1 • eVec i + p.2 • hVec i

/-- Computational IPR (collision probability) `c = ∑ x, ‖ψ x‖⁴`. -/
def ipr (ψ : F2 → ℂ) : ℝ :=
  ∑ x : F2, ‖ψ x‖ ^ 4

/-- Line-marginal purity `μ_i` obtained by summing probabilities along lines parallel to `eVec i`. -/
def lineMarg (ψ : F2 → ℂ) (i : Fin 6) : ℝ :=
  ∑ b : ZMod 5, (∑ a : ZMod 5, ‖ψ (coordFun i (a, b))‖ ^ 2) ^ 2

/-- Dual-axis marginal purity `μ_{f_i}` obtained by summing probabilities along lines parallel to `hVec i`. -/
def axisMarg (ψ : F2 → ℂ) (i : Fin 6) : ℝ :=
  ∑ a : ZMod 5, (∑ b : ZMod 5, ‖ψ (coordFun i (a, b))‖ ^ 2) ^ 2

/-- Controlled-phase twisted amplitude `φ_{i, s}(a, b) = χ(-s a b) * ψ(a e_i + b h_i)`. -/
def twistedAmp (ψ : F2 → ℂ) (i : Fin 6) (s : ZMod 5) (a b : ZMod 5) : ℂ :=
  QuquintRealignment.χ (-(s * a * b)) * ψ (coordFun i (a, b))

/-- Exact `5 × 5` partial-trace Schmidt purity `γ_{i, s}` of the `(i, s)` controlled-phase
symplectic bipartition (`i : Fin 6`, `s : ZMod 5`). -/
def bipartPurity (ψ : F2 → ℂ) (i : Fin 6) (s : ZMod 5) : ℝ :=
  ∑ a : ZMod 5, ∑ a' : ZMod 5,
    ‖∑ b : ZMod 5, star (twistedAmp ψ i s a' b) * twistedAmp ψ i s a b‖ ^ 2

/-- The `24`-label vertical axis variance `(1/25) ∑_{v ≠ 0} (r(0, v) - (25 c - 1)/24)²`. -/
def axisVar (ψ : F2 → ℂ) : ℝ :=
  (1 / 25 : ℝ) * ∑ v ∈ (univ : Finset F2).erase 0,
    (weylPow ψ (0, v) - (25 * ipr ψ - 1) / 24) ^ 2

/-- The `6`-direction line-marginal variance `(1/4) ∑_{i : Fin 6} (μ_i - (1 + 5 c)/6)²`. -/
def margVar (ψ : F2 → ℂ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : Fin 6, (lineMarg ψ i - (1 + 5 * ipr ψ) / 6) ^ 2

/-- The `30`-bipartition `CZ`-twist variance `(1/20) ∑_{i, s} (γ_{i, s} - (μ_i + μ_{f_i} - c))²`. -/
def twistVar (ψ : F2 → ℂ) : ℝ :=
  (1 / 20 : ℝ) * ∑ i : Fin 6, ∑ s : ZMod 5,
    (bipartPurity ψ i s - (lineMarg ψ i + axisMarg ψ i - ipr ψ)) ^ 2

private lemma dot_fe (i : Fin 6) : dot (fVec i) (eVec i) = 1 := by
  fin_cases i <;> decide

private lemma dot_fh (i : Fin 6) : dot (fVec i) (hVec i) = 0 := by
  fin_cases i <;> decide

private lemma dot_ge (i : Fin 6) : dot (gVec i) (eVec i) = 0 := by
  fin_cases i <;> decide

private lemma dot_gh (i : Fin 6) : dot (gVec i) (hVec i) = 1 := by
  fin_cases i <;> decide

private lemma dot_add_left (u v w : F2) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Fin.sum_univ_two, Pi.add_apply]; ring

private lemma dot_add_right (u v w : F2) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Fin.sum_univ_two, Pi.add_apply]; ring

private lemma dot_smul_left (c : ZMod 5) (u v : F2) : dot (c • u) v = c * dot u v := by
  simp only [dot, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot_smul_right (c : ZMod 5) (u v : F2) : dot u (c • v) = c * dot u v := by
  simp only [dot, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]; ring

private def coordInv (i : Fin 6) (x : F2) : ZMod 5 × ZMod 5 :=
  (dot (fVec i) x, dot (gVec i) x)

private lemma coord_left_inv (i : Fin 6) (p : ZMod 5 × ZMod 5) :
    coordInv i (coordFun i p) = p := by
  rcases p with ⟨a, b⟩
  simp only [coordInv, coordFun, dot_add_right, dot_smul_right, dot_fe, dot_fh, dot_ge, dot_gh,
    mul_one, mul_zero, add_zero, zero_add]

private lemma coord_right_inv (i : Fin 6) (x : F2) :
    coordFun i (coordInv i x) = x := by
  have h : ∀ i : Fin 6, ∀ a b : ZMod 5, coordFun i (coordInv i ![a, b]) = ![a, b] := by decide
  rcases (show ∃ a b : ZMod 5, x = ![a, b] from ⟨x 0, x 1, by ext j; fin_cases j <;> rfl⟩)
    with ⟨a, b, rfl⟩
  exact h i a b

private def coordEquiv (i : Fin 6) : ZMod 5 × ZMod 5 ≃ F2 where
  toFun := coordFun i
  invFun := coordInv i
  left_inv := coord_left_inv i
  right_inv := coord_right_inv i

/-- Bijection between `(Fin 6 × {t : ZMod 5 // t ≠ 0})` and `{u : F2 // u ≠ 0}` partitioning the
`24` nonzero vectors of `F₂` into the `6` lines `L_0, ..., L_5`. -/
private def nzLineToF2 (p : Fin 6 × {t : ZMod 5 // t ≠ 0}) : {u : F2 // u ≠ 0} :=
  ⟨p.2.1 • eVec p.1, by
    have h : ∀ i : Fin 6, ∀ t : ZMod 5, t ≠ 0 → t • eVec i ≠ 0 := by decide
    exact h p.1 p.2.1 p.2.2⟩

private def f2ToNzLine (u : {u : F2 // u ≠ 0}) : Fin 6 × {t : ZMod 5 // t ≠ 0} :=
  if h0 : u.1 0 = 0 then
    (0, ⟨u.1 1, fun h1 => u.2 (by ext j; fin_cases j <;> assumption)⟩)
  else
    let t := u.1 0
    let m := u.1 1 * t⁻¹
    let idx : Fin 6 :=
      match m with
      | 0 => 1
      | 1 => 2
      | 2 => 3
      | 3 => 4
      | 4 => 5
    (idx, ⟨t, h0⟩)

private lemma nzLine_left_inv (p : Fin 6 × {t : ZMod 5 // t ≠ 0}) :
    f2ToNzLine (nzLineToF2 p) = p := by
  rcases p with ⟨i, ⟨t, ht⟩⟩
  fin_cases i
  · simp [f2ToNzLine, nzLineToF2, eVec]
  · simp [f2ToNzLine, nzLineToF2, eVec, ht]
  · simp [f2ToNzLine, nzLineToF2, eVec, ht]
  · have h2 : (t * 2) * t⁻¹ = 2 := by rw [mul_comm t 2, mul_assoc, mul_inv_cancel₀ ht, mul_one]
    simp [f2ToNzLine, nzLineToF2, eVec, ht, h2]
  · have h3 : (t * 3) * t⁻¹ = 3 := by rw [mul_comm t 3, mul_assoc, mul_inv_cancel₀ ht, mul_one]
    simp [f2ToNzLine, nzLineToF2, eVec, ht, h3]
  · have h4 : (t * 4) * t⁻¹ = 4 := by rw [mul_comm t 4, mul_assoc, mul_inv_cancel₀ ht, mul_one]
    simp [f2ToNzLine, nzLineToF2, eVec, ht, h4]

private lemma nzLine_right_inv (u : {u : F2 // u ≠ 0}) :
    nzLineToF2 (f2ToNzLine u) = u := by
  rcases u with ⟨x, hx⟩
  apply Subtype.ext
  dsimp only [f2ToNzLine, nzLineToF2]
  split_ifs with h0
  · ext j; fin_cases j <;> simp [eVec, h0]
  · set m : ZMod 5 := x 1 * (x 0)⁻¹
    have hm : x 0 * m = x 1 := by
      dsimp only [m]; rw [mul_comm (x 1), ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 :=
      (by decide : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) m
    rcases hcases with h | h | h | h | h <;>
      · rw [h] at hm ⊢
        ext j; fin_cases j <;> simp [eVec, ← hm]

private def nzLineEquiv : Fin 6 × {t : ZMod 5 // t ≠ 0} ≃ {u : F2 // u ≠ 0} where
  toFun := nzLineToF2
  invFun := f2ToNzLine
  left_inv := nzLine_left_inv
  right_inv := nzLine_right_inv

/-- For each `i : Fin 6` and `t ≠ 0`, `(k, s) ↦ k • fVec i + (s * t) • gVec i` is a bijection
`ZMod 5 × ZMod 5 ≃ F₂`. -/
private def vPlaneFun (i : Fin 6) (t : ZMod 5) (p : ZMod 5 × ZMod 5) : F2 :=
  p.1 • fVec i + (p.2 * t) • gVec i

private def vPlaneInv (i : Fin 6) (t : ZMod 5) (v : F2) : ZMod 5 × ZMod 5 :=
  (dot v (eVec i), dot v (hVec i) * t⁻¹)

private lemma vPlane_left_inv (i : Fin 6) {t : ZMod 5} (ht : t ≠ 0) (p : ZMod 5 × ZMod 5) :
    vPlaneInv i t (vPlaneFun i t p) = p := by
  rcases p with ⟨k, s⟩
  simp only [vPlaneInv, vPlaneFun, dot_add_left, dot_smul_left, dot_fe, dot_fh, dot_ge, dot_gh,
    mul_one, mul_zero, add_zero, zero_add, mul_assoc, mul_inv_cancel₀ ht]

private lemma vPlane_right_inv (i : Fin 6) {t : ZMod 5} (ht : t ≠ 0) (v : F2) :
    vPlaneFun i t (vPlaneInv i t v) = v := by
  simp only [vPlaneFun, vPlaneInv, mul_assoc, inv_mul_cancel₀ ht, mul_one]
  have h : ∀ i : Fin 6, ∀ a b : ZMod 5,
      dot ![a, b] (eVec i) • fVec i + dot ![a, b] (hVec i) • gVec i = ![a, b] := by decide
  rcases (show ∃ a b : ZMod 5, v = ![a, b] from ⟨v 0, v 1, by ext j; fin_cases j <;> rfl⟩)
    with ⟨a, b, rfl⟩
  exact h i a b

private def vPlaneEquiv (i : Fin 6) {t : ZMod 5} (ht : t ≠ 0) : ZMod 5 × ZMod 5 ≃ F2 where
  toFun := vPlaneFun i t
  invFun := vPlaneInv i t
  left_inv := vPlane_left_inv i ht
  right_inv := vPlane_right_inv i ht

private lemma omega_pow_five_tb : ω ^ 5 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℕ) * (2 * ↑Real.pi * Complex.I / 5) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma norm_omega_tb : ‖ω‖ = 1 := by
  unfold ω
  have h : (2 * ↑Real.pi * Complex.I / 5 : ℂ) = ↑(2 * Real.pi / 5 : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma chi_add_tb (a b : ZMod 5) : QuquintRealignment.χ (a + b) =
    QuquintRealignment.χ a * QuquintRealignment.χ b := by
  unfold QuquintRealignment.χ
  rw [ZMod.val_add, ← pow_add]
  have hdiv : a.val + b.val = 5 * ((a.val + b.val) / 5) + (a.val + b.val) % 5 :=
    (Nat.div_add_mod (a.val + b.val) 5).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, omega_pow_five_tb, one_pow, one_mul]

private lemma chi_zero_tb : QuquintRealignment.χ 0 = 1 := by simp [QuquintRealignment.χ]

private lemma norm_chi_tb (a : ZMod 5) : ‖QuquintRealignment.χ a‖ = 1 := by
  simp [QuquintRealignment.χ, norm_omega_tb]

private lemma star_chi_tb (a : ZMod 5) : star (QuquintRealignment.χ a) = QuquintRealignment.χ (-a) := by
  have h1 : QuquintRealignment.χ a * star (QuquintRealignment.χ a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_chi_tb]; simp
  have h2 : QuquintRealignment.χ a * QuquintRealignment.χ (-a) = 1 := by
    rw [← chi_add_tb, add_neg_cancel, chi_zero_tb]
  have hne : QuquintRealignment.χ a ≠ 0 := by intro h0; have := norm_chi_tb a; simp [h0] at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma chi_ne_one_tb {a : ZMod 5} (ha : a ≠ 0) : QuquintRealignment.χ a ≠ 1 := by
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

private lemma sum_chi_zmod5_tb (a : ZMod 5) :
    (∑ t : ZMod 5, QuquintRealignment.χ (a * t)) = if a = 0 then 5 else 0 := by
  split_ifs with ha
  · subst ha; simp [chi_zero_tb]
  · have hshift : QuquintRealignment.χ a * (∑ t : ZMod 5, QuquintRealignment.χ (a * t)) =
        ∑ t : ZMod 5, QuquintRealignment.χ (a * t) := by
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) _ _ fun t => ?_
      change QuquintRealignment.χ a * QuquintRealignment.χ (a * t) =
        QuquintRealignment.χ (a * (t + 1))
      rw [mul_add, mul_one, chi_add_tb]; ring
    have hsub : (QuquintRealignment.χ a - 1) * (∑ t : ZMod 5, QuquintRealignment.χ (a * t)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (chi_ne_one_tb ha))

private lemma sum_chi_dot_F2_tb (d : F2) :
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
      Matrix.cons_val_one, chi_add_tb]
    ring_nf
  rw [heq, sum_chi_zmod5_tb, sum_chi_zmod5_tb]
  by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0
  · have hd : d = 0 := by ext i; fin_cases i <;> assumption
    rw [if_pos h0, if_pos h1, if_pos hd]; norm_num
  · have hd : d ≠ 0 := fun h => h1 (by simp [h])
    rw [if_neg h1, mul_zero, if_neg hd]
  · have hd : d ≠ 0 := fun h => h0 (by simp [h])
    rw [if_neg h0, zero_mul, if_neg hd]
  · have hd : d ≠ 0 := fun h => h0 (by simp [h])
    rw [if_neg h0, zero_mul, if_neg hd]

/-- 1D Parseval identity on `ZMod 5`: `∑ k, ‖∑ a, f a * χ(k * a)‖² = 5 * ∑ a, ‖f a‖²`. -/
private lemma parseval_zmod5 (f : ZMod 5 → ℂ) :
    (∑ k : ZMod 5, ‖∑ a : ZMod 5, f a * QuquintRealignment.χ (k * a)‖ ^ 2) =
    5 * ∑ a : ZMod 5, ‖f a‖ ^ 2 := by
  have hC :
      (∑ k : ZMod 5, (‖∑ a : ZMod 5, f a * QuquintRealignment.χ (k * a)‖ ^ 2 : ℂ)) =
      (5 : ℂ) * ∑ a : ZMod 5, (‖f a‖ ^ 2 : ℂ) := by
    have hpt (k : ZMod 5) :
        (‖∑ a : ZMod 5, f a * QuquintRealignment.χ (k * a)‖ ^ 2 : ℂ) =
        (∑ a : ZMod 5, f a * QuquintRealignment.χ (k * a)) *
          star (∑ a : ZMod 5, f a * QuquintRealignment.χ (k * a)) := by
      rw [Complex.star_def, Complex.mul_conj']
    simp_rw [hpt, star_sum, sum_mul, mul_sum, star_mul, star_chi_tb]
    rw [sum_comm]
    have hswap :
        (∑ a : ZMod 5, ∑ k : ZMod 5, ∑ b : ZMod 5,
          f a * QuquintRealignment.χ (k * a) * (QuquintRealignment.χ (-(k * b)) * star (f b))) =
        ∑ a : ZMod 5, ∑ b : ZMod 5,
          f a * star (f b) * (∑ k : ZMod 5, QuquintRealignment.χ ((a - b) * k)) := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have hch : QuquintRealignment.χ (k * a) * QuquintRealignment.χ (-(k * b)) =
          QuquintRealignment.χ ((a - b) * k) := by
        rw [← chi_add_tb]; congr 1; ring
      calc
        f a * QuquintRealignment.χ (k * a) * (QuquintRealignment.χ (-(k * b)) * star (f b))
            = f a * star (f b) * (QuquintRealignment.χ (k * a) * QuquintRealignment.χ (-(k * b))) := by ring
        _ = f a * star (f b) * QuquintRealignment.χ ((a - b) * k) := by rw [hch]
    rw [hswap]
    simp_rw [sum_chi_zmod5_tb]
    have hdiag (a : ZMod 5) :
        (∑ b : ZMod 5, f a * star (f b) * (if a - b = 0 then (5 : ℂ) else 0)) =
        5 * (‖f a‖ ^ 2 : ℂ) := by
      rw [Finset.sum_eq_single a]
      · simp only [sub_self, ↓reduceIte]
        rw [Complex.star_def, Complex.mul_conj']; ring
      · intro b _ hne
        have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne.symm
        rw [if_neg hsub, mul_zero]
      · intro h; exact absurd (mem_univ a) h
    simp_rw [hdiag]
  have hR := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, ← Complex.ofReal_pow, Complex.ofReal_re] at hR
  exact hR

/-- 2D Parseval identity on `F₂`: `∑ v : F2, weylPow ψ (u, v) = 25 * ∑ x, ‖ψ (x + u)‖² ‖ψ x‖²`. -/
private lemma sum_weylPow_v (ψ : F2 → ℂ) (u : F2) :
    (∑ v : F2, weylPow ψ (u, v)) = 25 * ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
  let g : F2 → ℂ := fun x => star (ψ (x + u)) * ψ x
  have hC :
      (∑ v : F2, (weylPow ψ (u, v) : ℂ)) = (25 : ℂ) * ∑ x : F2, (‖g x‖ ^ 2 : ℂ) := by
    have hpt (v : F2) :
        (weylPow ψ (u, v) : ℂ) =
        (∑ x : F2, g x * QuquintRealignment.χ (dot v x)) *
          star (∑ x : F2, g x * QuquintRealignment.χ (dot v x)) := by
      have hterm : (∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x) =
          ∑ x : F2, g x * QuquintRealignment.χ (dot v x) :=
        sum_congr rfl fun x _ => by simp only [g, QuquintRealignment.χ]; ring
      unfold weylPow
      rw [hterm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [hpt, star_sum, sum_mul, mul_sum, star_mul, star_chi_tb]
    rw [sum_comm]
    have hswap :
        (∑ x : F2, ∑ v : F2, ∑ y : F2,
          g x * QuquintRealignment.χ (dot v x) * (QuquintRealignment.χ (-dot v y) * star (g y))) =
        ∑ x : F2, ∑ y : F2, g x * star (g y) * (∑ v : F2, QuquintRealignment.χ (dot v (x - y))) := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      have hch : QuquintRealignment.χ (dot v x) * QuquintRealignment.χ (-dot v y) =
          QuquintRealignment.χ (dot v (x - y)) := by
        rw [← chi_add_tb]; congr 1
        simp only [dot, Fin.sum_univ_two, Pi.sub_apply]; ring
      calc
        g x * QuquintRealignment.χ (dot v x) * (QuquintRealignment.χ (-dot v y) * star (g y))
            = g x * star (g y) * (QuquintRealignment.χ (dot v x) * QuquintRealignment.χ (-dot v y)) := by ring
        _ = g x * star (g y) * QuquintRealignment.χ (dot v (x - y)) := by rw [hch]
    rw [hswap]
    simp_rw [sum_chi_dot_F2_tb]
    have hdiag (x : F2) :
        (∑ y : F2, g x * star (g y) * (if x - y = 0 then (25 : ℂ) else 0)) =
        25 * (‖g x‖ ^ 2 : ℂ) := by
      rw [Finset.sum_eq_single x]
      · simp only [sub_self, ↓reduceIte]
        rw [Complex.star_def, Complex.mul_conj']; ring
      · intro y _ hne
        have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne.symm
        rw [if_neg hsub, mul_zero]
      · intro h; exact absurd (mem_univ x) h
    simp_rw [hdiag]
  have hR := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, ← Complex.ofReal_pow, Complex.ofReal_re] at hR
  rw [hR]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [g, norm_mul, norm_star, mul_pow]

/-! ### 1. Exact `30`-symplectic-bipartition Schmidt purity and axis-marginal identities -/

private lemma coordFun_add_e (i : Fin 6) (a b t : ZMod 5) :
    coordFun i (a, b) + t • eVec i = coordFun i (a + t, b) := by
  dsimp only [coordFun]
  rw [add_smul]; abel

private lemma dot_vPlane_coord (i : Fin 6) (t k s a b : ZMod 5) :
    dot (vPlaneFun i t (k, s)) (coordFun i (a, b)) = k * a + s * t * b := by
  simp only [vPlaneFun, coordFun, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right,
    dot_fe, dot_fh, dot_ge, dot_gh]
  ring

/-- Exact Weyl-to-twisted-amplitude identification on every label of `P(i, s)`. -/
private lemma weylPow_plane_eq_twisted (ψ : F2 → ℂ) (i : Fin 6) (s t k : ZMod 5) :
    weylPow ψ (t • eVec i, vPlaneFun i t (k, s)) =
    ‖∑ a : ZMod 5,
      (∑ b : ZMod 5, star (twistedAmp ψ i s (a + t) b) * twistedAmp ψ i s a b) *
        QuquintRealignment.χ (k * a)‖ ^ 2 := by
  unfold weylPow
  congr 2
  rw [← Equiv.sum_comp (coordEquiv i), Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  change star (ψ (coordFun i (a, b) + t • eVec i)) *
      QuquintRealignment.χ (dot (vPlaneFun i t (k, s)) (coordFun i (a, b))) *
      ψ (coordFun i (a, b)) =
    star (twistedAmp ψ i s (a + t) b) * twistedAmp ψ i s a b * QuquintRealignment.χ (k * a)
  rw [coordFun_add_e, dot_vPlane_coord]
  unfold twistedAmp
  rw [star_mul, star_chi_tb]
  have hch : QuquintRealignment.χ (k * a + s * t * b) =
      QuquintRealignment.χ (-( -(s * (a + t) * b))) *
      QuquintRealignment.χ (-(s * a * b)) * QuquintRealignment.χ (k * a) := by
    rw [← chi_add_tb, ← chi_add_tb]; congr 1; ring
  rw [hch]; ring

/-- Axis (`t = 0`) sum equals `5 * axisMarg ψ i`. -/
theorem sum_weylPow_axis_line (ψ : F2 → ℂ) (i : Fin 6) :
    (∑ k : ZMod 5, weylPow ψ (0, k • fVec i)) = 5 * axisMarg ψ i := by
  have hpt (k : ZMod 5) :
      weylPow ψ (0, k • fVec i) =
      ‖∑ a : ZMod 5,
        ((∑ b : ZMod 5, ‖ψ (coordFun i (a, b))‖ ^ 2 : ℝ) : ℂ) *
          QuquintRealignment.χ (k * a)‖ ^ 2 := by
    have h0 := weylPow_plane_eq_twisted ψ i 0 0 k
    have hv0 : vPlaneFun i 0 (k, 0) = k • fVec i := by simp [vPlaneFun]
    rw [zero_smul, hv0] at h0
    rw [h0]
    congr 2
    refine sum_congr rfl fun a _ => ?_
    congr 1
    simp only [twistedAmp, zero_mul, neg_zero, chi_zero_tb, one_mul, add_zero, Complex.ofReal_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp_rw [hpt]
  rw [parseval_zmod5]
  unfold axisMarg
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]

/-- Exact `30`-bipartition identity: for every `(i, s) : Fin 6 × ZMod 5`,
`5 * bipartPurity ψ i s = 5 * axisMarg ψ i + ∑_{t ≠ 0, k} weylPow ψ (t • e_i, vPlaneFun i t (k, s))`. -/
theorem bipartPurity_eq_weyl_sum (ψ : F2 → ℂ) (i : Fin 6) (s : ZMod 5) :
    5 * bipartPurity ψ i s =
    5 * axisMarg ψ i +
      ∑ t : {t : ZMod 5 // t ≠ 0}, ∑ k : ZMod 5,
        weylPow ψ (t.1 • eVec i, vPlaneFun i t.1 (k, s)) := by
  have hfull :
      (∑ t : ZMod 5, ∑ k : ZMod 5, weylPow ψ (t • eVec i, vPlaneFun i t (k, s))) =
      5 * bipartPurity ψ i s := by
    simp_rw [weylPow_plane_eq_twisted, parseval_zmod5, ← mul_sum]
    congr 1
    rw [sum_comm]
    unfold bipartPurity
    refine sum_congr rfl fun a _ => ?_
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun t => ?_
    change ‖∑ b : ZMod 5, star (twistedAmp ψ i s (a + t) b) * twistedAmp ψ i s a b‖ ^ 2 =
      ‖∑ b : ZMod 5, star (twistedAmp ψ i s (a + t) b) * twistedAmp ψ i s a b‖ ^ 2
    rfl
  rw [← hfull, ← add_sum_erase _ _ (mem_univ (0 : ZMod 5))]
  have hax : (∑ k : ZMod 5, weylPow ψ ((0 : ZMod 5) • eVec i, vPlaneFun i 0 (k, s))) =
      5 * axisMarg ψ i := by
    have hv (k : ZMod 5) : vPlaneFun i 0 (k, s) = k • fVec i := by simp [vPlaneFun]
    simp_rw [zero_smul, hv]
    exact sum_weylPow_axis_line ψ i
  rw [hax]
  congr 1


/-- Exact mean of the `5` controlled-phase bipartition purities along line `i : Fin 6`. -/
theorem sum_bipartPurity_line (ψ : F2 → ℂ) (i : Fin 6) :
    (∑ s : ZMod 5, bipartPurity ψ i s) = 5 * (lineMarg ψ i + axisMarg ψ i - ipr ψ) := by
  have h1 :
      5 * (∑ s : ZMod 5, bipartPurity ψ i s) =
      25 * axisMarg ψ i +
        ∑ t : {t : ZMod 5 // t ≠ 0}, ∑ v : F2, weylPow ψ (t.1 • eVec i, v) := by
    rw [mul_sum]
    simp_rw [bipartPurity_eq_weyl_sum ψ i, sum_add_distrib, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul]
    congr 1
    · norm_num; ring
    · rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm]
      rw [show (∑ k : ZMod 5, ∑ s : ZMod 5, weylPow ψ (t.1 • eVec i, vPlaneFun i t.1 (k, s))) =
          ∑ p : ZMod 5 × ZMod 5, weylPow ψ (t.1 • eVec i, vPlaneFun i t.1 p) from
        (Fintype.sum_prod_type (fun p : ZMod 5 × ZMod 5 => weylPow ψ (t.1 • eVec i, vPlaneFun i t.1 p))).symm]
      exact Equiv.sum_comp (vPlaneEquiv i t.2) (fun v => weylPow ψ (t.1 • eVec i, v))
  have h2 :
      (∑ t : {t : ZMod 5 // t ≠ 0}, ∑ v : F2, weylPow ψ (t.1 • eVec i, v)) =
      25 * (lineMarg ψ i - ipr ψ) := by
    simp_rw [sum_weylPow_v, ← mul_sum]
    congr 1
    have hsum_all :
        (∑ t : ZMod 5, ∑ x : F2, ‖ψ (x + t • eVec i)‖ ^ 2 * ‖ψ x‖ ^ 2) = lineMarg ψ i := by
      have hcoord (t : ZMod 5) :
          (∑ x : F2, ‖ψ (x + t • eVec i)‖ ^ 2 * ‖ψ x‖ ^ 2) =
          ∑ a : ZMod 5, ∑ b : ZMod 5,
            ‖ψ (coordFun i (a + t, b))‖ ^ 2 * ‖ψ (coordFun i (a, b))‖ ^ 2 := by
        rw [← Equiv.sum_comp (coordEquiv i), Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        change ‖ψ (coordFun i (a, b) + t • eVec i)‖ ^ 2 * ‖ψ (coordFun i (a, b))‖ ^ 2 = _
        rw [coordFun_add_e]
      simp_rw [hcoord]
      have hswap3 :
          (∑ t : ZMod 5, ∑ a : ZMod 5, ∑ b : ZMod 5,
            ‖ψ (coordFun i (a + t, b))‖ ^ 2 * ‖ψ (coordFun i (a, b))‖ ^ 2) =
          ∑ b : ZMod 5, ∑ a : ZMod 5, ∑ t : ZMod 5,
            ‖ψ (coordFun i (a + t, b))‖ ^ 2 * ‖ψ (coordFun i (a, b))‖ ^ 2 :=
        calc
          (∑ t : ZMod 5, ∑ a : ZMod 5, ∑ b : ZMod 5,
            ‖ψ (coordFun i (a + t, b))‖ ^ 2 * ‖ψ (coordFun i (a, b))‖ ^ 2)
              = ∑ a : ZMod 5, ∑ t : ZMod 5, ∑ b : ZMod 5,
                  ‖ψ (coordFun i (a + t, b))‖ ^ 2 * ‖ψ (coordFun i (a, b))‖ ^ 2 := sum_comm
          _ = ∑ a : ZMod 5, ∑ b : ZMod 5, ∑ t : ZMod 5,
                  ‖ψ (coordFun i (a + t, b))‖ ^ 2 * ‖ψ (coordFun i (a, b))‖ ^ 2 :=
              sum_congr rfl fun _ _ => sum_comm
          _ = ∑ b : ZMod 5, ∑ a : ZMod 5, ∑ t : ZMod 5,
                  ‖ψ (coordFun i (a + t, b))‖ ^ 2 * ‖ψ (coordFun i (a, b))‖ ^ 2 := sum_comm
      rw [hswap3]
      unfold lineMarg
      refine sum_congr rfl fun b _ => ?_
      rw [sq, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_mul, mul_comm]
      congr 1
      refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun t => ?_
      change ‖ψ (coordFun i (a + t, b))‖ ^ 2 = ‖ψ (coordFun i (a + t, b))‖ ^ 2
      rfl
    have h0 : (∑ x : F2, ‖ψ (x + (0 : ZMod 5) • eVec i)‖ ^ 2 * ‖ψ x‖ ^ 2) = ipr ψ := by
      unfold ipr
      refine sum_congr rfl fun x _ => ?_
      simp only [zero_smul, add_zero]; ring
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod 5)), h0] at hsum_all
    have hsub :
        (∑ t : {t : ZMod 5 // t ≠ 0}, ∑ x : F2, ‖ψ (x + t.1 • eVec i)‖ ^ 2 * ‖ψ x‖ ^ 2) =
        ∑ t ∈ univ.erase (0 : ZMod 5), ∑ x : F2, ‖ψ (x + t • eVec i)‖ ^ 2 * ‖ψ x‖ ^ 2 :=
      sum_subtype_ne_zero fun t => ∑ x : F2, ‖ψ (x + t • eVec i)‖ ^ 2 * ‖ψ x‖ ^ 2
    linarith
  rw [h2] at h1
  linarith

/-- Exact sum of all `6` line-marginal purities: `∑ i : Fin 6, lineMarg ψ i = 1 + 5 * ipr ψ`. -/
theorem sum_lineMarg (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ i : Fin 6, lineMarg ψ i) = 1 + 5 * ipr ψ := by
  have hsum_all : (∑ u : F2, ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) = 1 := by
    rw [sum_comm]
    have hpt (x : F2) : (∑ u : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) = ‖ψ x‖ ^ 2 := by
      rw [← sum_mul]
      have hu : (∑ u : F2, ‖ψ (x + u)‖ ^ 2) = 1 :=
        (Equiv.sum_comp (Equiv.addLeft x) (fun y => ‖ψ y‖ ^ 2)).trans hn
      rw [hu, one_mul]
    simp_rw [hpt]; exact hn
  have h0 : (∑ x : F2, ‖ψ (x + 0)‖ ^ 2 * ‖ψ x‖ ^ 2) = ipr ψ := by
    unfold ipr; exact sum_congr rfl fun x _ => by simp only [add_zero]; ring
  rw [← add_sum_erase _ _ (mem_univ (0 : F2)), h0] at hsum_all
  have hnz :
      (∑ u ∈ univ.erase (0 : F2), ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) =
      ∑ i : Fin 6, (lineMarg ψ i - ipr ψ) := by
    rw [← sum_subtype_ne_zero (fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2)]
    rw [← Equiv.sum_comp nzLineEquiv]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    have hline := sum_bipartPurity_line ψ i
    have h2 :
        (∑ t : {t : ZMod 5 // t ≠ 0}, ∑ v : F2, weylPow ψ (t.1 • eVec i, v)) =
        25 * ∑ t : {t : ZMod 5 // t ≠ 0}, ∑ x : F2, ‖ψ (x + t.1 • eVec i)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
      simp_rw [sum_weylPow_v, ← mul_sum]
    have h1 :
        5 * (∑ s : ZMod 5, bipartPurity ψ i s) =
        25 * axisMarg ψ i +
          ∑ t : {t : ZMod 5 // t ≠ 0}, ∑ v : F2, weylPow ψ (t.1 • eVec i, v) := by
      rw [mul_sum]
      simp_rw [bipartPurity_eq_weyl_sum ψ i, sum_add_distrib, sum_const, card_univ, ZMod.card,
        nsmul_eq_mul]
      congr 1
      · norm_num; ring
      · rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [sum_comm]
        rw [show (∑ k : ZMod 5, ∑ s : ZMod 5, weylPow ψ (t.1 • eVec i, vPlaneFun i t.1 (k, s))) =
            ∑ p : ZMod 5 × ZMod 5, weylPow ψ (t.1 • eVec i, vPlaneFun i t.1 p) from
          (Fintype.sum_prod_type (fun p : ZMod 5 × ZMod 5 => weylPow ψ (t.1 • eVec i, vPlaneFun i t.1 p))).symm]
        exact Equiv.sum_comp (vPlaneEquiv i t.2) (fun v => weylPow ψ (t.1 • eVec i, v))
    change (∑ t : {t : ZMod 5 // t ≠ 0}, ∑ x : F2, ‖ψ (x + t.1 • eVec i)‖ ^ 2 * ‖ψ x‖ ^ 2) =
      lineMarg ψ i - ipr ψ
    linarith
  rw [hnz, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_all
  norm_num at hsum_all
  linarith

/-! ### 2. Master 4-term Pythagorean purity lower bound -/

/-- Master 4-term Pythagorean lower bound on stabilizer purity:
`(13 c² - 2 c + 1) / 12 + axisVar ψ + margVar ψ + twistVar ψ ≤ purity ψ`. -/
theorem purity_ge_four_term_pythagorean (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (13 * ipr ψ ^ 2 - 2 * ipr ψ + 1) / 12 + axisVar ψ + margVar ψ + twistVar ψ ≤ purity ψ := by
  -- Step 1: Split purity into vertical axis (u = 0) and 600 non-vertical labels (u ≠ 0)
  have hpur_split :
      25 * purity ψ =
      (1 + ∑ v ∈ (univ : Finset F2).erase 0, weylPow ψ (0, v) ^ 2) +
      ∑ i : Fin 6, ∑ s : ZMod 5, ∑ t : {t : ZMod 5 // t ≠ 0}, ∑ k : ZMod 5,
        weylPow ψ (t.1 • eVec i, vPlaneFun i t.1 (k, s)) ^ 2 := by
    have hpur : 25 * purity ψ = ∑ u : F2, ∑ v : F2, weylPow ψ (u, v) ^ 2 := by
      unfold purity weylPow
      have : (∑ u : F2, ∑ v : F2,
          (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2) ^ 2) =
          ∑ u : F2, ∑ v : F2,
            ‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 4 :=
        sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
      rw [← this]; ring
    rw [hpur, ← add_sum_erase _ _ (mem_univ (0 : F2))]
    congr 1
    · rw [← add_sum_erase _ _ (mem_univ (0 : F2))]
      have h00 : weylPow ψ (0, 0) = 1 := by
        unfold weylPow
        have hs : (∑ x : F2, star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x) = 1 := by
          have hpt (x : F2) : star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
            have hd : dot (0 : F2) x = 0 := by simp [dot]
            rw [add_zero, hd, ZMod.val_zero, pow_zero, mul_one, mul_comm, Complex.star_def,
              Complex.mul_conj', Complex.ofReal_pow]
          have hn' : (∑ x : F2, ‖ψ x‖ ^ 2) = 1 := hn
          simp_rw [hpt, ← Complex.ofReal_sum, hn', Complex.ofReal_one]
        rw [hs, norm_one, one_pow]
      rw [h00, one_pow]
    · rw [← sum_subtype_ne_zero (fun u : F2 => ∑ v : F2, weylPow ψ (u, v) ^ 2)]
      rw [← Equiv.sum_comp nzLineEquiv, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      conv_rhs =>
        rw [sum_comm]
        rw [show (∑ k : ZMod 5, ∑ s : ZMod 5, weylPow ψ (t.1 • eVec i, vPlaneFun i t.1 (k, s)) ^ 2) =
            ∑ p : ZMod 5 × ZMod 5, weylPow ψ (t.1 • eVec i, vPlaneFun i t.1 p) ^ 2 from
          (Fintype.sum_prod_type (fun p : ZMod 5 × ZMod 5 => weylPow ψ (t.1 • eVec i, vPlaneFun i t.1 p) ^ 2)).symm]
      exact (Equiv.sum_comp (vPlaneEquiv i t.2) (fun v => weylPow ψ (t.1 • eVec i, v) ^ 2)).symm
  -- Step 2: Vertical axis exact variance decomposition
  have hax_sum : (∑ v ∈ (univ : Finset F2).erase 0, weylPow ψ (0, v)) = 25 * ipr ψ - 1 := by
    have h := sum_weylPow_v ψ 0
    rw [← add_sum_erase _ _ (mem_univ (0 : F2))] at h
    have h00 : weylPow ψ (0, 0) = 1 := by
      unfold weylPow
      have hs : (∑ x : F2, star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x) = 1 := by
        have hpt (x : F2) : star (ψ (x + 0)) * ω ^ (dot 0 x).val * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
          have hd : dot (0 : F2) x = 0 := by simp [dot]
          rw [add_zero, hd, ZMod.val_zero, pow_zero, mul_one, mul_comm, Complex.star_def,
            Complex.mul_conj', Complex.ofReal_pow]
        have hn' : (∑ x : F2, ‖ψ x‖ ^ 2) = 1 := hn
        simp_rw [hpt, ← Complex.ofReal_sum, hn', Complex.ofReal_one]
      rw [hs, norm_one, one_pow]
    have hip : (∑ x : F2, ‖ψ (x + 0)‖ ^ 2 * ‖ψ x‖ ^ 2) = ipr ψ := by
      unfold ipr; exact sum_congr rfl fun x _ => by simp only [add_zero]; ring
    rw [h00, hip] at h
    linarith
  have hax_id :
      1 + ∑ v ∈ (univ : Finset F2).erase 0, weylPow ψ (0, v) ^ 2 =
      1 + (25 * ipr ψ - 1) ^ 2 / 24 + 25 * axisVar ψ := by
    have hcard : (((univ : Finset F2).erase 0).card : ℝ) = 24 := by
      have h24 : ((univ : Finset F2).erase 0).card = 24 := by decide
      exact_mod_cast h24
    unfold axisVar
    set m := (25 * ipr ψ - 1) / 24
    have hexp :
        (∑ v ∈ (univ : Finset F2).erase 0, (weylPow ψ (0, v) - m) ^ 2) =
        (∑ v ∈ (univ : Finset F2).erase 0, weylPow ψ (0, v) ^ 2) -
          2 * m * (25 * ipr ψ - 1) + 24 * m ^ 2 := by
      have hpt (v : F2) : (weylPow ψ (0, v) - m) ^ 2 =
          weylPow ψ (0, v) ^ 2 - 2 * m * weylPow ψ (0, v) + m ^ 2 := by ring
      simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, hax_sum, sum_const,
        nsmul_eq_mul, hcard]
    rw [hexp]; dsimp only [m]; ring
  -- Step 3: Cauchy-Schwarz on each of the 30 disjoint 20-element blocks P(i, s) \ {t = 0}
  have hblock (i : Fin 6) (s : ZMod 5) :
      (5 / 4 : ℝ) * (bipartPurity ψ i s - axisMarg ψ i) ^ 2 ≤
      ∑ t : {t : ZMod 5 // t ≠ 0}, ∑ k : ZMod 5,
        weylPow ψ (t.1 • eVec i, vPlaneFun i t.1 (k, s)) ^ 2 := by
    have hcard20 :
        ((univ : Finset ({t : ZMod 5 // t ≠ 0} × ZMod 5)).card : ℝ) = 20 := by
      have h1 : Fintype.card {t : ZMod 5 // t ≠ 0} = 4 := by decide
      have h2 : Fintype.card ({t : ZMod 5 // t ≠ 0} × ZMod 5) = 20 := by
        rw [Fintype.card_prod, h1, ZMod.card]
      rw [card_univ]
      exact_mod_cast h2
    have hsum_blk :
        (∑ p : {t : ZMod 5 // t ≠ 0} × ZMod 5,
          weylPow ψ (p.1.1 • eVec i, vPlaneFun i p.1.1 (p.2, s))) =
        5 * (bipartPurity ψ i s - axisMarg ψ i) := by
      rw [Fintype.sum_prod_type]
      linarith [bipartPurity_eq_weyl_sum ψ i s]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ({t : ZMod 5 // t ≠ 0} × ZMod 5)))
      (f := fun p => weylPow ψ (p.1.1 • eVec i, vPlaneFun i p.1.1 (p.2, s)))
    rw [hcard20, hsum_blk, Fintype.sum_prod_type] at hcs
    linarith
  -- Step 4: Exact variance decomposition across s : ZMod 5 and i : Fin 6
  have h30_id :
      (∑ i : Fin 6, ∑ s : ZMod 5, (5 / 4 : ℝ) * (bipartPurity ψ i s - axisMarg ψ i) ^ 2) =
      25 * (1 - ipr ψ) ^ 2 / 24 + 25 * margVar ψ + 25 * twistVar ψ := by
    have hline_id (i : Fin 6) :
        (∑ s : ZMod 5, (bipartPurity ψ i s - axisMarg ψ i) ^ 2) =
        5 * (lineMarg ψ i - ipr ψ) ^ 2 +
        ∑ s : ZMod 5, (bipartPurity ψ i s - (lineMarg ψ i + axisMarg ψ i - ipr ψ)) ^ 2 := by
      set d := lineMarg ψ i - ipr ψ
      have hsum_d : (∑ s : ZMod 5, (bipartPurity ψ i s - axisMarg ψ i)) = 5 * d := by
        rw [sum_sub_distrib, sum_bipartPurity_line ψ i, sum_const, card_univ, ZMod.card,
          nsmul_eq_mul]
        dsimp only [d]; ring
      have hexp :
          (∑ s : ZMod 5, (bipartPurity ψ i s - (lineMarg ψ i + axisMarg ψ i - ipr ψ)) ^ 2) =
          (∑ s : ZMod 5, (bipartPurity ψ i s - axisMarg ψ i) ^ 2) - 2 * d * (5 * d) + 5 * d ^ 2 := by
        have hpt (s : ZMod 5) :
            (bipartPurity ψ i s - (lineMarg ψ i + axisMarg ψ i - ipr ψ)) ^ 2 =
            (bipartPurity ψ i s - axisMarg ψ i) ^ 2 - 2 * d * (bipartPurity ψ i s - axisMarg ψ i) + d ^ 2 := by
          dsimp only [d]; ring
        simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_d, sum_const, card_univ,
          ZMod.card, nsmul_eq_mul]
        norm_num
      linarith
    have hmarg_id :
        (∑ i : Fin 6, (lineMarg ψ i - ipr ψ) ^ 2) =
        (1 - ipr ψ) ^ 2 / 6 + ∑ i : Fin 6, (lineMarg ψ i - (1 + 5 * ipr ψ) / 6) ^ 2 := by
      set m := (1 - ipr ψ) / 6
      have hsum_m : (∑ i : Fin 6, (lineMarg ψ i - ipr ψ)) = 1 - ipr ψ := by
        rw [sum_sub_distrib, sum_lineMarg ψ hn, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      have hexp :
          (∑ i : Fin 6, (lineMarg ψ i - (1 + 5 * ipr ψ) / 6) ^ 2) =
          (∑ i : Fin 6, (lineMarg ψ i - ipr ψ) ^ 2) - 2 * m * (1 - ipr ψ) + 6 * m ^ 2 := by
        have hpt (i : Fin 6) :
            (lineMarg ψ i - (1 + 5 * ipr ψ) / 6) ^ 2 =
            (lineMarg ψ i - ipr ψ) ^ 2 - 2 * m * (lineMarg ψ i - ipr ψ) + m ^ 2 := by
          dsimp only [m]; ring
        simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_m, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        norm_num
      rw [hexp]; dsimp only [m]; ring
    simp_rw [← mul_sum, hline_id, sum_add_distrib, ← mul_sum, hmarg_id]
    unfold margVar twistVar
    ring
  have hsum_blk :
      (∑ i : Fin 6, ∑ s : ZMod 5, (5 / 4 : ℝ) * (bipartPurity ψ i s - axisMarg ψ i) ^ 2) ≤
      ∑ i : Fin 6, ∑ s : ZMod 5, ∑ t : {t : ZMod 5 // t ≠ 0}, ∑ k : ZMod 5,
        weylPow ψ (t.1 • eVec i, vPlaneFun i t.1 (k, s)) ^ 2 :=
    sum_le_sum fun i _ => sum_le_sum fun s _ => hblock i s
  have hcomb :
      25 * ((13 * ipr ψ ^ 2 - 2 * ipr ψ + 1) / 12 + axisVar ψ + margVar ψ + twistVar ψ) =
      (1 + (25 * ipr ψ - 1) ^ 2 / 24 + 25 * axisVar ψ) +
      (25 * (1 - ipr ψ) ^ 2 / 24 + 25 * margVar ψ + 25 * twistVar ψ) := by ring
  linarith

/-! ### 3. Simultaneous sharp structural constraints whenever `purity ψ < 49 / 625` -/

theorem axisVar_nonneg (ψ : F2 → ℂ) : 0 ≤ axisVar ψ :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)

theorem margVar_nonneg (ψ : F2 → ℂ) : 0 ≤ margVar ψ :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)

theorem twistVar_nonneg (ψ : F2 → ℂ) : 0 ≤ twistVar ψ :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- Exact coupled deficit bound for any strict violation `purity ψ < 49 / 625`. -/
theorem four_term_deficit_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) :
    1 / 25 < ipr ψ ∧ ipr ψ < 37 / 325 ∧
    axisVar ψ + margVar ψ + twistVar ψ < (13 / 12) * (ipr ψ - 1 / 25) * (37 / 325 - ipr ψ) ∧
    axisVar ψ + margVar ψ + twistVar ψ < 12 / 8125 := by
  have hmain := purity_ge_four_term_pythagorean ψ hn
  have hfac : 49 / 625 - (13 * ipr ψ ^ 2 - 2 * ipr ψ + 1) / 12 =
      (13 / 12) * (ipr ψ - 1 / 25) * (37 / 325 - ipr ψ) := by ring
  have hcap : (13 / 12) * (ipr ψ - 1 / 25) * (37 / 325 - ipr ψ) ≤ 12 / 8125 := by
    nlinarith [sq_nonneg (ipr ψ - 1 / 13)]
  have hlt : axisVar ψ + margVar ψ + twistVar ψ <
      (13 / 12) * (ipr ψ - 1 / 25) * (37 / 325 - ipr ψ) := by
    linarith only [hmain, hbad, hfac]
  have hpos : 0 < (13 / 12) * (ipr ψ - 1 / 25) * (37 / 325 - ipr ψ) := by
    linarith only [hlt, axisVar_nonneg ψ, margVar_nonneg ψ, twistVar_nonneg ψ]
  have hc_lo : 1 / 25 < ipr ψ := by nlinarith only [hpos]
  have hc_hi : ipr ψ < 37 / 325 := by nlinarith only [hpos]
  exact ⟨hc_lo, hc_hi, hlt, lt_of_lt_of_le hlt hcap⟩

/-- Simultaneous sharp deviation window on all `6` line-marginals `lineMarg ψ i`. -/
theorem lineMarg_window_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) (i₀ : Fin 6) :
    (lineMarg ψ i₀ - (1 + 5 * ipr ψ) / 6) ^ 2 < 8 / 1625 := by
  have hdef := (four_term_deficit_of_lt_49_625 ψ hn hbad).2.2.2
  have hm : margVar ψ < 12 / 8125 := by
    linarith only [hdef, axisVar_nonneg ψ, twistVar_nonneg ψ]
  let T : Finset (Fin 6) := (univ : Finset (Fin 6)).erase i₀
  have hTcard : (T.card : ℝ) = 5 := by
    have h5 : T.card = 5 := by simp [T]
    exact_mod_cast h5
  have hsumT : ∑ i ∈ T, (lineMarg ψ i - (1 + 5 * ipr ψ) / 6) =
      -(lineMarg ψ i₀ - (1 + 5 * ipr ψ) / 6) := by
    have h0 : ∑ i : Fin 6, (lineMarg ψ i - (1 + 5 * ipr ψ) / 6) = 0 := by
      rw [sum_sub_distrib, sum_lineMarg ψ hn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [← add_sum_erase _ _ (mem_univ i₀)] at h0; linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := fun i => lineMarg ψ i - (1 + 5 * ipr ψ) / 6)
  rw [hTcard, hsumT] at hcs
  have htot : (lineMarg ψ i₀ - (1 + 5 * ipr ψ) / 6) ^ 2 +
      ∑ i ∈ T, (lineMarg ψ i - (1 + 5 * ipr ψ) / 6) ^ 2 = 4 * margVar ψ := by
    unfold margVar
    rw [← add_sum_erase _ _ (mem_univ i₀)]; ring
  nlinarith only [hcs, htot, hm]

/-- Simultaneous `30`-bipartition spherical concentration bound whenever `purity ψ < 49 / 625`. -/
theorem thirty_bipart_sphere_of_lt_49_625 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hbad : purity ψ < 49 / 625) :
    (∑ i : Fin 6, ∑ s : ZMod 5,
      (bipartPurity ψ i s - (lineMarg ψ i + axisMarg ψ i - ipr ψ)) ^ 2) < 48 / 1625 := by
  have hdef := (four_term_deficit_of_lt_49_625 ψ hn hbad).2.2.2
  have ht : twistVar ψ < 12 / 8125 := by
    linarith only [hdef, axisVar_nonneg ψ, margVar_nonneg ψ]
  unfold twistVar at ht
  linarith

/-! ### 4. Exact sharpness witnesses (`splitAlltop` and `irredCubic`) -/

private lemma four_term_tight_of_flat_49_625 {ψ : F2 → ℂ} (hn : IsNormalized ψ)
    (hflat : ∀ x : F2, ‖ψ x‖ ^ 2 = 1 / 25) (hpur : purity ψ = 49 / 625) :
    ipr ψ = 1 / 25 ∧ axisVar ψ = 0 ∧ margVar ψ = 0 ∧ twistVar ψ = 0 := by
  have hip : ipr ψ = 1 / 25 := by
    unfold ipr
    have hpt (x : F2) : ‖ψ x‖ ^ 4 = 1 / 625 := by
      have h := hflat x
      have : ‖ψ x‖ ^ 4 = (‖ψ x‖ ^ 2) ^ 2 := by ring
      rw [this, h]; norm_num
    have hcard25 : ((univ : Finset F2).card : ℝ) = 25 := by
      have h25 : (univ : Finset F2).card = 25 := by decide
      exact_mod_cast h25
    simp_rw [hpt, sum_const, nsmul_eq_mul, hcard25]
    norm_num
  have hmain := purity_ge_four_term_pythagorean ψ hn
  rw [hip, hpur] at hmain
  have hax := axisVar_nonneg ψ
  have hmg := margVar_nonneg ψ
  have htw := twistVar_nonneg ψ
  exact ⟨hip, by linarith, by linarith, by linarith⟩

/-- Exact sharpness witness 1: `splitAlltop` attains `49/625` with all three variances `= 0`. -/
theorem four_term_tight_splitAlltop :
    ipr splitAlltop = 1 / 25 ∧ axisVar splitAlltop = 0 ∧
      margVar splitAlltop = 0 ∧ twistVar splitAlltop = 0 := by
  refine four_term_tight_of_flat_49_625 splitAlltop_not_cliffordEquiv_irredCubic.1 (fun x => ?_) purity_splitAlltop
  dsimp only [splitAlltop, cubicState]
  rw [norm_div, norm_chi_tb, Complex.norm_ofNat]; norm_num

/-- Exact sharpness witness 2: `irredCubic` attains `49/625` with all three variances `= 0`. -/
theorem four_term_tight_irredCubic :
    ipr irredCubic = 1 / 25 ∧ axisVar irredCubic = 0 ∧
      margVar irredCubic = 0 ∧ twistVar irredCubic = 0 := by
  refine four_term_tight_of_flat_49_625 splitAlltop_not_cliffordEquiv_irredCubic.2.1 (fun x => ?_) purity_irredCubic
  dsimp only [irredCubic, cubicState]
  rw [norm_div, norm_chi_tb, Complex.norm_ofNat]; norm_num

end
end QuquintThirtyBipartitions
