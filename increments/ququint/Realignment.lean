import Bipartite

/-!
# Hermitian realignment matrix, quartic spectral bound, and antiunitary reflection energy
Liuning Peng (@Magicalliuning), with Antigravity.

For any normalized state `ψ : (ℤ/5ℤ)² → ℂ`, let `C` be the Hermitian realignment matrix
`C s t = ψ (2 • s + t) * star (ψ (s + 2 • t))` and `Q ψ = (1/25) ∑ a, w a * w (2 • a)`.
This file proves:
1. `C.IsHermitian`, `Tr(C) = 1`, `Tr(C²) = 1`, exact Weyl traces of `C` and `C²`,
   `Q ψ = purity ψ - (1/50) ∑ a, (w a - w (2 • a))² ≤ purity ψ`, and `Re Tr(C⁴) = Q ψ`.
2. With `Qstar = (1247 - 72 * √30) / 10985 ∈ (97/1250, 49/625)`:
   - `C.rank ≤ 13 → Qstar ≤ Q ψ` (so `purity ψ < Qstar → 14 ≤ C.rank`).
   - `purity ψ ≤ 1/13 + 1/60000` implies `‖(1 - Π) C‖_F² > 1/2500` for every Hermitian
     idempotent matrix `Π` of rank at most `13`.
3. For the antiunitary reflection overlap vector
   `qAnti ψ g = ‖∑ x, star (ψ x) * χ (dot g.2 x) * star (ψ (2 • x + g.1))‖²`,
   the exact symplectic Fourier identity (with the exact rescaling `2 • g.1` arising from
   `2 • x + g.1`), `0 ≤ qAnti ψ g ≤ 1`, `∑ g, qAnti ψ g = 25`, and
   `∑ g, qAnti ψ g ^ 2 = 25 * Q ψ ≤ 25 * purity ψ`.
-/

open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintBipartite Finset
open scoped Matrix ComplexOrder

namespace QuquintRealignment
noncomputable section

/-- Additive character `χ a = ω ^ a.val` on `ℤ/5ℤ`. -/
def χ (a : ZMod 5) : ℂ := ω ^ a.val

/-- Symplectic form `[(u, v), (x, y)] = v · x - u · y` on `(ℤ/5ℤ)⁴`. -/
def symp (a b : F4) : ZMod 5 := dot a.2 b.1 - dot a.1 b.2

/-- The Hermitian realignment matrix `C_{s,t} = ψ_{2s+t} conj(ψ_{s+2t})`. -/
def realign (ψ : F2 → ℂ) : Matrix F2 F2 ℂ :=
  fun s t => ψ (2 • s + t) * star (ψ (s + 2 • t))

/-- Symmetrized Weyl expectation value `H_{u,v} = ∑_x conj(ψ(x+u)) χ(v·(x+3u)) ψ(x)`. -/
def H (ψ : F2 → ℂ) (a : F4) : ℂ :=
  ∑ x : F2, star (ψ (x + a.1)) * χ (dot a.2 (x + 3 • a.1)) * ψ x

/-- Realignment quartic trace `Q ψ = (1/25) ∑_a w_a w_{2a}`. -/
def Q (ψ : F2 → ℂ) : ℝ :=
  (1 / 25 : ℝ) * ∑ a : F4, weylPow ψ a * weylPow ψ (2 • a)

/-- Explicit rank-13 quartic threshold `(1247 - 72 √30) / 10985`. -/
def Qstar : ℝ := (1247 - 72 * Real.sqrt 30) / 10985

/-- Antiunitary reflection overlap vector `q_g = |∑_x conj(ψ(x)) χ(g₂·x) conj(ψ(2x+g₁))|²`. -/
def qAnti (ψ : F2 → ℂ) (g : F4) : ℝ :=
  ‖∑ x : F2, star (ψ x) * χ (dot g.2 x) * star (ψ (2 • x + g.1))‖ ^ 2

/-! ### Basic character and `F2` / `F4` arithmetic helpers -/

private lemma nsmul_f2 (n : ℕ) (x : F2) : n • x = (n : ZMod 5) • x := by
  ext i; simp [nsmul_eq_mul, smul_eq_mul]

private lemma nsmul_f4 (n : ℕ) (a : F4) : n • a = (n : ZMod 5) • a := by
  ext i <;> simp [nsmul_eq_mul, smul_eq_mul]

private lemma dot_add_right (v x y : F2) : dot v (x + y) = dot v x + dot v y := by
  simp [dot, Fin.sum_univ_two]; ring

private lemma dot_add_left (u v x : F2) : dot (u + v) x = dot u x + dot v x := by
  simp [dot, Fin.sum_univ_two]; ring

private lemma dot_sub_right (v x y : F2) : dot v (x - y) = dot v x - dot v y := by
  simp [dot, Fin.sum_univ_two]; ring

private lemma dot_neg_left (v x : F2) : dot (-v) x = -dot v x := by
  simp [dot, Fin.sum_univ_two]

private lemma dot_neg_right (v x : F2) : dot v (-x) = -dot v x := by
  simp [dot, Fin.sum_univ_two]

private lemma dot_smul_left (k : ZMod 5) (v x : F2) : dot (k • v) x = k * dot v x := by
  simp [dot, Fin.sum_univ_two]; ring

private lemma dot_smul_right (k : ZMod 5) (v x : F2) : dot v (k • x) = k * dot v x := by
  simp [dot, Fin.sum_univ_two]; ring

private lemma dot_comm (x y : F2) : dot x y = dot y x := by
  simp [dot, Fin.sum_univ_two]; ring

private lemma dot_zero_left (x : F2) : dot 0 x = 0 := by simp [dot]

private lemma dot_zero_right (v : F2) : dot v 0 = 0 := by simp [dot]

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

private lemma chi_zero : χ 0 = 1 := by simp [χ]

private lemma chi_add (a b : ZMod 5) : χ (a + b) = χ a * χ b := by
  unfold χ
  rw [ZMod.val_add, ← pow_add]
  have hdiv : a.val + b.val = 5 * ((a.val + b.val) / 5) + (a.val + b.val) % 5 :=
    (Nat.div_add_mod (a.val + b.val) 5).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, omega_pow_five, one_pow, one_mul]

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

private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 :=
  { toFun := fun x => (x 0, x 1)
    invFun := fun p => ![p.1, p.2]
    left_inv := fun x => by funext i; fin_cases i <;> rfl
    right_inv := fun _ => rfl }

private lemma f2_eta (x : F2) : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl

private lemma sum_chi_f2 (a : F2) :
    (∑ t : F2, χ (dot a t)) = if a = 0 then 25 else 0 := by
  rw [Fintype.sum_equiv f2Equiv (fun t => χ (dot a t))
    (fun p => χ (a 0 * p.1) * χ (a 1 * p.2))
    fun t => by
      change χ (dot a t) = χ (a 0 * t 0) * χ (a 1 * t 1)
      simp [dot, Fin.sum_univ_two, chi_add]]
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum, sum_chi_zmod]
  by_cases ha : a = 0
  · subst ha; simp [chi_zero]; norm_num
  · rw [if_neg ha]
    have h01 : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (by funext i; fin_cases i <;> [exact h.1; exact h.2])
    rcases h01 with h0 | h1
    · rw [← sum_mul, sum_chi_zmod, if_neg h0, zero_mul]
    · simp [h1]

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

private lemma smul_f2_bij {k : ZMod 5} (hk : k ≠ 0) :
    Function.Bijective (fun x : F2 => k • x) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine Finite.injective_iff_bijective.mp fun x y h => ?_
  funext i
  have hi := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  exact mul_left_cancel₀ hk hi

private lemma smul_f4_bij {k : ZMod 5} (hk : k ≠ 0) :
    Function.Bijective (fun a : F4 => k • a) := by
  refine Finite.injective_iff_bijective.mp fun a b h => ?_
  have h1 : k • a.1 = k • b.1 := congrArg Prod.fst h
  have h2 : k • a.2 = k • b.2 := congrArg Prod.snd h
  exact Prod.ext ((smul_f2_bij hk).1 h1) ((smul_f2_bij hk).1 h2)

private lemma z5_mul2_3 (a : ZMod 5) : (2 : ZMod 5) * ((3 : ZMod 5) * a) = a := by revert a; decide
private lemma z5_mul3_2 (a : ZMod 5) : (3 : ZMod 5) * ((2 : ZMod 5) * a) = a := by revert a; decide
private lemma z5_neg2_neg3 (a : ZMod 5) : -(2 : ZMod 5) * (-(3 : ZMod 5) * a) = a := by revert a; decide
private lemma z5_neg3_neg2 (a : ZMod 5) : -(3 : ZMod 5) * (-(2 : ZMod 5) * a) = a := by revert a; decide
private lemma z5_mul2_2 (a : ZMod 5) : (2 : ZMod 5) * ((2 : ZMod 5) * a) = -a := by revert a; decide
private lemma z5_mul4 (a : ZMod 5) : (4 : ZMod 5) * a = -a := by revert a; decide
private lemma z5_mul3 (a : ZMod 5) : (3 : ZMod 5) * a = -(2 : ZMod 5) * a := by revert a; decide
private lemma z5_three_neg (a : ZMod 5) : (3 : ZMod 5) * (-a) = -a + (3 : ZMod 5) * a := by revert a; decide
private lemma z5_add_three_neg (a : ZMod 5) : a + (3 : ZMod 5) * (-a) = (3 : ZMod 5) * a := by revert a; decide
private lemma z5_two_add_three_neg (a : ZMod 5) : (2 : ZMod 5) * a + (3 : ZMod 5) * (-(2 : ZMod 5) * a) = a := by revert a; decide
private lemma z5_weyl_u (a : ZMod 5) : (2 : ZMod 5) * (a + (3 : ZMod 5) * a) = (3 : ZMod 5) * a := by revert a; decide
private lemma z5_sq_weyl_u (a : ZMod 5) : (3 : ZMod 5) * a = -(3 : ZMod 5) * ((2 : ZMod 5) * a) - (2 : ZMod 5) * ((3 : ZMod 5) * a) := by revert a; decide
private lemma z5_neg_plus_6 (a : ZMod 5) : -a + (2 : ZMod 5) * ((3 : ZMod 5) * a) = 0 := by revert a; decide
private lemma z5_inv1 (a b : ZMod 5) : (4 : ZMod 5) * ((2 : ZMod 5) * a + b) + (3 : ZMod 5) * (a + (2 : ZMod 5) * b) = a := by revert a b; decide
private lemma z5_inv2 (a b : ZMod 5) : (3 : ZMod 5) * ((2 : ZMod 5) * a + b) + (4 : ZMod 5) * (a + (2 : ZMod 5) * b) = b := by revert a b; decide
private lemma z5_inv3 (a b : ZMod 5) : (2 : ZMod 5) * ((4 : ZMod 5) * a + (3 : ZMod 5) * b) + ((3 : ZMod 5) * a + (4 : ZMod 5) * b) = a := by revert a b; decide
private lemma z5_inv4 (a b : ZMod 5) : ((4 : ZMod 5) * a + (3 : ZMod 5) * b) + (2 : ZMod 5) * ((3 : ZMod 5) * a + (4 : ZMod 5) * b) = b := by revert a b; decide

private lemma nsmul_f2_apply (n : ℕ) (x : F2) (i : Fin 2) : (n • x) i = (n : ZMod 5) * x i := by
  change n • x i = (n : ZMod 5) * x i; simp [nsmul_eq_mul]

private lemma zsmul_neg2_f2_apply (x : F2) (i : Fin 2) : ((-2 : ℤ) • x) i = -(2 : ZMod 5) * x i := by
  change (-2 : ℤ) • x i = -(2 : ZMod 5) * x i; simp [zsmul_eq_mul]

private def realignEquiv : F2 × F2 ≃ F2 × F2 where
  toFun p := (2 • p.1 + p.2, p.1 + 2 • p.2)
  invFun q := (4 • q.1 + 3 • q.2, 3 • q.1 + 4 • q.2)
  left_inv p := by
    apply Prod.ext <;> funext i <;>
    · simp only [Pi.add_apply, nsmul_f2_apply, Nat.cast_ofNat]
      first | exact z5_inv1 (p.1 i) (p.2 i) | exact z5_inv2 (p.1 i) (p.2 i)
  right_inv q := by
    apply Prod.ext <;> funext i <;>
    · simp only [Pi.add_apply, nsmul_f2_apply, Nat.cast_ofNat]
      first | exact z5_inv3 (q.1 i) (q.2 i) | exact z5_inv4 (q.1 i) (q.2 i)

/-! ### Part 1: Hermitian realignment matrix and exact trace identities -/

lemma realign_isHermitian (ψ : F2 → ℂ) : (realign ψ).IsHermitian := by
  ext s t
  change star (ψ (2 • t + s) * star (ψ (t + 2 • s))) = ψ (2 • s + t) * star (ψ (s + 2 • t))
  rw [star_mul, star_star, add_comm t (2 • s), add_comm (2 • t) s, mul_comm]

lemma realign_trace (ψ : F2 → ℂ) (hn : IsNormalized ψ) : (realign ψ).trace = 1 := by
  have hdiag (s : F2) : realign ψ s s = ((‖ψ ((3 : ZMod 5) • s)‖ ^ 2 : ℝ) : ℂ) := by
    unfold realign
    have h3 : (2 : ℕ) • s + s = (3 : ZMod 5) • s := by
      ext i; simp; ring
    have h3' : s + (2 : ℕ) • s = (3 : ZMod 5) • s := by
      rw [add_comm, h3]
    rw [h3, h3', Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  change (∑ s : F2, realign ψ s s) = 1
  simp_rw [hdiag, ← Complex.ofReal_sum]
  rw [Fintype.sum_bijective (fun s : F2 => (3 : ZMod 5) • s) (smul_f2_bij (by decide))
    (fun s => ‖ψ ((3 : ZMod 5) • s)‖ ^ 2) (fun x => ‖ψ x‖ ^ 2) fun _ => rfl, hn]
  simp

lemma realign_trace_sq (ψ : F2 → ℂ) (hn : IsNormalized ψ) : ((realign ψ) ^ 2).trace = 1 := by
  have hmul : (realign ψ) ^ 2 = realign ψ * realign ψ := sq (realign ψ)
  rw [hmul]
  change (∑ s : F2, ∑ t : F2, realign ψ s t * realign ψ t s) = 1
  rw [← Fintype.sum_prod_type (f := fun p : F2 × F2 => realign ψ p.1 p.2 * realign ψ p.2 p.1)]
  have hterm (p : F2 × F2) :
      realign ψ p.1 p.2 * realign ψ p.2 p.1 =
        ((‖ψ (realignEquiv p).1‖ ^ 2 * ‖ψ (realignEquiv p).2‖ ^ 2 : ℝ) : ℂ) := by
    simp only [realign, realignEquiv, Equiv.coe_fn_mk, add_comm p.2 (2 • p.1),
      add_comm (2 • p.2) p.1]
    rw [show ψ (2 • p.1 + p.2) * star (ψ (p.1 + 2 • p.2)) *
        (ψ (p.1 + 2 • p.2) * star (ψ (2 • p.1 + p.2))) =
        (ψ (2 • p.1 + p.2) * star (ψ (2 • p.1 + p.2))) *
        (ψ (p.1 + 2 • p.2) * star (ψ (p.1 + 2 • p.2))) by ring]
    rw [Complex.star_def, Complex.mul_conj', Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  simp_rw [hterm]
  rw [Fintype.sum_equiv realignEquiv _
    (fun q : F2 × F2 => ((‖ψ q.1‖ ^ 2 * ‖ψ q.2‖ ^ 2 : ℝ) : ℂ)) fun _ => rfl]
  rw [← Complex.ofReal_sum, Fintype.sum_prod_type]
  have hnorm_prod : (∑ x : F2, ∑ y : F2, ‖ψ x‖ ^ 2 * ‖ψ y‖ ^ 2) = 1 := by
    have hsum1 : (∑ y : F2, ‖ψ y‖ ^ 2) = 1 := hn
    simp_rw [← mul_sum, hsum1, mul_one]
    exact hsum1
  rw [hnorm_prod, Complex.ofReal_one]

lemma H_neg (ψ : F2 → ℂ) (a : F4) : H ψ (-a) = star (H ψ a) := by
  unfold H
  rw [star_sum]
  refine Fintype.sum_equiv (Equiv.addRight (-a.1)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight, Prod.fst_neg, Prod.snd_neg, neg_add_cancel_right,
    star_mul, star_star, star_chi]
  have hph : dot (-a.2) (x + 3 • (-a.1)) = -dot a.2 (x + (-a.1) + 3 • a.1) := by
    simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply, nsmul_f2_apply, Nat.cast_ofNat]
    rw [z5_three_neg (a.1 0), z5_three_neg (a.1 1)]
    ring
  rw [hph]
  ring

lemma norm_sq_H (ψ : F2 → ℂ) (a : F4) : ‖H ψ a‖ ^ 2 = weylPow ψ a := by
  unfold H weylPow
  have hfac : (∑ x : F2, star (ψ (x + a.1)) * χ (dot a.2 (x + 3 • a.1)) * ψ x) =
      χ (dot a.2 (3 • a.1)) * ∑ x : F2, star (ψ (x + a.1)) * ω ^ (dot a.2 x).val * ψ x := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [dot_add_right, chi_add]
    unfold χ
    ring
  rw [hfac, norm_mul, norm_chi, one_mul]

lemma H_zero (ψ : F2 → ℂ) (hn : IsNormalized ψ) : H ψ 0 = 1 := by
  unfold H
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero, smul_zero, dot_zero_left, chi_zero, mul_one]
  have hterm (x : F2) : star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, hn]; simp

lemma realign_weyl (ψ : F2 → ℂ) (u v : F2) :
    ∑ s : F2, realign ψ s (s + u) * χ (dot v (s + 3 • u)) = H ψ (u, 2 • v) := by
  unfold realign H
  let e : F2 ≃ F2 :=
    { toFun := fun s => (3 : ZMod 5) • s + u
      invFun := fun x => (2 : ZMod 5) • (x - u)
      left_inv := fun s => by
        funext i; simp only [add_sub_cancel_right, Pi.smul_apply, smul_eq_mul]
        exact z5_mul2_3 (s i)
      right_inv := fun x => by
        funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [z5_mul3_2 (x i - u i), sub_add_cancel] }
  refine Fintype.sum_equiv e _ _ fun s => ?_
  have h1 : 2 • s + (s + u) = e s := by
    ext i; simp [e]; ring
  have h2 : s + 2 • (s + u) = e s + u := by
    ext i; simp [e]; ring
  have h3 : dot v (s + 3 • u) = dot ((2 : ℕ) • v) (e s + 3 • u) := by
    simp only [e, dot, Fin.sum_univ_two, Equiv.coe_fn_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    have hs : ∀ a b c : ZMod 5, a * (b + 3 * c) = 2 * a * (3 * b + c + 3 * c) := by decide
    rw [hs (v 0) (s 0) (u 0), hs (v 1) (s 1) (u 1)]
  rw [h1, h2, h3]
  ring

lemma realign_sq_weyl (ψ : F2 → ℂ) (u v : F2) :
    ∑ s : F2, ((realign ψ) ^ 2) s (s + u) * χ (dot v (s + 3 • u)) =
      H ψ (2 • u, -v) * H ψ (-u, -2 • v) := by
  have hsq : ((realign ψ) ^ 2) = realign ψ * realign ψ := sq (realign ψ)
  rw [hsq]
  have hsum : (∑ s : F2, (realign ψ * realign ψ) s (s + u) * χ (dot v (s + 3 • u))) =
      ∑ p : F2 × F2, realign ψ p.1 p.2 * realign ψ p.2 (p.1 + u) * χ (dot v (p.1 + 3 • u)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    change (∑ t : F2, realign ψ s t * realign ψ t (s + u)) * χ (dot v (s + 3 • u)) = _
    rw [sum_mul]
  rw [hsum]
  have hreidx :
      (∑ p : F2 × F2, realign ψ p.1 p.2 * realign ψ p.2 (p.1 + u) * χ (dot v (p.1 + 3 • u))) =
      ∑ q : F2 × F2,
        ψ q.1 * star (ψ q.2) * ψ (q.2 + u) * star (ψ (q.1 + 2 • u)) *
          χ (dot v ((4 : ZMod 5) • q.1 + (3 : ZMod 5) • q.2 + 3 • u)) := by
    refine Fintype.sum_equiv realignEquiv _ _ fun p => ?_
    simp only [realign, realignEquiv, Equiv.coe_fn_mk]
    have h1 : 2 • p.2 + (p.1 + u) = p.1 + 2 • p.2 + u := by ext i; simp; ring
    have h2 : p.2 + 2 • (p.1 + u) = 2 • p.1 + p.2 + 2 • u := by ext i; simp; ring
    have h3 : (4 : ZMod 5) • (2 • p.1 + p.2) + (3 : ZMod 5) • (p.1 + 2 • p.2) = p.1 := by
      funext i; simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
      exact (by decide : ∀ a b : ZMod 5, 4 * (2 * a + b) + 3 * (a + 2 * b) = a) (p.1 i) (p.2 i)
    rw [h1, h2, h3]
    ring
  rw [hreidx, Fintype.sum_prod_type]
  have hfac :
      (∑ x : F2, ∑ y : F2,
        ψ x * star (ψ y) * ψ (y + u) * star (ψ (x + 2 • u)) *
          χ (dot v ((4 : ZMod 5) • x + (3 : ZMod 5) • y + 3 • u))) =
      (∑ x : F2, star (ψ (x + 2 • u)) * χ (dot (-v) (x + 3 • (2 • u))) * ψ x) *
      (∑ y : F2, star (ψ y) * χ (dot (-((2 : ℕ) • v)) (y + 3 • u)) * ψ (y + u)) := by
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have hph : dot v ((4 : ZMod 5) • x + (3 : ZMod 5) • y + 3 • u) =
        dot (-v) (x + 3 • (2 • u)) + dot (-((2 : ℕ) • v)) (y + 3 • u) := by
      simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      have hterm : ∀ a b c d : ZMod 5,
          a * (4 * b + 3 * c + 3 * d) = -a * (b + 3 * (2 * d)) + -(2 * a) * (c + 3 * d) := by
        decide
      rw [hterm (v 0) (x 0) (y 0) (u 0), hterm (v 1) (x 1) (y 1) (u 1)]; ring
    rw [hph, chi_add]
    ring
  rw [hfac]
  unfold H
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun y => ?_
  simp only [Equiv.coe_addRight]
  have h1 : y + u + -u = y := add_neg_cancel_right y u
  have h2 : y + u + 3 • (-u) = y + 3 • u := by
    funext i; simp only [Pi.add_apply, Pi.neg_apply, nsmul_f2_apply, Nat.cast_ofNat]
    rw [add_assoc, z5_add_three_neg (u i)]
  rw [h1, h2]
  have h3 : (-2 : ℤ) • v = -((2 : ℕ) • v) := by
    funext i; rw [zsmul_neg2_f2_apply, Pi.neg_apply, nsmul_f2_apply, Nat.cast_ofNat]; ring
  rw [h3]

theorem Q_eq_purity_sub (ψ : F2 → ℂ) :
    Q ψ = purity ψ - (1 / 50 : ℝ) * ∑ a : F4, (weylPow ψ a - weylPow ψ (2 • a)) ^ 2 := by
  have hbij : (∑ a : F4, weylPow ψ (2 • a) ^ 2) = ∑ a : F4, weylPow ψ a ^ 2 := by
    have hc : (∑ a : F4, weylPow ψ (2 • a) ^ 2) = ∑ a : F4, weylPow ψ ((2 : ZMod 5) • a) ^ 2 :=
      sum_congr rfl fun a _ => by rw [nsmul_f4]; rfl
    rw [hc]
    exact Fintype.sum_bijective (fun a : F4 => (2 : ZMod 5) • a) (smul_f4_bij (by decide))
      (fun a => weylPow ψ ((2 : ZMod 5) • a) ^ 2) (fun a => weylPow ψ a ^ 2) fun _ => rfl
  have hexp : ∑ a : F4, (weylPow ψ a - weylPow ψ (2 • a)) ^ 2 =
      2 * ∑ a : F4, weylPow ψ a ^ 2 - 2 * ∑ a : F4, weylPow ψ a * weylPow ψ (2 • a) := by
    have hpt (a : F4) : (weylPow ψ a - weylPow ψ (2 • a)) ^ 2 =
        weylPow ψ a ^ 2 + weylPow ψ (2 • a) ^ 2 - 2 * (weylPow ψ a * weylPow ψ (2 • a)) := by ring
    simp_rw [hpt]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hbij]
    ring
  unfold Q
  rw [hexp, ← purity_eq_weylPow ψ]
  ring

theorem Q_le_purity (ψ : F2 → ℂ) : Q ψ ≤ purity ψ := by
  rw [Q_eq_purity_sub]
  have hnn : 0 ≤ ∑ a : F4, (weylPow ψ a - weylPow ψ (2 • a)) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem realign_trace_pow4 (ψ : F2 → ℂ) : (((realign ψ) ^ 4).trace).re = Q ψ := by
  have hpow4 : (realign ψ) ^ 4 = (realign ψ) ^ 2 * ((realign ψ) ^ 2)ᴴ := by
    have hh : ((realign ψ) ^ 2)ᴴ = (realign ψ) ^ 2 := by
      rw [sq, Matrix.conjTranspose_mul, (realign_isHermitian ψ).eq]
    rw [hh, ← pow_add]
  have horth (A : Matrix F2 F2 ℂ) :
      (∑ u : F2, ∑ v : F2, ‖∑ s : F2, A s (s + u) * χ (dot v (s + 3 • u))‖ ^ 2) =
        25 * ((A * Aᴴ).trace).re := by
    have hrow (u : F2) :
        (∑ v : F2, ‖∑ s : F2, A s (s + u) * χ (dot v (s + 3 • u))‖ ^ 2) =
          25 * ∑ s : F2, ‖A s (s + u)‖ ^ 2 := by
      have hfac (v : F2) :
          ‖∑ s : F2, A s (s + u) * χ (dot v (s + 3 • u))‖ ^ 2 =
            ‖∑ s : F2, A s (s + u) * χ (dot v s)‖ ^ 2 := by
        have heq : (∑ s : F2, A s (s + u) * χ (dot v (s + 3 • u))) =
            χ (dot v (3 • u)) * ∑ s : F2, A s (s + u) * χ (dot v s) := by
          rw [mul_sum]
          exact sum_congr rfl fun s _ => by rw [dot_add_right, chi_add]; ring
        rw [heq, norm_mul, norm_chi, one_mul]
      simp_rw [hfac]
      exact parseval2D (fun s => A s (s + u))
    simp_rw [hrow, ← mul_sum]
    congr 1
    rw [sum_comm]
    have htr : ((A * Aᴴ).trace).re = ∑ s : F2, ∑ t : F2, ‖A s t‖ ^ 2 := by
      change (∑ s : F2, ∑ t : F2, A s t * star (A s t)).re = _
      simp_rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
        Complex.ofReal_re]
    rw [htr]
    exact sum_congr rfl fun s _ =>
      Fintype.sum_equiv (Equiv.addLeft s) _ _ fun _ => rfl
  have h1 := horth ((realign ψ) ^ 2)
  rw [← hpow4] at h1
  simp_rw [realign_sq_weyl, norm_mul, mul_pow, norm_sq_H] at h1
  have hpair (u v : F2) :
      weylPow ψ (2 • u, -v) * weylPow ψ (-u, -2 • v) =
        weylPow ψ (u, 2 • v) * weylPow ψ (2 • (u, 2 • v)) := by
    have hneg : (-u, -2 • v) = -((u, 2 • v) : F4) := rfl
    have h2 : (2 • u, -v) = (2 : ℕ) • ((u, 2 • v) : F4) := by
      apply Prod.ext
      · rfl
      · funext i
        simp only [Pi.neg_apply, Prod.smul_snd, nsmul_f2_apply, Nat.cast_ofNat]
        exact (by decide : ∀ x : ZMod 5, -x = 2 * (2 * x)) (v i)
    rw [hneg, weylPow_neg, h2, mul_comm]
  have hsum_eq : (∑ u : F2, ∑ v : F2, weylPow ψ (2 • u, -v) * weylPow ψ (-u, -2 • v)) =
      ∑ a : F4, weylPow ψ a * weylPow ψ (2 • a) := by
    simp_rw [hpair]
    rw [← Fintype.sum_prod_type (f := fun p : F4 => weylPow ψ (p.1, 2 • p.2) * weylPow ψ (2 • (p.1, 2 • p.2)))]
    let e : F4 ≃ F4 :=
      { toFun := fun p => (p.1, (2 : ZMod 5) • p.2)
        invFun := fun q => (q.1, (3 : ZMod 5) • q.2)
        left_inv := fun p => by
          apply Prod.ext
          · rfl
          · funext i; simp only [Pi.smul_apply, smul_eq_mul]; exact z5_mul3_2 (p.2 i)
        right_inv := fun q => by
          apply Prod.ext
          · rfl
          · funext i; simp only [Pi.smul_apply, smul_eq_mul]; exact z5_mul2_3 (q.2 i) }
    exact Fintype.sum_equiv e
      (fun p => weylPow ψ (p.1, 2 • p.2) * weylPow ψ (2 • (p.1, 2 • p.2)))
      (fun a => weylPow ψ a * weylPow ψ (2 • a))
      fun p => by
        have : (p.1, (2 : ℕ) • p.2) = e p := by
          apply Prod.ext
          · rfl
          · funext i; simp only [e, Equiv.coe_fn_mk, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
        rw [this]
  rw [hsum_eq] at h1
  unfold Q
  linarith

/-! ### Part 2: Quartic lower support theorem and rank/tail bounds -/

private lemma sqrt30_bounds : (5477 / 1000 : ℝ) < Real.sqrt 30 ∧ Real.sqrt 30 < 5478 / 1000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sqrt13_bounds : (36 / 10 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < 361 / 100 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma Qstar_bounds : 97 / 1250 < Qstar ∧ Qstar < 49 / 625 := by
  obtain ⟨hlo, hhi⟩ := sqrt30_bounds
  unfold Qstar
  constructor <;> linarith

/-- Pure real-variable quartic lower support lemma (Sections 3–4 of `REALIGNMENT_RANK.md`). -/
private lemma quartic_support (lam : F2 → ℝ) (S : Finset F2)
    (h1 : ∑ i : F2, lam i = 1)
    (h2 : ∑ i : F2, lam i ^ 2 = 1)
    (hS : S.card = 13)
    (hQ : ∑ i : F2, lam i ^ 4 ≤ 49 / 625)
    (ht : ∑ j ∈ Sᶜ, lam j ^ 2 ≤ 1 / 2500) :
    let t := ∑ j ∈ Sᶜ, lam j ^ 2
    Qstar - (4 / 25 : ℝ) * t - (17 / 2000 : ℝ) * Real.sqrt (12 * t) ≤ ∑ i : F2, lam i ^ 4 := by
  intro t
  have hcardF2 : Fintype.card F2 = 25 := by simp [F2, ZMod.card]
  have hSc : Sᶜ.card = 12 := by rw [card_compl, hcardF2, hS]
  have ht_nn : 0 ≤ t := sum_nonneg fun _ _ => sq_nonneg _
  have hS_sq : ∑ j ∈ S, lam j ^ 2 = 1 - t := by
    have := sum_add_sum_compl S (fun i => lam i ^ 2)
    linarith
  have hS_sum : ∑ j ∈ S, lam j = 1 - ∑ j ∈ Sᶜ, lam j := by
    have := sum_add_sum_compl S lam
    linarith
  have hS_pow4 : ∑ j ∈ S, lam j ^ 4 ≤ ∑ i : F2, lam i ^ 4 := by
    have := sum_add_sum_compl S (fun i => lam i ^ 4)
    have hnn : 0 ≤ ∑ j ∈ Sᶜ, lam j ^ 4 := sum_nonneg fun _ _ => by positivity
    linarith
  -- Step 1: control squared distance to 1/13 on S
  have hdev : ∑ j ∈ S, (lam j ^ 2 - 1 / 13) ^ 2 ≤ 1 / 650 := by
    have hexp (j : F2) : (lam j ^ 2 - 1 / 13) ^ 2 = lam j ^ 4 - (2 / 13) * lam j ^ 2 + 1 / 169 := by
      ring
    simp_rw [hexp]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, hS, nsmul_eq_mul, hS_sq]
    push_cast
    linarith
  -- Step 2: every eigenvalue on S has |lam j| > 19/100
  have hbig (j : F2) (hj : j ∈ S) : (19 / 100 : ℝ) < |lam j| := by
    have hsingle : (lam j ^ 2 - 1 / 13) ^ 2 ≤ 1 / 650 :=
      (single_le_sum (fun x _ => sq_nonneg (lam x ^ 2 - 1 / 13)) hj).trans hdev
    have hsq_lb : (19 / 100 : ℝ) ^ 2 < lam j ^ 2 := by
      by_contra h
      push Not at h
      have h1 : (1 / 13 - (19 / 100 : ℝ) ^ 2) ≤ 1 / 13 - lam j ^ 2 := by linarith
      have h2 : (1 / 13 - (19 / 100 : ℝ) ^ 2) ^ 2 ≤ (1 / 13 - lam j ^ 2) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ 1 / 13 - (19 / 100 : ℝ) ^ 2 by norm_num]
      linarith
    have habs_sq : |lam j| ^ 2 = lam j ^ 2 := sq_abs _
    nlinarith [abs_nonneg (lam j)]
  -- Step 3: determine sign counts |P| = 8, |N| = 5
  let P : Finset F2 := S.filter fun j => 0 < lam j
  let N : Finset F2 := S.filter fun j => lam j < 0
  have hdisj : Disjoint P N := by
    rw [disjoint_left]
    intro j hj1 hj2
    have h1' := (mem_filter.mp hj1).2
    have h2' := (mem_filter.mp hj2).2
    linarith
  have hunion : P ∪ N = S := by
    ext j
    simp only [P, N, mem_union, mem_filter]
    constructor
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    · intro hj
      have hne : lam j ≠ 0 := by
        intro h0
        have := hbig j hj
        simp [h0] at this
        linarith
      rcases lt_or_gt_of_ne hne with hn | hp
      · exact Or.inr ⟨hj, hn⟩
      · exact Or.inl ⟨hj, hp⟩
  have hPN_card : P.card + N.card = 13 := by
    rw [← card_union_of_disjoint hdisj, hunion, hS]
  have htail_abs : |∑ j ∈ Sᶜ, lam j| ≤ Real.sqrt (12 * t) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Sᶜ) (f := lam)
    rw [hSc] at hcs
    push_cast at hcs
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  have htail_lt : Real.sqrt (12 * t) < 7 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  let k : ℝ := 1 / Real.sqrt 13
  have hk_pos : 0 < k := by positivity
  have hk_sq : k ^ 2 = 1 / 13 := by
    dsimp only [k]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hk_gt : (27 / 100 : ℝ) < k := by
    obtain ⟨_, h13hi⟩ := sqrt13_bounds
    dsimp only [k]
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    linarith
  let sgn : F2 → ℝ := fun j => if 0 < lam j then 1 else -1
  have hsgn_sum : ∑ j ∈ S, sgn j = (P.card : ℝ) - (N.card : ℝ) := by
    rw [← hunion, sum_union hdisj]
    have hp : ∑ j ∈ P, sgn j = (P.card : ℝ) := by
      have : ∀ j ∈ P, sgn j = 1 := fun j hj => if_pos (mem_filter.mp hj).2
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]
    have hn : ∑ j ∈ N, sgn j = -(N.card : ℝ) := by
      have : ∀ j ∈ N, sgn j = -1 := fun j hj => if_neg (by linarith [(mem_filter.mp hj).2])
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
    rw [hp, hn]; ring
  have hterm_bd (j : F2) (hj : j ∈ S) :
      |lam j - sgn j * k| ≤ (100 / 46 : ℝ) * |lam j ^ 2 - 1 / 13| := by
    have hbigj := hbig j hj
    have hden_pos : 0 < |lam j| + k := by linarith only [hbigj, hk_gt]
    have hden_ge : (46 / 100 : ℝ) ≤ |lam j| + k := by linarith only [hbigj, hk_gt]
    have hdiff : |lam j - sgn j * k| = |(|lam j|) - k| := by
      by_cases hp : 0 < lam j
      · simp [sgn, hp, abs_of_pos hp]
      · have hn : lam j < 0 := by
          rcases lt_or_eq_of_le (le_of_not_gt hp) with h | h
          · exact h
          · exfalso; simp [h] at hbigj; linarith
        simp only [sgn, if_neg hp, abs_of_neg hn]
        rw [show lam j - -1 * k = -(-lam j - k) by ring, abs_neg]
    rw [hdiff]
    have hfac : |lam j ^ 2 - 1 / 13| = |(|lam j|) - k| * (|lam j| + k) := by
      rw [← abs_of_pos hden_pos, ← abs_mul, ← sq_abs (lam j), ← hk_sq]
      congr 1; ring
    rw [hfac]
    have hmul : |(|lam j|) - k| * (46 / 100 : ℝ) ≤ |(|lam j|) - k| * (|lam j| + k) :=
      mul_le_mul_of_nonneg_left hden_ge (abs_nonneg _)
    linarith only [hmul]
  have hcs_dev : ∑ j ∈ S, |lam j ^ 2 - 1 / 13| ≤ Real.sqrt (1 / 50) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => |lam j ^ 2 - 1 / 13|)
    rw [hS] at hcs
    push_cast at hcs
    simp_rw [sq_abs] at hcs
    have hle : (∑ j ∈ S, |lam j ^ 2 - 1 / 13|) ^ 2 ≤ 1 / 50 := by linarith only [hcs, hdev]
    have hnn : 0 ≤ ∑ j ∈ S, |lam j ^ 2 - 1 / 13| := sum_nonneg fun _ _ => abs_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hle
  have hS_err : |∑ j ∈ S, (lam j - sgn j * k)| < 31 / 100 := by
    calc
      |∑ j ∈ S, (lam j - sgn j * k)|
          ≤ ∑ j ∈ S, |lam j - sgn j * k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ S, (100 / 46 : ℝ) * |lam j ^ 2 - 1 / 13| := sum_le_sum hterm_bd
      _ = (100 / 46 : ℝ) * ∑ j ∈ S, |lam j ^ 2 - 1 / 13| := by rw [← mul_sum]
      _ ≤ (100 / 46 : ℝ) * Real.sqrt (1 / 50) := mul_le_mul_of_nonneg_left hcs_dev (by norm_num)
      _ < 31 / 100 := by
          have hs : Real.sqrt (1 / 50 : ℝ) < (31 / 100) * (46 / 100) := by
            rw [Real.sqrt_lt' (by norm_num)]; norm_num
          linarith only [hs]
  let m : ℝ := (P.card : ℝ) - (N.card : ℝ)
  have hm_bd : |1 - m * k| < 38 / 100 := by
    have heq : 1 - m * k = (∑ j ∈ Sᶜ, lam j) + ∑ j ∈ S, (lam j - sgn j * k) := by
      rw [sum_sub_distrib, ← sum_mul, hsgn_sum, hS_sum]
      change 1 - m * k = (∑ j ∈ Sᶜ, lam j) + ((1 - ∑ j ∈ Sᶜ, lam j) - m * k)
      ring
    rw [heq]
    calc
      |(∑ j ∈ Sᶜ, lam j) + ∑ j ∈ S, (lam j - sgn j * k)|
          ≤ |∑ j ∈ Sᶜ, lam j| + |∑ j ∈ S, (lam j - sgn j * k)| := abs_add_le _ _
      _ < 7 / 100 + 31 / 100 := by linarith only [htail_abs, htail_lt, hS_err]
      _ = 38 / 100 := by norm_num
  have hPcard : P.card = 8 := by
    obtain ⟨h13lo, h13hi⟩ := sqrt13_bounds
    have hmul : (62 / 100 : ℝ) * Real.sqrt 13 < m ∧ m < (138 / 100 : ℝ) * Real.sqrt 13 := by
      have hm1 : 62 / 100 < m * k := by linarith only [(abs_lt.mp hm_bd).2]
      have hm2 : m * k < 138 / 100 := by linarith only [(abs_lt.mp hm_bd).1]
      dsimp only [k] at hm1 hm2
      have hspos : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
      constructor
      · have h := (lt_div_iff₀ hspos).mp (by rwa [mul_one_div] at hm1); linarith only [h]
      · have h := (div_lt_iff₀ hspos).mp (by rwa [mul_one_div] at hm2); linarith only [h]
    have hm_eq : m = (2 * (P.card : ℝ) - 13) := by
      dsimp only [m]
      have hcast : (N.card : ℝ) = 13 - (P.card : ℝ) := by
        have := congrArg (fun n : ℕ => (n : ℝ)) hPN_card
        push_cast at this; linarith only [this]
      linarith only [hcast]
    have hlo : (1 : ℝ) < 2 * (P.card : ℝ) - 13 := by linarith only [hmul.1, h13lo, hm_eq]
    have hhi : 2 * (P.card : ℝ) - 13 < 5 := by linarith only [hmul.2, h13hi, hm_eq]
    have hloN : 7 < P.card := by exact_mod_cast (show (7 : ℝ) < P.card by linarith only [hlo])
    have hhiN : P.card < 9 := by exact_mod_cast (show (P.card : ℝ) < 9 by linarith only [hhi])
    omega
  have hNcard : N.card = 5 := by omega
  -- Step 4: quartic lower support polynomial f(x) = x^4 - a x^2 - b x
  let r : ℝ := (1 + Real.sqrt 30 / 2) / 13
  let s : ℝ := (4 * Real.sqrt 30 / 5 - 1) / 13
  let a : ℝ := 2 * (r ^ 2 - r * s + s ^ 2)
  let b : ℝ := 4 * r * s * (r - s)
  have hrt30_sq : Real.sqrt 30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  have hrt30_cu : Real.sqrt 30 ^ 3 = 30 * Real.sqrt 30 := by
    calc Real.sqrt 30 ^ 3 = Real.sqrt 30 ^ 2 * Real.sqrt 30 := by ring
      _ = 30 * Real.sqrt 30 := by rw [hrt30_sq]
  have hrt30_4 : Real.sqrt 30 ^ 4 = 900 := by
    calc Real.sqrt 30 ^ 4 = (Real.sqrt 30 ^ 2) ^ 2 := by ring
      _ = 900 := by rw [hrt30_sq]; norm_num
  obtain ⟨h30lo, h30hi⟩ := sqrt30_bounds
  have hr_pos : 0 < r := by dsimp only [r]; linarith only [h30lo]
  have hs_pos : 0 < s := by dsimp only [s]; linarith only [h30lo]
  have hlin : 8 * r - 5 * s = 1 := by dsimp only [r, s]; ring
  have hquad : 8 * r ^ 2 + 5 * s ^ 2 = 1 := by
    dsimp only [r, s]; ring_nf; rw [hrt30_sq]; norm_num
  have hquart : 8 * r ^ 4 + 5 * s ^ 4 = Qstar := by
    dsimp only [r, s, Qstar]; ring_nf; rw [hrt30_4, hrt30_cu, hrt30_sq]; ring
  have ha_ub : a < 4 / 25 := by
    have ha_eq : a = (177 - 9 * Real.sqrt 30) / 845 := by
      dsimp only [a, r, s]; ring_nf; rw [hrt30_sq]; ring
    rw [ha_eq]; linarith only [h30lo]
  have hb_pos : 0 < b := by
    have hrs : 0 < r - s := by dsimp only [r, s]; linarith only [h30hi]
    dsimp only [b]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hr_pos) hs_pos) hrs
  have hb_ub : b < 17 / 2000 := by
    have hb_eq : b = (386 - 54 * Real.sqrt 30) / 10985 := by
      dsimp only [b, r, s]; ring_nf; rw [hrt30_cu, hrt30_sq]; ring
    rw [hb_eq]; linarith only [h30lo]
  have hr_coeff : 0 ≤ 3 * r ^ 2 - a := by
    have h_eq : 3 * r ^ 2 - a = (-99 + 48 * Real.sqrt 30) / 1690 := by
      dsimp only [a, r, s]; ring_nf; rw [hrt30_sq]; ring
    rw [h_eq]; linarith only [h30lo]
  have hs_coeff : 0 ≤ 3 * s ^ 2 - a := by
    have h_eq : 3 * s ^ 2 - a = (126 - 15 * Real.sqrt 30) / 845 := by
      dsimp only [a, r, s]; ring_nf; rw [hrt30_sq]; ring
    rw [h_eq]; linarith only [h30hi]
  let f : ℝ → ℝ := fun x => x ^ 4 - a * x ^ 2 - b * x
  have hf_pos (x : ℝ) (hx : 0 ≤ x) : f r ≤ f x := by
    have hfac : f x - f r = (x - r) ^ 2 * (x ^ 2 + 2 * r * x + (3 * r ^ 2 - a)) := by
      dsimp only [f, a, b]; ring
    have h2 : 0 ≤ x ^ 2 + 2 * r * x + (3 * r ^ 2 - a) := by positivity
    linarith only [hfac, mul_nonneg (sq_nonneg (x - r)) h2]
  have hf_neg (x : ℝ) (hx : x ≤ 0) : f (-s) ≤ f x := by
    have hfac : f x - f (-s) = (x + s) ^ 2 * (x ^ 2 - 2 * s * x + (3 * s ^ 2 - a)) := by
      dsimp only [f, a, b]; ring
    have hmx : 0 ≤ -2 * s * x := mul_nonneg_of_nonpos_of_nonpos (by linarith only [hs_pos]) hx
    have h2 : 0 ≤ x ^ 2 - 2 * s * x + (3 * s ^ 2 - a) := by linarith only [sq_nonneg x, hmx, hs_coeff]
    linarith only [hfac, mul_nonneg (sq_nonneg (x + s)) h2]
  have hsum_f : 8 * f r + 5 * f (-s) ≤ ∑ j ∈ S, f (lam j) := by
    rw [← hunion, sum_union hdisj]
    have hp : 8 * f r ≤ ∑ j ∈ P, f (lam j) := by
      calc 8 * f r = ∑ _j ∈ P, f r := by rw [sum_const, hPcard, nsmul_eq_mul]; norm_num
        _ ≤ ∑ j ∈ P, f (lam j) := sum_le_sum fun j hj => hf_pos _ (le_of_lt (mem_filter.mp hj).2)
    have hn : 5 * f (-s) ≤ ∑ j ∈ N, f (lam j) := by
      calc 5 * f (-s) = ∑ _j ∈ N, f (-s) := by rw [sum_const, hNcard, nsmul_eq_mul]; norm_num
        _ ≤ ∑ j ∈ N, f (lam j) := sum_le_sum fun j hj => hf_neg _ (le_of_lt (mem_filter.mp hj).2)
    linarith only [hp, hn]
  have hsum_f_eval : 8 * f r + 5 * f (-s) = Qstar - a - b := by
    dsimp only [f]
    linear_combination hquart - a * hquad - b * hlin
  have hsum_f_lhs : ∑ j ∈ S, f (lam j) ≤ (∑ i : F2, lam i ^ 4) - a * (1 - t) - b * (1 - ∑ j ∈ Sᶜ, lam j) := by
    have hrew : ∑ j ∈ S, f (lam j) = (∑ j ∈ S, lam j ^ 4) - a * (∑ j ∈ S, lam j ^ 2) - b * (∑ j ∈ S, lam j) := by
      dsimp only [f]; rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    rw [hrew, hS_sq, hS_sum]
    linarith only [hS_pow4]
  have htail_le : ∑ j ∈ Sᶜ, lam j ≤ Real.sqrt (12 * t) := (le_abs_self _).trans htail_abs
  have h1t : a * t ≤ (4 / 25 : ℝ) * t := mul_le_mul_of_nonneg_right ha_ub.le ht_nn
  have h2t : b * (∑ j ∈ Sᶜ, lam j) ≤ (17 / 2000 : ℝ) * Real.sqrt (12 * t) :=
    calc b * (∑ j ∈ Sᶜ, lam j)
        ≤ b * Real.sqrt (12 * t) := mul_le_mul_of_nonneg_left htail_le hb_pos.le
      _ ≤ (17 / 2000 : ℝ) * Real.sqrt (12 * t) := mul_le_mul_of_nonneg_right hb_ub.le (Real.sqrt_nonneg _)
  linarith only [hsum_f, hsum_f_eval, hsum_f_lhs, h1t, h2t]

/-! ### Spectral bridges for Hermitian and idempotent matrices on `F2` -/

private lemma herm_trace_pow_eq_sum_eigenvalues {A : Matrix F2 F2 ℂ} (hA : A.IsHermitian) (n : ℕ) :
    ((A ^ n).trace).re = ∑ i : F2, (hA.eigenvalues i) ^ n := by
  let U : Matrix F2 F2 ℂ := (hA.eigenvectorUnitary : Matrix F2 F2 ℂ)
  have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using h
  have hUU : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hpow : ∀ k : ℕ, A ^ k = U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) * Uᴴ := by
    intro k
    induction k with
    | zero =>
      have hU1 : U * Uᴴ = 1 := by
        have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
        simpa [U, Matrix.star_eq_conjTranspose] using h
      simp [hU1]
    | succ k ih =>
      conv_lhs => rw [pow_succ, ih]; arg 2; rw [hspec]
      calc
        U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ)
            = U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => ((hA.eigenvalues i ^ k : ℝ) : ℂ)) *
              Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) * Uᴴ := by
              rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ (k + 1) : ℝ) : ℂ)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hdiag : (fun i : F2 => ((hA.eigenvalues i ^ k : ℝ) : ℂ) * (hA.eigenvalues i : ℂ)) =
                  (fun i : F2 => ((hA.eigenvalues i ^ (k + 1) : ℝ) : ℂ)) := by
                funext i; push_cast; rw [pow_succ]
              rw [hdiag]
  rw [hpow n, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_re _

private lemma herm_rank_eq_card_nonzero {A : Matrix F2 F2 ℂ} (hA : A.IsHermitian) :
    A.rank = (univ.filter fun i : F2 => hA.eigenvalues i ≠ 0).card := by
  let U : Matrix F2 F2 ℂ := (hA.eigenvectorUnitary : Matrix F2 F2 ℂ)
  have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using h
  have hUunit : IsUnit U := by
    refine ⟨⟨U, Uᴴ, ?_, ?_⟩, rfl⟩
    · simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
    · simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUstar_unit : IsUnit Uᴴ := by
    refine ⟨⟨Uᴴ, U, ?_, ?_⟩, rfl⟩
    · simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
    · simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  nth_rw 1 [hspec]
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hUstar_unit),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hUunit),
    Matrix.rank_diagonal]
  simp only [Fintype.card_subtype, ne_eq, Complex.ofReal_eq_zero]

private lemma proj_trace_eq_rank {Pproj : Matrix F2 F2 ℂ} (hP : Pproj.IsHermitian) (hIdem : Pproj * Pproj = Pproj) :
    (Pproj.trace).re = (Pproj.rank : ℝ) := by
  let U : Matrix F2 F2 ℂ := (hP.eigenvectorUnitary : Matrix F2 F2 ℂ)
  have hspec : Pproj = U * Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hP.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using h
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hP.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hP.eigenvectorUnitary
  have hdiag_idem : Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) *
      Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) =
      Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) := by
    have h := congrArg (fun M => Uᴴ * M * U) hIdem
    nth_rw 1 [hspec] at h
    nth_rw 2 [hspec] at h
    nth_rw 3 [hspec] at h
    calc
      Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) *
          Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ))
          = (Uᴴ * U) * Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) *
              (Uᴴ * U) * Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) * (Uᴴ * U) := by
              rw [hUU, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      _ = Uᴴ * (U * Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) * Uᴴ *
              (U * Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) * Uᴴ)) * U := by
              simp only [Matrix.mul_assoc]
      _ = Uᴴ * (U * Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) * Uᴴ) * U := h
      _ = (Uᴴ * U) * Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hP.eigenvalues i : ℂ)) := by
              rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have heig01 (i : F2) : hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := by
    have hi := congrFun (congrFun hdiag_idem i) i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hi
    have hR : hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i := by
      apply Complex.ofReal_injective; push_cast; exact hi
    have : hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have htr : (Pproj.trace).re = ∑ i : F2, hP.eigenvalues i := by
    simpa only [pow_one] using herm_trace_pow_eq_sum_eigenvalues hP 1
  rw [htr, herm_rank_eq_card_nonzero hP]
  have hsum : ∑ i : F2, hP.eigenvalues i =
      ∑ i : F2, if hP.eigenvalues i ≠ 0 then (1 : ℝ) else 0 :=
    sum_congr rfl fun i _ => by
      rcases heig01 i with h0 | h1
      · simp [h0]
      · simp [h1]
  rw [hsum, sum_boole]

private lemma realign_spectral_sums (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    let hC := realign_isHermitian ψ
    let lam := hC.eigenvalues
    (∑ i : F2, lam i = 1) ∧ (∑ i : F2, lam i ^ 2 = 1) ∧ (∑ i : F2, lam i ^ 4 = Q ψ) := by
  intro hC lam
  refine ⟨?_, ?_, ?_⟩
  · have h := herm_trace_pow_eq_sum_eigenvalues hC 1
    simp only [pow_one] at h
    rw [← h, realign_trace ψ hn]; simp
  · have h := herm_trace_pow_eq_sum_eigenvalues hC 2
    rw [← h, realign_trace_sq ψ hn]; simp
  · have h := herm_trace_pow_eq_sum_eigenvalues hC 4
    rw [← h, realign_trace_pow4 ψ]

theorem realign_rank_gt_13 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hr : (realign ψ).rank ≤ 13) : Qstar ≤ Q ψ := by
  by_cases hQgt : 49 / 625 < Q ψ
  · exact (Qstar_bounds.2.trans hQgt).le
  · push Not at hQgt
    let hC := realign_isHermitian ψ
    let lam := hC.eigenvalues
    obtain ⟨h1, h2, h4⟩ := realign_spectral_sums ψ hn
    let supp : Finset F2 := univ.filter fun i => lam i ≠ 0
    have hsupp_card : supp.card ≤ 13 := by
      rwa [← herm_rank_eq_card_nonzero hC]
    have hcardF2 : 13 ≤ Fintype.card F2 := by simp [F2, ZMod.card]
    obtain ⟨S, hsuppS, hScard⟩ :=
      Finset.exists_superset_card_eq hsupp_card hcardF2
    have hzero : ∀ j ∈ Sᶜ, lam j = 0 := by
      intro j hj
      by_contra hne
      have : j ∈ S := hsuppS (mem_filter.mpr ⟨mem_univ j, hne⟩)
      exact (mem_compl.mp hj) this
    have ht0 : ∑ j ∈ Sᶜ, lam j ^ 2 = 0 :=
      sum_eq_zero fun j hj => by simp [hzero j hj]
    have hqs := quartic_support lam S h1 h2 hScard (by rwa [h4]) (by linarith)
    simp only [ht0, mul_zero, sub_zero, Real.sqrt_zero] at hqs
    linarith

theorem realign_purity_lt_Qstar_rank_ge_14 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hp : purity ψ < Qstar) : 14 ≤ (realign ψ).rank := by
  by_contra hlt
  push Not at hlt
  have h13 : (realign ψ).rank ≤ 13 := by omega
  have hge := realign_rank_gt_13 ψ hn h13
  linarith [Q_le_purity ψ]

theorem realign_tail_lower (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hp : purity ψ ≤ 1 / 13 + 1 / 60000)
    (Pproj : Matrix F2 F2 ℂ) (hPh : Pproj.IsHermitian) (hPi : Pproj * Pproj = Pproj) (hPr : Pproj.rank ≤ 13) :
    1 / 2500 < ((((1 - Pproj) * realign ψ) * ((1 - Pproj) * realign ψ)ᴴ).trace).re := by
  let C := realign ψ
  let hC := realign_isHermitian ψ
  let lam := hC.eigenvalues
  obtain ⟨h1, h2, h4⟩ := realign_spectral_sums ψ hn
  -- Choose S ⊆ F2 of cardinality 13 maximizing ∑_{i ∈ S} lam_i²
  have hne : (Finset.powersetCard 13 (univ : Finset F2)).Nonempty := by
    refine Finset.powersetCard_nonempty.mpr ?_
    simp [F2, ZMod.card]
  obtain ⟨S, hSmem, hSmax⟩ :=
    Finset.exists_max_image (Finset.powersetCard 13 (univ : Finset F2))
      (fun T => ∑ i ∈ T, lam i ^ 2) hne
  have hScard : S.card = 13 := (Finset.mem_powersetCard.mp hSmem).2
  have hdom : ∀ i ∈ S, ∀ j ∈ Sᶜ, lam j ^ 2 ≤ lam i ^ 2 := by
    intro i hi j hj
    have hj_not : j ∉ S := mem_compl.mp hj
    let T := insert j (S.erase i)
    have hTcard : T.card = 13 := by
      have hj_not' : j ∉ S.erase i := fun h => hj_not (mem_of_mem_erase h)
      rw [card_insert_of_notMem hj_not', card_erase_of_mem hi, hScard]
    have hTmem : T ∈ Finset.powersetCard 13 (univ : Finset F2) :=
      Finset.mem_powersetCard.mpr ⟨subset_univ _, hTcard⟩
    have hle := hSmax T hTmem
    have hsumT : ∑ x ∈ T, lam x ^ 2 = lam j ^ 2 + (∑ x ∈ S, lam x ^ 2) - lam i ^ 2 := by
      have hj_not' : j ∉ S.erase i := fun h => hj_not (mem_of_mem_erase h)
      rw [sum_insert hj_not', sum_erase_eq_sub hi]
      ring
    linarith only [hle, hsumT]
  -- Prove t = ∑_{j ∈ Sᶜ} lam_j² > 1/2500 via quartic_support
  let t : ℝ := ∑ j ∈ Sᶜ, lam j ^ 2
  have ht_gt : 1 / 2500 < t := by
    by_contra hle
    push Not at hle
    have hQle : Q ψ ≤ 1 / 13 + 1 / 60000 := (Q_le_purity ψ).trans hp
    have hQ49 : ∑ i : F2, lam i ^ 4 ≤ 49 / 625 := by linarith only [h4, hQle]
    have hqs := quartic_support lam S h1 h2 hScard hQ49 hle
    have hsqrt_le : Real.sqrt (12 * t) ≤ 7 / 100 := by
      rw [Real.sqrt_le_iff]; constructor <;> [norm_num; linarith only [hle]]
    have hQstar_gt := Qstar_bounds.1
    linarith only [hqs, h4, hQle, hle, hsqrt_le, hQstar_gt]
  -- Eckart-Young / Ky Fan inequality: t ≤ Re Tr(((1 - Π) C)((1 - Π) C)ᴴ)
  let U : Matrix F2 F2 ℂ := (hC.eigenvectorUnitary : Matrix F2 F2 ℂ)
  have hspec : C = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    have h := hC.spectral_theorem
    simpa [C, lam, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using h
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hC.eigenvectorUnitary
  have hCsq : C ^ 2 = U * Matrix.diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [sq, hspec]
    calc
      U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (lam i : ℂ)) *
            Matrix.diagonal (fun i => (lam i : ℂ))) * Uᴴ := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hdiag : (fun i : F2 => (lam i : ℂ) * (lam i : ℂ)) =
                (fun i : F2 => ((lam i ^ 2 : ℝ) : ℂ)) := by
              funext i; push_cast; ring
            rw [hdiag]
  let A : Matrix F2 F2 ℂ := Uᴴ * Pproj * U
  have hAh : Aᴴ = A := by
    dsimp only [A]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hPh.eq, Matrix.mul_assoc]
  have hAi : A * A = A := by
    have hU1 : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hC.eigenvectorUnitary
    dsimp only [A]
    calc
      Uᴴ * Pproj * U * (Uᴴ * Pproj * U) = Uᴴ * Pproj * (U * Uᴴ) * Pproj * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (Pproj * Pproj) * U := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * Pproj * U := by rw [hPi]
  let w : F2 → ℝ := fun i => (A i i).re
  have hw_diag (i : F2) : w i = ∑ j : F2, ‖A j i‖ ^ 2 := by
    have hii : A i i = (Aᴴ * A) i i := by rw [hAh, hAi]
    have hre := congrArg Complex.re hii
    change (A i i).re = ∑ j : F2, ‖A j i‖ ^ 2
    rw [hre]
    change (∑ j : F2, star (A j i) * A j i).re = ∑ j : F2, ‖A j i‖ ^ 2
    simp_rw [mul_comm (star _), Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_sum, Complex.ofReal_re]
  have hw_bounds (i : F2) : 0 ≤ w i ∧ w i ≤ 1 := by
    have hnn : 0 ≤ w i := by rw [hw_diag]; exact sum_nonneg fun _ _ => sq_nonneg _
    have hsq_le : w i ^ 2 ≤ w i := by
      calc
        w i ^ 2 = (A i i).re ^ 2 := rfl
        _ ≤ ‖A i i‖ ^ 2 := by
            have hab := Complex.abs_re_le_norm (A i i)
            rw [← sq_abs (A i i).re]
            exact pow_le_pow_left₀ (abs_nonneg _) hab 2
        _ ≤ ∑ j : F2, ‖A j i‖ ^ 2 := by
            have hle := Finset.single_le_sum (f := fun j : F2 => ‖A j i‖ ^ 2)
              (fun j _ => sq_nonneg ‖A j i‖) (mem_univ i)
            exact hle
        _ = w i := (hw_diag i).symm
    refine ⟨hnn, ?_⟩
    by_contra hgt
    push Not at hgt
    have hmul : w i < w i * w i := lt_mul_of_one_lt_right (by linarith only [hgt]) hgt
    linarith only [hmul, hsq_le]
  have hw_sum : ∑ i : F2, w i ≤ 13 := by
    have htr : ∑ i : F2, w i = (A.trace).re := by
      change (∑ i : F2, (A i i).re) = (∑ i : F2, A i i).re
      rw [Complex.re_sum]
    have hAtr : A.trace = Pproj.trace := by
      dsimp only [A]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        show U * Uᴴ = 1 by simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hC.eigenvectorUnitary,
        Matrix.one_mul]
    rw [htr, hAtr, proj_trace_eq_rank hPh hPi]
    exact_mod_cast hPr
  have htr_proj : ((C ^ 2 * Pproj).trace).re = ∑ i : F2, w i * lam i ^ 2 := by
    have heq : (C ^ 2 * Pproj).trace = (Matrix.diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ)) * A).trace := by
      rw [hCsq]
      dsimp only [A]
      calc
        (U * Matrix.diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ)) * Uᴴ * Pproj).trace
            = (Pproj * (U * Matrix.diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ)) * Uᴴ)).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Uᴴ * Pproj * U * Matrix.diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ))).trace := by
              rw [show Pproj * (U * Matrix.diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ)) * Uᴴ) =
                (Pproj * U * Matrix.diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ))) * Uᴴ by
                simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ)) * (Uᴴ * Pproj * U)).trace :=
              Matrix.trace_mul_comm _ _
    rw [heq]
    change (∑ i : F2, (Matrix.diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) * A) i i).re = _
    simp_rw [Matrix.diagonal_mul, Complex.re_sum, Complex.re_ofReal_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hky_fan : ∑ i : F2, w i * lam i ^ 2 ≤ ∑ i ∈ S, lam i ^ 2 := by
    have hSne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image S (fun i => lam i ^ 2) hSne
    let c : ℝ := lam i0 ^ 2
    have hS_ge : ∀ i ∈ S, c ≤ lam i ^ 2 := fun i hi => hmin i hi
    have hSc_le : ∀ j ∈ Sᶜ, lam j ^ 2 ≤ c := fun j hj => hdom i0 hi0 j hj
    have hsplit_w : ∑ i : F2, w i = (∑ i ∈ S, w i) + ∑ j ∈ Sᶜ, w j := (sum_add_sum_compl S w).symm
    have hsplit_wl : ∑ i : F2, w i * lam i ^ 2 =
        (∑ i ∈ S, w i * lam i ^ 2) + ∑ j ∈ Sᶜ, w j * lam j ^ 2 :=
      (sum_add_sum_compl S (fun i => w i * lam i ^ 2)).symm
    rw [hsplit_wl]
    have h1' : ∑ i ∈ S, (1 - w i) * c ≤ ∑ i ∈ S, (1 - w i) * lam i ^ 2 :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hS_ge i hi) (by linarith only [(hw_bounds i).2])
    have h2' : ∑ j ∈ Sᶜ, w j * lam j ^ 2 ≤ ∑ j ∈ Sᶜ, w j * c :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hSc_le j hj) (hw_bounds j).1
    have hc_nn : 0 ≤ c := sq_nonneg _
    have hgap : ∑ i ∈ S, (1 - w i) * c - ∑ j ∈ Sᶜ, w j * c = c * (13 - ∑ i : F2, w i) := by
      rw [← sum_mul, ← sum_mul, sum_sub_distrib, sum_const, hScard, nsmul_eq_mul, mul_one, hsplit_w]
      ring
    have hexp : ∑ i ∈ S, lam i ^ 2 - ∑ i ∈ S, w i * lam i ^ 2 =
        ∑ i ∈ S, (1 - w i) * lam i ^ 2 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have hgap_nn : 0 ≤ c * (13 - ∑ i : F2, w i) := mul_nonneg hc_nn (by linarith only [hw_sum])
    linarith only [h1', h2', hgap, hexp, hgap_nn]
  have htr_tail : ((((1 - Pproj) * C) * ((1 - Pproj) * C)ᴴ).trace).re =
      1 - ∑ i : F2, w i * lam i ^ 2 := by
    have h1Ph : (1 - Pproj)ᴴ = 1 - Pproj := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh.eq]
    have h1Pi : (1 - Pproj) * (1 - Pproj) = 1 - Pproj := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hPi]; abel
    have hCC : C * Cᴴ = C ^ 2 := by rw [hC.eq, sq]
    have htr : (((1 - Pproj) * C) * ((1 - Pproj) * C)ᴴ).trace = (C ^ 2).trace - (C ^ 2 * Pproj).trace := by
      calc
        (((1 - Pproj) * C) * ((1 - Pproj) * C)ᴴ).trace
            = ((1 - Pproj) * C * (Cᴴ * (1 - Pproj)ᴴ)).trace := by rw [Matrix.conjTranspose_mul]
        _ = ((1 - Pproj) * (C * Cᴴ) * (1 - Pproj)).trace := by rw [h1Ph]; simp only [Matrix.mul_assoc]
        _ = ((1 - Pproj) * (1 - Pproj) * C ^ 2).trace := by
              rw [hCC, Matrix.trace_mul_comm ((1 - Pproj) * C ^ 2), ← Matrix.mul_assoc]
        _ = (C ^ 2 * (1 - Pproj)).trace := by rw [h1Pi, Matrix.trace_mul_comm]
        _ = (C ^ 2).trace - (C ^ 2 * Pproj).trace := by rw [mul_sub, mul_one, Matrix.trace_sub]
    rw [htr, Complex.sub_re, realign_trace_sq ψ hn, Complex.one_re, htr_proj]
  have ht_eq : t = 1 - ∑ i ∈ S, lam i ^ 2 := by
    have hsum := sum_add_sum_compl S (fun i => lam i ^ 2)
    linarith only [hsum, h2]
  linarith only [ht_gt, ht_eq, hky_fan, htr_tail]

/-! ### Part 3: Antiunitary reflection overlap vector `qAnti` -/

private lemma qAnti_step_reord (ψ : F2 → ℂ) (g : F4) :
    (∑ x : F2, ∑ c : F2,
      star (ψ x) * ψ (x + c) * χ (-dot g.2 c) *
        star (ψ (2 • x + g.1)) * ψ (2 • x + g.1 + 2 • c)) =
    (1 / 25 : ℂ) * ∑ c : F2, ∑ b : F2,
      χ (dot b g.1 - dot g.2 c) *
        (∑ x : F2, ψ (x + c) * χ (dot (2 • b) x) * star (ψ x)) *
        (∑ z : F2, ψ (z + 2 • c) * χ (dot (-b) z) * star (ψ z)) := by
  have hdelta (x : F2) (f : F2 → ℂ) :
      f (2 • x + g.1) = (1 / 25 : ℂ) * ∑ z : F2, ∑ b : F2, χ (dot b (2 • x + g.1 - z)) * f z := by
    have hinner (z : F2) : (∑ b : F2, χ (dot b (2 • x + g.1 - z)) * f z) =
        (if z = 2 • x + g.1 then (25 : ℂ) else 0) * f z := by
      rw [← sum_mul]
      congr 1
      have : ∑ b : F2, χ (dot b (2 • x + g.1 - z)) = ∑ b : F2, χ (dot (2 • x + g.1 - z) b) :=
        sum_congr rfl fun b _ => by rw [dot_comm]
      rw [this, sum_chi_f2]
      by_cases hz : z = 2 • x + g.1
      · subst hz; simp
      · have hne : 2 • x + g.1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
        rw [if_neg hne, if_neg hz]
    rw [sum_congr rfl fun z _ => hinner z]
    simp
  have hpt (x c : F2) :
      star (ψ x) * ψ (x + c) * χ (-dot g.2 c) *
        star (ψ (2 • x + g.1)) * ψ (2 • x + g.1 + 2 • c) =
      (1 / 25 : ℂ) * ∑ z : F2, ∑ b : F2,
        χ (dot b g.1 - dot g.2 c) *
          (ψ (x + c) * χ (dot (2 • b) x) * star (ψ x)) *
          (ψ (z + 2 • c) * χ (dot (-b) z) * star (ψ z)) := by
    have hd := hdelta x (fun z => star (ψ z) * ψ (z + 2 • c))
    rw [show star (ψ x) * ψ (x + c) * χ (-dot g.2 c) *
        star (ψ (2 • x + g.1)) * ψ (2 • x + g.1 + 2 • c) =
        star (ψ x) * ψ (x + c) * χ (-dot g.2 c) *
          (star (ψ (2 • x + g.1)) * ψ (2 • x + g.1 + 2 • c)) by ring, hd]
    rw [show star (ψ x) * ψ (x + c) * χ (-dot g.2 c) *
        ((1 / 25 : ℂ) * ∑ z : F2, ∑ b : F2,
          χ (dot b (2 • x + g.1 - z)) * (star (ψ z) * ψ (z + 2 • c))) =
        (1 / 25 : ℂ) * ∑ z : F2, ∑ b : F2,
          star (ψ x) * ψ (x + c) * χ (-dot g.2 c) *
            (χ (dot b (2 • x + g.1 - z)) * (star (ψ z) * ψ (z + 2 • c))) by
      rw [← mul_assoc, mul_comm _ (1 / 25 : ℂ), mul_assoc, mul_sum]
      congr 1; exact sum_congr rfl fun z _ => by rw [mul_sum]]
    congr 1
    refine sum_congr rfl fun z _ => sum_congr rfl fun b _ => ?_
    have hph : (-dot g.2 c) + dot b (2 • x + g.1 - z) =
        (dot b g.1 - dot g.2 c) + dot (2 • b) x + dot (-b) z := by
      simp [dot, Fin.sum_univ_two]; ring
    rw [show star (ψ x) * ψ (x + c) * χ (-dot g.2 c) *
        (χ (dot b (2 • x + g.1 - z)) * (star (ψ z) * ψ (z + 2 • c))) =
        (χ (-dot g.2 c) * χ (dot b (2 • x + g.1 - z))) *
          (ψ (x + c) * star (ψ x)) * (ψ (z + 2 • c) * star (ψ z)) by ring,
      ← chi_add, hph, chi_add, chi_add]
    ring
  simp_rw [hpt]
  let Afun : F2 → F2 → F2 → ℂ := fun c b x => ψ (x + c) * χ (dot (2 • b) x) * star (ψ x)
  let Bfun : F2 → F2 → F2 → ℂ := fun c b z => ψ (z + 2 • c) * χ (dot (-b) z) * star (ψ z)
  let Kterm : F2 → F2 → F2 → F2 → ℂ :=
    fun c b x z => χ (dot b g.1 - dot g.2 c) * Afun c b x * Bfun c b z
  change (∑ x : F2, ∑ c : F2, (1 / 25 : ℂ) * ∑ z : F2, ∑ b : F2, Kterm c b x z) =
    (1 / 25 : ℂ) * ∑ c : F2, ∑ b : F2,
      χ (dot b g.1 - dot g.2 c) * (∑ x : F2, Afun c b x) * (∑ z : F2, Bfun c b z)
  have hpull : (∑ x : F2, ∑ c : F2, (1 / 25 : ℂ) * ∑ z : F2, ∑ b : F2, Kterm c b x z) =
      (1 / 25 : ℂ) * ∑ x : F2, ∑ c : F2, ∑ z : F2, ∑ b : F2, Kterm c b x z := by
    rw [mul_sum]; refine sum_congr rfl fun x _ => by rw [mul_sum]
  have hreord : (∑ x : F2, ∑ c : F2, ∑ z : F2, ∑ b : F2, Kterm c b x z) =
      ∑ c : F2, ∑ b : F2, ∑ x : F2, ∑ z : F2, Kterm c b x z := by
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    have hswap : (∑ x : F2, ∑ z : F2, ∑ b : F2, Kterm c b x z) =
        ∑ x : F2, ∑ b : F2, ∑ z : F2, Kterm c b x z :=
      sum_congr rfl fun x _ => sum_comm
    rw [hswap, sum_comm]
  rw [hpull, hreord]
  refine congrArg ((1 / 25 : ℂ) * ·) (sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_)
  calc
    (∑ x : F2, ∑ z : F2, Kterm c b x z)
        = ∑ x : F2, (χ (dot b g.1 - dot g.2 c) * Afun c b x) * ∑ z : F2, Bfun c b z :=
          sum_congr rfl fun x _ => (mul_sum _ _ _).symm
    _ = (∑ x : F2, χ (dot b g.1 - dot g.2 c) * Afun c b x) * ∑ z : F2, Bfun c b z :=
          (sum_mul _ _ _).symm
    _ = χ (dot b g.1 - dot g.2 c) * (∑ x : F2, Afun c b x) * ∑ z : F2, Bfun c b z := by
          rw [← mul_sum]

private lemma qAnti_step_prod (ψ : F2 → ℂ) (c b : F2) :
    (∑ x : F2, ψ (x + c) * χ (dot (2 • b) x) * star (ψ x)) *
    (∑ z : F2, ψ (z + 2 • c) * χ (dot (-b) z) * star (ψ z)) =
    H ψ (-c, 2 • b) * H ψ (2 • (-c, 2 • b)) := by
  have hA : (∑ x : F2, ψ (x + c) * χ (dot (2 • b) x) * star (ψ x)) =
      χ (-dot b c) * H ψ (-c, 2 • b) := by
    unfold H
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight c) _ _ fun x => ?_
    simp only [Equiv.coe_addRight, add_neg_cancel_right]
    have hph : dot (2 • b) x = -dot b c + dot (2 • b) (x + c + 3 • (-c)) := by
      simp only [dot, Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply, nsmul_f2_apply, Nat.cast_ofNat]
      have ht (i : Fin 2) : (2 : ZMod 5) * b i * x i =
          -(b i * c i) + (2 : ZMod 5) * b i * (x i + c i + (3 : ZMod 5) * (-c i)) := by
        rw [add_assoc (x i), z5_add_three_neg (c i)]
        have h0 := z5_neg_plus_6 (c i)
        linear_combination -b i * h0
      rw [ht 0, ht 1]; ring
    rw [hph, chi_add]; ring
  have hB : (∑ z : F2, ψ (z + 2 • c) * χ (dot (-b) z) * star (ψ z)) =
      χ (dot b c) * H ψ (2 • (-c, 2 • b)) := by
    unfold H
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (2 • c)) _ _ fun z => ?_
    simp only [Equiv.coe_addRight]
    have h1 : z + 2 • c + (2 • (-c, 2 • b)).1 = z := by
      funext i; simp only [Prod.smul_fst, Pi.add_apply, Pi.neg_apply, nsmul_f2_apply, Nat.cast_ofNat]; ring
    have h2 : (2 • (-c, 2 • b)).2 = -b := by
      funext i; simp only [Prod.smul_snd, Pi.neg_apply, nsmul_f2_apply, Nat.cast_ofNat]
      exact z5_mul2_2 (b i)
    have hph : dot (-b) z = dot b c + dot (-b) (z + 2 • c + 3 • (2 • (-c, 2 • b)).1) := by
      simp only [dot, Fin.sum_univ_two, Prod.smul_fst, Pi.add_apply, Pi.neg_apply, nsmul_f2_apply, Nat.cast_ofNat]
      have ht (i : Fin 2) : -b i * z i =
          b i * c i + -b i * (z i + (2 : ZMod 5) * c i + (3 : ZMod 5) * ((2 : ZMod 5) * -c i)) := by
        rw [add_assoc (z i), show (2 : ZMod 5) * -c i = -(2 : ZMod 5) * c i by ring, z5_two_add_three_neg (c i)]
        ring
      rw [ht 0, ht 1]; ring
    rw [h1, h2, hph, chi_add]; ring
  rw [hA, hB]
  have hcancel : χ (-dot b c) * χ (dot b c) = 1 := by
    rw [← chi_add, neg_add_cancel, chi_zero]
  calc
    χ (-dot b c) * H ψ (-c, 2 • b) * (χ (dot b c) * H ψ (2 • (-c, 2 • b)))
        = (χ (-dot b c) * χ (dot b c)) * (H ψ (-c, 2 • b) * H ψ (2 • (-c, 2 • b))) := by ring
    _ = H ψ (-c, 2 • b) * H ψ (2 • (-c, 2 • b)) := by rw [hcancel, one_mul]

lemma qAnti_eq_sympFT_complex (ψ : F2 → ℂ) (g : F4) :
    ((qAnti ψ g : ℝ) : ℂ) =
      (1 / 25 : ℂ) * ∑ a : F4, χ (symp (2 • g.1, g.2) a) * H ψ (2 • a) * H ψ a := by
  have h1 : ((qAnti ψ g : ℝ) : ℂ) =
      ∑ x : F2, ∑ y : F2,
        star (ψ x) * ψ y * χ (dot g.2 (x - y)) *
          star (ψ (2 • x + g.1)) * ψ (2 • y + g.1) := by
    unfold qAnti
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [star_mul, star_mul, star_star, star_star, star_chi, dot_sub_right, sub_eq_add_neg, chi_add]
    ring
  have h2 :
      (∑ x : F2, ∑ y : F2,
        star (ψ x) * ψ y * χ (dot g.2 (x - y)) *
          star (ψ (2 • x + g.1)) * ψ (2 • y + g.1)) =
      ∑ x : F2, ∑ c : F2,
        star (ψ x) * ψ (x + c) * χ (-dot g.2 c) *
          star (ψ (2 • x + g.1)) * ψ (2 • x + g.1 + 2 • c) := by
    refine sum_congr rfl fun x _ => ?_
    exact (Fintype.sum_equiv (Equiv.addLeft x)
      (fun c => star (ψ x) * ψ (x + c) * χ (-dot g.2 c) *
        star (ψ (2 • x + g.1)) * ψ (2 • x + g.1 + 2 • c))
      (fun y => star (ψ x) * ψ y * χ (dot g.2 (x - y)) *
        star (ψ (2 • x + g.1)) * ψ (2 • y + g.1))
      fun c => by
        simp only [Equiv.coe_addLeft]
        have hsub : x - (x + c) = -c := by abel
        have hadd : 2 • (x + c) + g.1 = 2 • x + g.1 + 2 • c := by
          funext i; simp only [Pi.add_apply, nsmul_f2_apply, Nat.cast_ofNat]; ring
        rw [hsub, dot_neg_right, hadd]).symm
  rw [h1, h2, qAnti_step_reord ψ g]
  refine congrArg ((1 / 25 : ℂ) * ·) ?_
  have hprod_sum :
      (∑ c : F2, ∑ b : F2, χ (dot b g.1 - dot g.2 c) *
        (∑ x : F2, ψ (x + c) * χ (dot (2 • b) x) * star (ψ x)) *
        (∑ z : F2, ψ (z + 2 • c) * χ (dot (-b) z) * star (ψ z))) =
      ∑ p : F4, χ (dot p.2 g.1 - dot g.2 p.1) *
        (H ψ (-p.1, 2 • p.2) * H ψ (2 • (-p.1, 2 • p.2))) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
    rw [mul_assoc, qAnti_step_prod ψ c b]
  rw [hprod_sum]
  let e : F4 ≃ F4 :=
    { toFun := fun p => (-p.1, (2 : ZMod 5) • p.2)
      invFun := fun a => (-a.1, (3 : ZMod 5) • a.2)
      left_inv := fun p => by
        apply Prod.ext
        · exact neg_neg p.1
        · funext i; simp only [Pi.smul_apply, smul_eq_mul]; exact z5_mul3_2 (p.2 i)
      right_inv := fun a => by
        apply Prod.ext
        · exact neg_neg a.1
        · funext i; simp only [Pi.smul_apply, smul_eq_mul]; exact z5_mul2_3 (a.2 i) }
  refine Fintype.sum_equiv e _ _ fun p => ?_
  have hep : (-p.1, 2 • p.2) = e p := by
    apply Prod.ext
    · rfl
    · funext i; simp only [e, Equiv.coe_fn_mk, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  have hph : dot p.2 g.1 - dot g.2 p.1 = symp (2 • g.1, g.2) (e p) := by
    simp only [symp, e, dot, Fin.sum_univ_two, Equiv.coe_fn_mk, Pi.neg_apply, Pi.smul_apply,
      nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    have ht (i : Fin 2) : -((2 : ZMod 5) * g.1 i * ((2 : ZMod 5) * p.2 i)) = p.2 i * g.1 i := by
      rw [show (2 : ZMod 5) * g.1 i * ((2 : ZMod 5) * p.2 i) = g.1 i * ((2 : ZMod 5) * ((2 : ZMod 5) * p.2 i)) by ring,
        z5_mul2_2 (p.2 i)]
      ring
    calc
      p.2 0 * g.1 0 + p.2 1 * g.1 1 - (g.2 0 * p.1 0 + g.2 1 * p.1 1)
          = (g.2 0 * -p.1 0 + g.2 1 * -p.1 1) + (p.2 0 * g.1 0 + p.2 1 * g.1 1) := by ring
      _ = (g.2 0 * -p.1 0 + g.2 1 * -p.1 1) -
          ((2 : ZMod 5) * g.1 0 * ((2 : ZMod 5) * p.2 0) + (2 : ZMod 5) * g.1 1 * ((2 : ZMod 5) * p.2 1)) := by
            rw [← ht 0, ← ht 1]; ring
  rw [hep, hph]
  ring

lemma qAnti_eq_sympFT (ψ : F2 → ℂ) (g : F4) :
    qAnti ψ g = (1 / 25 : ℝ) * (∑ a : F4, χ (symp (2 • g.1, g.2) a) * H ψ (2 • a) * H ψ a).re := by
  have h := congrArg Complex.re (qAnti_eq_sympFT_complex ψ g)
  simpa only [Complex.ofReal_re, show (1 / 25 : ℂ) = ((1 / 25 : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul] using h

lemma qAnti_rescaled_eq_sympFT (ψ : F2 → ℂ) (g : F4) :
    qAnti ψ (3 • g.1, g.2) =
      (1 / 25 : ℝ) * (∑ a : F4, χ (symp g a) * H ψ (2 • a) * H ψ a).re := by
  rw [qAnti_eq_sympFT]
  have h23 : 2 • (3 • g.1) = g.1 := by
    funext i; simp only [nsmul_f2_apply, Nat.cast_ofNat]; exact z5_mul2_3 (g.1 i)
  rw [h23]

lemma qAnti_nonneg (ψ : F2 → ℂ) (g : F4) : 0 ≤ qAnti ψ g := by
  unfold qAnti; positivity

lemma qAnti_le_one (ψ : F2 → ℂ) (hn : IsNormalized ψ) (g : F4) : qAnti ψ g ≤ 1 := by
  unfold qAnti
  have h1 : ‖∑ x : F2, star (ψ x) * χ (dot g.2 x) * star (ψ (2 • x + g.1))‖ ≤
      ∑ x : F2, ‖ψ x‖ * ‖ψ (2 • x + g.1)‖ := by
    calc
      ‖∑ x : F2, star (ψ x) * χ (dot g.2 x) * star (ψ (2 • x + g.1))‖
          ≤ ∑ x : F2, ‖star (ψ x) * χ (dot g.2 x) * star (ψ (2 • x + g.1))‖ := norm_sum_le _ _
      _ = ∑ x : F2, ‖ψ x‖ * ‖ψ (2 • x + g.1)‖ :=
          sum_congr rfl fun x _ => by simp [norm_chi]
  have hsq1 : ‖∑ x : F2, star (ψ x) * χ (dot g.2 x) * star (ψ (2 • x + g.1))‖ ^ 2 ≤
      (∑ x : F2, ‖ψ x‖ * ‖ψ (2 • x + g.1)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F2)
    (fun x => ‖ψ x‖) (fun x => ‖ψ (2 • x + g.1)‖)
  have hbij : Function.Bijective (fun x : F2 => 2 • x + g.1) := by
    have hadd : Function.Bijective (fun y : F2 => y + g.1) := (Equiv.addRight g.1).bijective
    have hsm : Function.Bijective (fun x : F2 => (2 : ℕ) • x) := by
      have : (fun x : F2 => (2 : ℕ) • x) = fun x : F2 => (2 : ZMod 5) • x := by
        funext x; exact nsmul_f2 2 x
      rw [this]; exact smul_f2_bij (by decide)
    exact hadd.comp hsm
  have hnorm2 : ∑ x : F2, ‖ψ (2 • x + g.1)‖ ^ 2 = 1 :=
    (Fintype.sum_bijective _ hbij (fun x => ‖ψ (2 • x + g.1)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2)
      fun _ => rfl).trans hn
  rw [hn, hnorm2, mul_one] at hcs
  linarith

lemma qAnti_sum (ψ : F2 → ℂ) (hn : IsNormalized ψ) : ∑ g : F4, qAnti ψ g = 25 := by
  have htot : ((∑ g : F4, qAnti ψ g : ℝ) : ℂ) = 25 := by
    rw [Complex.ofReal_sum]
    simp_rw [qAnti_eq_sympFT_complex, ← mul_sum]
    rw [sum_comm]
    let e : F4 ≃ F4 :=
      { toFun := fun g => (g.2, -(2 : ZMod 5) • g.1)
        invFun := fun h => (-(3 : ZMod 5) • h.2, h.1)
        left_inv := fun g => by
          apply Prod.ext
          · funext i; simp only [Pi.smul_apply, smul_eq_mul]; exact z5_neg3_neg2 (g.1 i)
          · rfl
        right_inv := fun h => by
          apply Prod.ext
          · rfl
          · funext i; simp only [Pi.smul_apply, smul_eq_mul]; exact z5_neg2_neg3 (h.2 i) }
    have hinner (a : F4) :
        (∑ g : F4, χ (symp (2 • g.1, g.2) a)) = if a = 0 then 625 else 0 := by
      have hre : (∑ g : F4, χ (symp (2 • g.1, g.2) a)) =
          (∑ u : F2, χ (dot a.1 u)) * (∑ v : F2, χ (dot a.2 v)) := by
        rw [sum_mul]
        rw [Fintype.sum_equiv e _ (fun h : F4 => χ (dot a.1 h.1) * χ (dot a.2 h.2))
          fun g => by
            have : symp (2 • g.1, g.2) a = dot a.1 (e g).1 + dot a.2 (e g).2 := by
              simp [symp, e, dot, Fin.sum_univ_two]; ring
            rw [this, chi_add]]
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun u _ => by rw [mul_sum]
      rw [hre, sum_chi_f2, sum_chi_f2]
      by_cases ha : a = 0
      · subst ha; norm_num
      · rw [if_neg ha]
        by_cases h1 : a.1 = 0
        · have h2 : a.2 ≠ 0 := fun h2 => ha (Prod.ext h1 h2)
          rw [if_pos h1, if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
    have hrew (a : F4) :
        (∑ g : F4, χ (symp (2 • g.1, g.2) a) * H ψ (2 • a) * H ψ a) =
          (∑ g : F4, χ (symp (2 • g.1, g.2) a)) * (H ψ (2 • a) * H ψ a) := by
      rw [sum_mul]; exact sum_congr rfl fun g _ => by ring
    simp_rw [hrew, hinner]
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, smul_zero, H_zero ψ hn]
    norm_num
  have hre := congrArg Complex.re htot
  simpa only [Complex.ofReal_re, Complex.re_ofNat] using hre

lemma qAnti_sum_sq (ψ : F2 → ℂ) : ∑ g : F4, qAnti ψ g ^ 2 = 25 * Q ψ := by
  let f : F4 → ℂ := fun a => H ψ (2 • a) * H ψ a
  have hq (g : F4) :
      ((qAnti ψ g : ℝ) : ℂ) = (1 / 25 : ℂ) * ∑ a : F4, χ (symp (2 • g.1, g.2) a) * f a := by
    rw [qAnti_eq_sympFT_complex]
    congr 1; exact sum_congr rfl fun a _ => by dsimp only [f]; ring
  let e : F4 ≃ F4 :=
    { toFun := fun g => (g.2, -(2 : ZMod 5) • g.1)
      invFun := fun h => (-(3 : ZMod 5) • h.2, h.1)
      left_inv := fun g => by
        apply Prod.ext
        · funext i; simp only [Pi.smul_apply, smul_eq_mul]; exact z5_neg3_neg2 (g.1 i)
        · rfl
      right_inv := fun h => by
        apply Prod.ext
        · rfl
        · funext i; simp only [Pi.smul_apply, smul_eq_mul]; exact z5_neg2_neg3 (h.2 i) }
  have hnorm_q (g : F4) : qAnti ψ g ^ 2 = ‖((qAnti ψ g : ℝ) : ℂ)‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (qAnti_nonneg ψ g)]
  simp_rw [hnorm_q, hq, norm_mul, mul_pow,
    show ‖(1 / 25 : ℂ)‖ ^ 2 = (1 / 625 : ℝ) by norm_num]
  rw [← mul_sum]
  have hpar4 :
      (∑ g : F4, ‖∑ a : F4, χ (symp (2 • g.1, g.2) a) * f a‖ ^ 2) =
        625 * ∑ a : F4, ‖f a‖ ^ 2 := by
    have hre (g : F4) :
        (∑ a : F4, χ (symp (2 • g.1, g.2) a) * f a) =
          ∑ u : F2, (∑ v : F2, f (u, v) * χ (dot (e g).2 v)) * χ (dot (e g).1 u) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun v _ => ?_
      have : symp (2 • g.1, g.2) (u, v) = dot (e g).1 u + dot (e g).2 v := by
        simp [symp, e, dot, Fin.sum_univ_two]; ring
      rw [this, chi_add]; ring
    simp_rw [hre]
    rw [Fintype.sum_equiv e _
      (fun h : F4 => ‖∑ u : F2, (∑ v : F2, f (u, v) * χ (dot h.2 v)) * χ (dot h.1 u)‖ ^ 2)
      fun _ => rfl, Fintype.sum_prod_type_right]
    simp_rw [parseval2D]
    rw [← mul_sum, sum_comm]
    simp_rw [parseval2D]
    rw [← mul_sum, ← mul_assoc]
    norm_num
    rw [Fintype.sum_prod_type]
  rw [hpar4, ← mul_assoc]
  norm_num
  unfold Q
  have hfn : ∑ a : F4, ‖f a‖ ^ 2 = ∑ a : F4, weylPow ψ a * weylPow ψ (2 • a) :=
    sum_congr rfl fun a _ => by
      dsimp only [f]
      rw [norm_mul, mul_pow, norm_sq_H, norm_sq_H, mul_comm]
  rw [hfn]; ring

theorem qAnti_sum_sq_le_purity (ψ : F2 → ℂ) :
    ∑ g : F4, qAnti ψ g ^ 2 ≤ 25 * purity ψ := by
  rw [qAnti_sum_sq]
  linarith [Q_le_purity ψ]

end
end QuquintRealignment
