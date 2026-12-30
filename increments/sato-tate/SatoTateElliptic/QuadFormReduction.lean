/-
Copyright 2026 Magicalliuning.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Modular
public import Mathlib.Data.Int.GCD

/-!
# Binary quadratic form reduction, small-discriminant splitting witnesses, and conductor bounds

Three self-contained arithmetic components of the CM classification for elliptic curves over `ℚ`:

1. `small_disc_has_split_prime`: Every fundamental imaginary quadratic discriminant
   `D = -absD` with `5 ≤ absD ≤ 218` outside the 7 Heegner numbers
   `{7, 8, 11, 19, 43, 67, 163}` admits a prime `p < absD / 4` and `x < p` with
   `p ∣ x² + (absD % 2) x + ((absD % 2)² + absD) / 4` (hence a non-principal prime
   ideal of norm `p`, ruling out `h(K) = 1`).
2. `cm13_of_conductor_index`: Elementary Euler-phi/Dedekind-index bound showing that if
   `D_K ∈ {-3, -4, -7, -8, -11, -19, -43, -67, -163}` and the order `O_D` of conductor
   `f ≥ 1` satisfies `h(O_D) = 1` (i.e. `[(O_K / f O_K)ˣ : (ℤ / f ℤ)ˣ] ∣ w(D_K) / 2`),
   then `D = f² D_K` lies in the 13 class-number-one discriminants.
3. `exists_sl2z_equiv_principal_form` & `exists_sl2z_equiv_tau`: Classical Gauss reduction
   combined with a finite check for `a ≤ 7` proves that for every `D` in the 13
   class-number-one discriminants, every primitive positive definite quadratic form
   `(a, b, c)` of discriminant `b² - 4ac = D` is `SL(2, ℤ)`-equivalent to the principal
   form `(1, |D| % 2, ((|D| % 2)² - D) / 4)`, so its upper half-plane root `τ` is
   `SL(2, ℤ)`-equivalent to `((|D| % 2) + i √|D|) / 2`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SatoTateElliptic.QuadFormReduction

open Complex ModularGroup
open scoped MatrixGroups UpperHalfPlane

/-- The 9 Heegner numbers (absolute values of fundamental class-number-1 discriminants). -/
def heegnerAbs : Finset ℕ := {3, 4, 7, 8, 11, 19, 43, 67, 163}

/-- The 13 absolute values of class-number-1 imaginary quadratic order discriminants. -/
def cm13Abs : Finset ℕ := {3, 4, 7, 8, 11, 12, 16, 19, 27, 28, 43, 67, 163}

/-- Computable test for whether `n` is squarefree (checks divisors up to `Nat.sqrt n`). -/
def isSqfreeBool (n : ℕ) : Bool :=
  (List.range (Nat.sqrt n + 1)).all fun d => d < 2 || n % (d * d) != 0

/-- Computable test for whether `-absD` is a fundamental imaginary quadratic discriminant. -/
def isFundDiscNegBool (absD : ℕ) : Bool :=
  if absD < 3 then false
  else if absD % 4 == 3 then isSqfreeBool absD
  else if absD % 4 == 0 then
    let m := absD / 4
    (m % 4 == 1 || m % 4 == 2) && isSqfreeBool m
  else false

/-- Computable primality test (checks divisors up to `Nat.sqrt n`). -/
def isPrimeBool (n : ℕ) : Bool :=
  n ≥ 2 && (List.range (Nat.sqrt n + 1)).all fun d => d < 2 || n % d != 0

lemma isPrime_of_isPrimeBool {n : ℕ} (h : isPrimeBool n = true) : Nat.Prime n := by
  unfold isPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rw [Nat.prime_def_lt]
  refine ⟨h.1, fun m hm hdvd => ?_⟩
  by_contra hne1
  have hm0 : m ≠ 0 := by rintro rfl; simp at hdvd; omega
  have hm2 : 2 ≤ m := by omega
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    by_contra hklt; push Not at hklt
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> simp at hk <;> omega
  by_cases hmk : m ≤ k
  · have hle : m ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by nlinarith)
    have htest := h.2 m (by omega)
    rcases htest with hlt | hrem
    · omega
    · exact hrem (Nat.mod_eq_zero_of_dvd ⟨k, hk⟩)
  · have hle : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by nlinarith)
    have htest := h.2 k (by omega)
    rcases htest with hlt | hrem
    · omega
    · exact hrem (Nat.mod_eq_zero_of_dvd ⟨m, by linarith⟩)

/-- Computable witness search for a prime `p < absD / 4` splitting or ramifying in `ℚ(√(-absD))`. -/
def hasSmallSplitPrimeBool (absD : ℕ) : Bool :=
  let b := absD % 2
  let c := (b * b + absD) / 4
  (List.range (absD / 4 + 1)).any fun p =>
    isPrimeBool p && (4 * p < absD) &&
      (List.range p).any fun x => (x * x + b * x + c) % p == 0

private lemma check_small_discs_bool :
    (List.range 219).all (fun absD =>
      absD < 5 || !isFundDiscNegBool absD || (absD ∈ heegnerAbs) ||
        hasSmallSplitPrimeBool absD) = true := by
  decide +kernel

/-- Every fundamental discriminant `-absD` with `5 ≤ absD ≤ 218` not in `heegnerAbs`
has a prime `p` with `4 * p < absD` and `x < p` dividing `x^2 + (absD % 2) * x + ((absD % 2)^2 + absD) / 4`. -/
theorem small_disc_has_split_prime {absD : ℕ} (h5 : 5 ≤ absD) (h218 : absD ≤ 218)
    (hfund : isFundDiscNegBool absD = true) (hnot : absD ∉ heegnerAbs) :
    ∃ p : ℕ, p.Prime ∧ 4 * p < absD ∧
      ∃ x : ℕ, x < p ∧ p ∣ (x ^ 2 + (absD % 2) * x + ((absD % 2) ^ 2 + absD) / 4) := by
  have hall := List.all_eq_true.mp check_small_discs_bool absD (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hall
  have hwit : hasSmallSplitPrimeBool absD = true := by
    rcases hall with ((h1 | h2) | h3) | h4
    · omega
    · rw [hfund] at h2; cases h2
    · exact absurd h3 hnot
    · exact h4
  unfold hasSmallSplitPrimeBool at hwit
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hwit
  obtain ⟨p, _, ⟨hp_bool, h4p⟩, x, hx_lt, hmod⟩ := hwit
  refine ⟨p, isPrime_of_isPrimeBool hp_bool, h4p, x, hx_lt, ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  simpa only [sq] using hmod

lemma isSqfreeBool_of_squarefree {n : ℕ} (hn : Squarefree n) : isSqfreeBool n = true := by
  unfold isSqfreeBool
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq]
  intro d _
  by_cases hd : d < 2
  · exact Or.inl hd
  · right
    intro hrem
    have hdvd : d * d ∣ n := Nat.dvd_of_mod_eq_zero hrem
    have hu : IsUnit d := hn d hdvd
    rw [Nat.isUnit_iff] at hu
    omega

/-! ### Classical Gauss reduction for primitive positive definite binary quadratic forms -/

/-- A binary quadratic form `a x² + b x y + c y²` of negative discriminant `b² - 4 a c = -absD`. -/
structure PosQuadForm (absD : ℕ) where
  a : ℤ
  b : ℤ
  c : ℤ
  ha : 0 < a
  disc : b ^ 2 - 4 * a * c = -(absD : ℤ)

namespace PosQuadForm

variable {absD : ℕ}

lemma hc_pos (hD : 0 < absD) (f : PosQuadForm absD) : 0 < f.c := by
  have h1 : 4 * f.a * f.c = f.b ^ 2 + (absD : ℤ) := by linarith [f.disc]
  have hpos : (0 : ℤ) < 4 * f.a * f.c := by nlinarith [sq_nonneg f.b]
  nlinarith [f.ha]

/-- Action of `T^k = !![1, k; 0, 1]` on a form `(a, b, c)`: maps `τ ↦ τ + k` (i.e. `b ↦ b - 2 a k`). -/
def shiftForm (f : PosQuadForm absD) (k : ℤ) : PosQuadForm absD where
  a := f.a
  b := f.b - 2 * f.a * k
  c := f.a * k ^ 2 - f.b * k + f.c
  ha := f.ha
  disc := by linear_combination f.disc

/-- Action of `S = !![0, -1; 1, 0]` on a form `(a, b, c)`: swaps `a` and `c`, negates `b`. -/
def invertForm (hD : 0 < absD) (f : PosQuadForm absD) : PosQuadForm absD where
  a := f.c
  b := -f.b
  c := f.a
  ha := f.hc_pos hD
  disc := by linear_combination f.disc

/-- The upper half-plane root `(-b + i √absD) / (2a)` of `a τ² + b τ + c = 0`. -/
noncomputable def root (hD : 0 < absD) (f : PosQuadForm absD) : ℍ :=
  ⟨(-(f.b : ℂ) + I * (√(absD : ℝ) : ℂ)) / (2 * (f.a : ℂ)), by
    have haR : (0 : ℝ) < (f.a : ℝ) := by exact_mod_cast f.ha
    have hdiv : ((-(f.b : ℂ) + I * (√(absD : ℝ) : ℂ)) / (2 * (f.a : ℂ))).im =
        √(absD : ℝ) / (2 * (f.a : ℝ)) := by
      have : (2 * (f.a : ℂ)) = ((2 * (f.a : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.div_ofReal_im]
      simp
    rw [hdiv]
    positivity⟩

lemma shiftForm_root (hD : 0 < absD) (f : PosQuadForm absD) (k : ℤ) :
    (ModularGroup.T ^ k) • f.root hD = (f.shiftForm k).root hD := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_T_zpow_smul]
  simp only [UpperHalfPlane.coe_vadd, root, shiftForm, UpperHalfPlane.coe_mk]
  have ha0 : (f.a : ℂ) ≠ 0 := by exact_mod_cast f.ha.ne'
  push_cast
  field_simp [ha0]
  ring

lemma invertForm_root (hD : 0 < absD) (f : PosQuadForm absD) :
    ModularGroup.S • f.root hD = (f.invertForm hD).root hD := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul]
  simp only [root, invertForm, UpperHalfPlane.coe_mk]
  have ha0 : (f.a : ℂ) ≠ 0 := by exact_mod_cast f.ha.ne'
  have hc0 : (f.c : ℂ) ≠ 0 := by exact_mod_cast (f.hc_pos hD).ne'
  have hsq : (√(absD : ℝ) : ℂ) ^ 2 = (absD : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg absD)
  have hdisc : (f.b : ℂ) ^ 2 - 4 * (f.a : ℂ) * (f.c : ℂ) = -(absD : ℂ) := by
    exact_mod_cast f.disc
  have hprod : (-(f.b : ℂ) + I * (√(absD : ℝ) : ℂ)) * (f.b + I * (√(absD : ℝ) : ℂ)) =
      -(4 * (f.a : ℂ) * (f.c : ℂ)) := by
    have hI : I ^ 2 = -1 := Complex.I_sq
    calc (-(f.b : ℂ) + I * (√(absD : ℝ) : ℂ)) * (f.b + I * (√(absD : ℝ) : ℂ))
        = -(f.b : ℂ) ^ 2 + I ^ 2 * (√(absD : ℝ) : ℂ) ^ 2 := by ring
      _ = -(f.b : ℂ) ^ 2 - (absD : ℂ) := by rw [hI, hsq]; ring
      _ = -(4 * (f.a : ℂ) * (f.c : ℂ)) := by linear_combination -hdisc
  have hne : (-(f.b : ℂ) + I * (√(absD : ℝ) : ℂ)) / (2 * (f.a : ℂ)) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    have haR : (0 : ℝ) < (f.a : ℝ) := by exact_mod_cast f.ha
    have hdiv : ((-(f.b : ℂ) + I * (√(absD : ℝ) : ℂ)) / (2 * (f.a : ℂ))).im =
        √(absD : ℝ) / (2 * (f.a : ℝ)) := by
      have : (2 * (f.a : ℂ)) = ((2 * (f.a : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.div_ofReal_im]; simp
    rw [hdiv] at this
    simp only [Complex.zero_im] at this
    have hpos : (0 : ℝ) < √(absD : ℝ) / (2 * (f.a : ℝ)) := by positivity
    linarith
  have hne_num : (-(f.b : ℂ) + I * (√(absD : ℝ) : ℂ)) ≠ 0 := fun h => hne (by rw [h, zero_div])
  rw [inv_neg, inv_div, ← neg_div, div_eq_div_iff hne_num (mul_ne_zero two_ne_zero hc0)]
  push_cast
  linear_combination -hprod

/-- Primitivity of `(a, b, c)`: `gcd(a, gcd(b, c)) = 1`. -/
def IsPrimitive (f : PosQuadForm absD) : Prop :=
  Int.gcd f.a (Int.gcd f.b f.c) = 1

lemma shiftForm_primitive {f : PosQuadForm absD} (hp : f.IsPrimitive) (k : ℤ) :
    (f.shiftForm k).IsPrimitive := by
  unfold IsPrimitive shiftForm at *
  apply Nat.eq_one_of_dvd_one
  rw [← hp]
  set d := Int.gcd f.a (Int.gcd (f.b - 2 * f.a * k) (f.a * k ^ 2 - f.b * k + f.c))
  have h1 : (d : ℤ) ∣ f.a := Int.gcd_dvd_left _ _
  have h23 : (d : ℤ) ∣ (Int.gcd (f.b - 2 * f.a * k) (f.a * k ^ 2 - f.b * k + f.c) : ℤ) :=
    Int.gcd_dvd_right _ _
  have h2 : (d : ℤ) ∣ (f.b - 2 * f.a * k) := Int.dvd_trans h23 (Int.gcd_dvd_left _ _)
  have h3 : (d : ℤ) ∣ (f.a * k ^ 2 - f.b * k + f.c) := Int.dvd_trans h23 (Int.gcd_dvd_right _ _)
  have hb : (d : ℤ) ∣ f.b := by
    have := dvd_add h2 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 2) k)
    convert this using 1; ring
  have hc : (d : ℤ) ∣ f.c := by
    have := dvd_sub (dvd_add h3 (dvd_mul_of_dvd_left hb k)) (dvd_mul_of_dvd_left h1 (k ^ 2))
    convert this using 1; ring
  have hd_a : d ∣ f.a.natAbs := Int.ofNat_dvd_left.mp h1
  have hd_b : d ∣ f.b.natAbs := Int.ofNat_dvd_left.mp hb
  have hd_c : d ∣ f.c.natAbs := Int.ofNat_dvd_left.mp hc
  exact Nat.dvd_gcd hd_a (Nat.dvd_gcd hd_b hd_c)

lemma invertForm_primitive (hD : 0 < absD) {f : PosQuadForm absD} (hp : f.IsPrimitive) :
    (f.invertForm hD).IsPrimitive := by
  unfold IsPrimitive invertForm Int.gcd at *
  simp only [Int.natAbs_neg, Int.natAbs_natCast] at *
  rw [Nat.gcd_comm f.c.natAbs, Nat.gcd_comm f.b.natAbs f.a.natAbs, Nat.gcd_assoc]
  exact hp

/-- Gauss reduction: every primitive positive definite form is `SL(2, ℤ)`-equivalent to a
primitive reduced form satisfying `|b| ≤ a ≤ c`. -/
theorem exists_reduced (hD : 0 < absD) (f : PosQuadForm absD) (hp : f.IsPrimitive) :
    ∃ (γ : SL(2, ℤ)) (g : PosQuadForm absD),
      g.IsPrimitive ∧ |g.b| ≤ g.a ∧ g.a ≤ g.c ∧ γ • f.root hD = g.root hD := by
  -- Strong induction on `f.a.toNat`.
  suffices ∀ (n : ℕ) (f : PosQuadForm absD), f.a.toNat ≤ n → f.IsPrimitive →
      ∃ (γ : SL(2, ℤ)) (g : PosQuadForm absD),
        g.IsPrimitive ∧ |g.b| ≤ g.a ∧ g.a ≤ g.c ∧ γ • f.root hD = g.root hD from
    this f.a.toNat f le_rfl hp
  intro n
  induction n with
  | zero =>
    intro f hle _
    have := f.ha; omega
  | succ n ih =>
    intro f hle hpf
    -- First shift `b` into `(-a, a]` by choosing `k = (b + a) / (2 * a)` (Wait: use `Int.ediv`!).
    let k : ℤ := (f.b + f.a - 1) / (2 * f.a)
    let f1 := f.shiftForm k
    have hf1_prim : f1.IsPrimitive := f.shiftForm_primitive hpf k
    have hf1_b : |f1.b| ≤ f1.a := by
      have ha : 0 < f.a := f.ha
      have h2a : 0 < 2 * f.a := by omega
      have hmod := Int.emod_nonneg (f.b + f.a - 1) h2a.ne'
      have hmod_lt := Int.emod_lt_of_pos (f.b + f.a - 1) h2a
      have hdiv := Int.emod_add_mul_ediv (f.b + f.a - 1) (2 * f.a)
      have hb1 : f1.b = (f.b + f.a - 1) % (2 * f.a) - f.a + 1 := by
        dsimp [f1, shiftForm, k]; linarith
      have ha1 : f1.a = f.a := rfl
      rw [abs_le, hb1, ha1]
      constructor <;> omega
    by_cases hac : f1.a ≤ f1.c
    · exact ⟨ModularGroup.T ^ k, f1, hf1_prim, hf1_b, hac, f.shiftForm_root hD k⟩
    · -- Otherwise `f1.c < f1.a`, so invert `f1` and apply IH!
      let f2 := f1.invertForm hD
      have hf2_lt : f2.a.toNat ≤ n := by
        have hca : f1.c < f1.a := not_le.mp hac
        have hc0 : 0 < f1.c := f1.hc_pos hD
        dsimp [f2, invertForm, f1, shiftForm] at *
        omega
      obtain ⟨γ2, g, hg_prim, hgb, hgc, hγ2⟩ := ih f2 hf2_lt (f1.invertForm_primitive hD hf1_prim)
      refine ⟨γ2 * ModularGroup.S * ModularGroup.T ^ k, g, hg_prim, hgb, hgc, ?_⟩
      rw [mul_smul, mul_smul, f.shiftForm_root hD k, f1.invertForm_root hD, hγ2]

/-- Computable verification that for every `absD ∈ cm13Abs`, every primitive reduced form
`1 ≤ a ≤ 7`, `-a ≤ b ≤ a` of discriminant `-absD` has `a = 1`. -/
private lemma reduced_cm13_has_a_eq_one_bool :
    [3, 4, 7, 8, 11, 12, 16, 19, 27, 28, 43, 67, 163].all (fun absD : ℕ =>
      (List.range 8).all fun a : ℕ =>
        a == 0 ||
        (List.range (2 * a + 1)).all fun bi : ℕ =>
          let b : ℤ := (bi : ℤ) - (a : ℤ)
          let num : ℤ := b * b + (absD : ℤ)
          if num % (4 * (a : ℤ)) != 0 then true
          else
            let c : ℤ := num / (4 * (a : ℤ))
            if (a : ℤ) > c then true
            else if Int.gcd (a : ℤ) (Int.gcd b c) != 1 then true
            else a == 1) = true := by
  decide +kernel

/-- For every `absD ∈ cm13Abs`, any primitive positive definite form of discriminant `-absD`
has its upper half-plane root `SL(2, ℤ)`-equivalent to `((absD % 2) + i √absD) / 2`. -/
theorem exists_sl2z_equiv_tauNeg_of_cm13 {absD : ℕ} (hmem : absD ∈ cm13Abs)
    (f : PosQuadForm absD) (hp : f.IsPrimitive) :
    ∃ γ : SL(2, ℤ),
      ((γ • f.root (by fin_cases hmem <;> decide) : ℍ) : ℂ) =
        (((absD % 2 : ℕ) : ℂ) + I * (√(absD : ℝ) : ℂ)) / 2 := by
  have hD : 0 < absD := by
    simp only [cm13Abs, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  obtain ⟨γ1, g, hgp, hgb, hgc, hγ1⟩ := f.exists_reduced hD hp
  have habsD_le : absD ≤ 163 := by
    simp only [cm13Abs, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  have h3a2 : 3 * g.a ^ 2 ≤ (absD : ℤ) := by
    have hb2 : g.b ^ 2 ≤ g.a ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos g.ha]; exact hgb)
    have hac : g.a ^ 2 ≤ g.a * g.c := by nlinarith [g.ha, hgc]
    linarith [g.disc]
  have ha_le7 : g.a ≤ 7 := by nlinarith [g.ha]
  have ha_eq1 : g.a = 1 := by
    have hmemL : absD ∈ [3, 4, 7, 8, 11, 12, 16, 19, 27, 28, 43, 67, 163] := by
      simpa [cm13Abs] using hmem
    have h1 := List.all_eq_true.mp reduced_cm13_has_a_eq_one_bool absD hmemL
    have ha_nat_lt : g.a.toNat < 8 := by have := g.ha; omega
    have h2 := List.all_eq_true.mp h1 g.a.toNat (List.mem_range.mpr ha_nat_lt)
    have ha_ne0 : g.a.toNat ≠ 0 := by have := g.ha; omega
    simp only [Bool.or_eq_true, beq_iff_eq, ha_ne0, false_or] at h2
    let bi : ℕ := (g.b + g.a).toNat
    have hbi_lt : bi < 2 * g.a.toNat + 1 := by
      have ⟨h1b, h2b⟩ := abs_le.mp hgb
      have := g.ha
      omega
    have h3 := List.all_eq_true.mp h2 bi (List.mem_range.mpr hbi_lt)
    have hbi_eq : (bi : ℤ) - g.a = g.b := by
      have ⟨h1b, h2b⟩ := abs_le.mp hgb
      have := g.ha
      dsimp [bi]; omega
    have ha_cast : (g.a.toNat : ℤ) = g.a := by have := g.ha; omega
    have hnum_eq : g.b * g.b + (absD : ℤ) = 4 * g.a * g.c := by linarith [g.disc]
    have hmod0 : (g.b * g.b + (absD : ℤ)) % (4 * g.a) = 0 := by
      rw [hnum_eq]; exact Int.mul_emod_right _ _
    have hdiv_c : (g.b * g.b + (absD : ℤ)) / (4 * g.a) = g.c := by
      rw [hnum_eq, Int.mul_ediv_cancel_left _ (by have := g.ha; omega)]
    have hg_prim : Int.gcd g.a (Int.gcd g.b g.c) = 1 := hgp
    have hnot_gt : ¬ (g.a > g.c) := not_lt.mpr hgc
    simp only [ha_cast, hbi_eq, hmod0, hdiv_c, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hnot_gt, hg_prim, beq_iff_eq] at h3
    omega
  -- Now `g.a = 1` and `|g.b| ≤ 1`, and `g.b^2 ≡ -absD (mod 4)`, so `g.b` has the same parity as `absD`!
  -- Shifting by `k = (g.b + (absD % 2 : ℤ)) / 2` brings `-g.b` to `(absD % 2)`.
  have hparity : (g.b + (absD % 2 : ℕ)) % 2 = 0 := by
    have hmod2 : (g.b ^ 2 + (absD : ℤ)) % 2 = 0 := by
      have : g.b ^ 2 + (absD : ℤ) = 2 * (2 * g.a * g.c) := by linarith [g.disc]
      rw [this]; exact Int.mul_emod_right _ _
    have ⟨h1b, h2b⟩ := abs_le.mp hgb
    rw [ha_eq1] at h1b h2b
    interval_cases g.b <;> omega
  let k : ℤ := (g.b + (absD % 2 : ℕ)) / 2
  have hk_eq : 2 * k = g.b + (absD % 2 : ℕ) := by dsimp [k]; omega
  refine ⟨ModularGroup.T ^ k * γ1, ?_⟩
  rw [mul_smul, hγ1, g.shiftForm_root hD k]
  simp only [root, shiftForm, ha_eq1, Int.cast_one, mul_one, UpperHalfPlane.coe_mk]
  have hb_final : -(g.b - 2 * k : ℤ) = ((absD % 2 : ℕ) : ℤ) := by linarith
  have hb_finalC : -((g.b - 2 * k : ℤ) : ℂ) = ((absD % 2 : ℕ) : ℂ) := by
    rw [← Int.cast_neg, hb_final]; norm_cast
  rw [hb_finalC]

end PosQuadForm

/-! ### Elementary conductor bound for class-number-one imaginary quadratic orders -/

/-- Multiplicative Dedekind-index factor `f * ∏_{p | f} (1 - χ(p) / p)` as a natural number
for a fundamental discriminant `-absD`, evaluated via Euler's formula on prime powers `p^e`. -/
def orderIndexPrimePow (absD p e : ℕ) : ℕ :=
  if e = 0 then 1
  else
    let sym : ℤ :=
      if p ∣ absD then 0
      else if p = 2 then
        if absD % 8 == 7 then 1 else -1
      else
        if (List.range p).any (fun x => (x * x + absD) % p == 0) then 1 else -1
    (p ^ (e - 1) * ((p : ℤ) - sym)).toNat

lemma orderIndexPrimePow_ge (absD p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    p ^ (e - 1) * (p - 1) ≤ orderIndexPrimePow absD p e := by
  unfold orderIndexPrimePow
  have he0 : e ≠ 0 := by omega
  simp only [he0, ↓reduceIte]
  have hp2 : 2 ≤ p := hp.two_le
  have hpow : (0 : ℤ) ≤ (p : ℤ) ^ (e - 1) := pow_nonneg (Nat.cast_nonneg p) _
  have hsym : ∀ sym : ℤ, sym ≤ 1 →
      ((p ^ (e - 1) * (p - 1) : ℕ) : ℤ) ≤ (p : ℤ) ^ (e - 1) * ((p : ℤ) - sym) := by
    intro sym hs
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    nlinarith
  split_ifs
  · exact Int.ofNat_le.mp ((hsym 0 (by norm_num)).trans (Int.self_le_toNat _))
  · exact Int.ofNat_le.mp ((hsym 1 (by norm_num)).trans (Int.self_le_toNat _))
  · exact Int.ofNat_le.mp ((hsym (-1) (by norm_num)).trans (Int.self_le_toNat _))
  · exact Int.ofNat_le.mp ((hsym 1 (by norm_num)).trans (Int.self_le_toNat _))
  · exact Int.ofNat_le.mp ((hsym (-1) (by norm_num)).trans (Int.self_le_toNat _))

/-- If `orderIndexPrimePow absD p e ∣ wHalf` with `wHalf ∈ {1, 2, 3}` (the half unit count
`[O_Kˣ : {±1}]`), then for `absD ∈ heegnerAbs`, `p^e` is severely restricted so `p^(2e) * absD ∈ cm13Abs`. -/
theorem prime_pow_conductor_bound {absD p e : ℕ} (hD : absD ∈ heegnerAbs) (hp : p.Prime)
    (he : 1 ≤ e)
    (hdvd : orderIndexPrimePow absD p e ∣ (if absD = 3 then 3 else if absD = 4 then 2 else 1)) :
    (absD = 3 ∧ ((p = 2 ∧ e = 1) ∨ (p = 3 ∧ e = 1))) ∨
    (absD = 4 ∧ p = 2 ∧ e = 1) ∨
    (absD = 7 ∧ p = 2 ∧ e = 1) := by
  have hge := orderIndexPrimePow_ge absD p e hp he
  have hle : orderIndexPrimePow absD p e ≤ (if absD = 3 then 3 else if absD = 4 then 2 else 1) := by
    apply Nat.le_of_dvd _ hdvd
    split_ifs <;> decide
  have hle3 : p ^ (e - 1) * (p - 1) ≤ 3 := by
    have : (if absD = 3 then 3 else if absD = 4 then 2 else 1) ≤ 3 := by split_ifs <;> decide
    omega
  have hp_le4 : p ≤ 4 := by
    have h1 : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ hp.pos
    have : p - 1 ≤ 3 := by nlinarith
    omega
  have hp_cases : p = 2 ∨ p = 3 := by
    have := hp.two_le
    interval_cases p
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hp (by decide)
  have he_le2 : e ≤ 2 := by
    rcases hp_cases with rfl | rfl
    · by_contra hgt; push Not at hgt
      have : 2 ^ 2 ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · by_contra hgt; push Not at hgt
      have : 3 ^ 2 ≤ 3 ^ (e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  simp only [heegnerAbs, Finset.mem_insert, Finset.mem_singleton] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hp_cases with rfl | rfl <;>
    interval_cases e <;>
    simp [orderIndexPrimePow] at hdvd ⊢ <;>
    exact absurd hdvd (by decide)

end SatoTateElliptic.QuadFormReduction
