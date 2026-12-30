/-
Copyright 2026 Magicalliuning.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Prime extraction directly from primitive character sums

Restrict the sums to primes *before* applying orthogonality. Every prime
dividing q is at most φ(q)+1. A weight vanishing up to that point therefore
makes primitive induction exact on the prime terms. The cost of dropping
all other terms is at most ψ(X)-θ(X), once for each character. No estimate
for the imprimitive Euler factors is needed.
-/

@[expose] public section

open ArithmeticFunction DirichletCharacter Finset
open scoped Classical

namespace GRHLeastPrimeAP
noncomputable section

variable {q X : ℕ} [NeZero q]

/-- The sum at the inducing character, with the ambient modulus used only
to index the character. The interval is open at both ends. -/
def primitiveMoment (X : ℕ) (w : ℕ → ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Ioo 0 X, χ.primitiveCharacter n * (Λ n : ℂ) * (w n : ℂ)

/-- Restriction of the ambient character sum to prime arguments. -/
def primeMoment (X : ℕ) (w : ℕ → ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ (Ioo 0 X).filter Nat.Prime, χ n * (Λ n : ℂ) * (w n : ℂ)

/-- Every prime divisor of q is killed by this cutoff, even when φ(q) is small. -/
theorem prime_coprime_of_totient_lt {p : ℕ} (hp : p.Prime) (h : q.totient + 1 < p) :
    p.Coprime q := by
  refine hp.coprime_iff_not_dvd.mpr fun hd => ?_
  have ht := Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos q)) (Nat.totient_dvd_of_dvd hd)
  rw [Nat.totient_prime hp] at ht
  omega

theorem primeMoment_primitive_eq (X : ℕ) (w : ℕ → ℝ)
    (hcut : ∀ p : ℕ, p.Prime → p ≤ q.totient + 1 → w p = 0)
    (χ : DirichletCharacter ℂ q) :
    primeMoment X w χ.primitiveCharacter = primeMoment X w χ := by
  refine sum_congr rfl fun p hp => ?_
  have hprime := (mem_filter.mp hp).2
  rcases le_or_gt p (q.totient + 1) with h | h
  · simp [hcut p hprime h]
  have hh := χ.primitiveCharacter_apply_of_isCoprime
    (Nat.isCoprime_iff_coprime.mpr (prime_coprime_of_totient_lt hprime h))
  push_cast at hh
  rw [hh]

theorem primitiveMoment_sub_primeMoment_le (X : ℕ) (w : ℕ → ℝ)
    (hcut : ∀ p : ℕ, p.Prime → p ≤ q.totient + 1 → w p = 0)
    (hw : ∀ n ∈ Ioo 0 X, |w n| ≤ 1) (χ : DirichletCharacter ℂ q) :
    ‖primitiveMoment X w χ - primeMoment X w χ‖ ≤
      Chebyshev.psi X - Chebyshev.theta X := by
  rw [← primeMoment_primitive_eq X w hcut χ, primitiveMoment, primeMoment,
    ← sum_filter_add_sum_filter_not (Ioo 0 X) Nat.Prime
      (fun n => χ.primitiveCharacter n * (Λ n : ℂ) * (w n : ℂ)), add_sub_cancel_left,
    Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ n ∈ (Ioo 0 X).filter (fun n => ¬ n.Prime), (Λ n : ℝ)) ?_ ?_
  · refine sum_le_sum fun n hn => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    exact (mul_le_of_le_one_right (by positivity) (hw n (mem_filter.mp hn).1)).trans
      (mul_le_of_le_one_left vonMangoldt_nonneg (χ.primitiveCharacter.norm_le_one n))
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
    intro n hn
    simp only [mem_filter, mem_Ioo, mem_Ioc] at hn ⊢
    exact ⟨⟨hn.1.1, hn.1.2.le⟩, hn.2⟩

/-- Orthogonality with an arbitrary error budget. In particular the
principal character need not satisfy the same estimate as other characters. -/
theorem exists_prime_of_primeMoments {a : ℕ} (ha : a.Coprime q)
    (X : ℕ) (w : ℕ → ℝ) (M : ℂ)
    (h : ∑ χ : DirichletCharacter ℂ q, ‖primeMoment X w χ - (if χ = 1 then M else 0)‖ < ‖M‖) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ p < X ∧ w p ≠ 0 := by
  classical
  by_contra hn
  have hu := (ZMod.isUnit_iff_coprime a q).mpr ha
  let c : DirichletCharacter ℂ q → ℂ := fun χ => χ (a : ZMod q)⁻¹
  have hz : ∑ χ : DirichletCharacter ℂ q, c χ * primeMoment X w χ = 0 := by
    simp only [primeMoment, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun n hn' => ?_
    obtain ⟨hnX, hpn⟩ := mem_filter.mp hn'
    by_cases hw : w n = 0
    · simp [hw]
    have hne : (a : ZMod q) ≠ (n : ZMod q) := by
      intro he
      exact hn ⟨n, hpn, (ZMod.natCast_eq_natCast_iff n a q).mp he.symm, (mem_Ioo.mp hnX).2, hw⟩
    simp only [c, ← mul_assoc, ← sum_mul, sum_char_inv_mul_char_eq ℂ hu, ite_eq_right hne, zero_mul]
  have hm : ∑ χ : DirichletCharacter ℂ q, c χ * (if χ = 1 then M else 0) = M := by
    have ho : c 1 = 1 := MulChar.one_apply
      (isUnit_of_dvd_one ⟨(a : ZMod q), (ZMod.inv_mul_of_unit _ hu).symm⟩)
    simp [mul_ite, ho]
  have hle : ‖∑ χ : DirichletCharacter ℂ q,
        c χ * (primeMoment X w χ - (if χ = 1 then M else 0))‖ < ‖M‖ := by
    refine lt_of_le_of_lt ((norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)) h
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  simp only [mul_sub, sum_sub_distrib, hz, hm, zero_sub, norm_neg, lt_self_iff_false] at hle

/-- A uniform estimate on the primitive moments suffices in every reduced class. -/
theorem exists_prime_of_primitiveMoments {a : ℕ} (ha : a.Coprime q)
    (hX : 1 ≤ X) (w : ℕ → ℝ) (M : ℂ) (E : ℝ)
    (hcut : ∀ p : ℕ, p.Prime → p ≤ q.totient + 1 → w p = 0)
    (hw : ∀ n ∈ Ioo 0 X, |w n| ≤ 1)
    (hm : ∀ χ : DirichletCharacter ℂ q,
      ‖primitiveMoment X w χ - (if χ = 1 then M else 0)‖ ≤ E)
    (hgap : (q.totient : ℝ) * (2 * Real.sqrt X * Real.log X + E) < ‖M‖) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ p < X ∧ w p ≠ 0 := by
  classical
  refine exists_prime_of_primeMoments ha X w M ?_
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]
  have hb := Chebyshev.psi_sub_theta_le (x := X) (by exact_mod_cast hX)
  refine lt_of_le_of_lt (b := ∑ _χ : DirichletCharacter ℂ q,
      (2 * Real.sqrt X * Real.log X + E)) (sum_le_sum fun χ _ => ?_) ?_
  · have ht := dist_triangle (primeMoment X w χ) (primitiveMoment X w χ)
        (if χ = 1 then M else 0)
    rw [dist_comm (primeMoment X w χ) (primitiveMoment X w χ)] at ht
    simp only [dist_eq_norm] at ht
    exact ht.trans (add_le_add ((primitiveMoment_sub_primeMoment_le X w hcut hw χ).trans hb) (hm χ))
  · simpa only [sum_const, card_univ, hcard, nsmul_eq_mul] using hgap

end
end GRHLeastPrimeAP

-- Explicit scale
namespace GRHLeastPrimeAP

/-- At this scale the prime-power contribution and primitive error
together are strictly below the main term per reduced class. -/
theorem exists_moment_scale (q : ℕ) (hq : 2 ≤ q) :
    ∃ m : ℕ, q.totient + 1 ≤ m ∧
      ((16 * m : ℕ) : ℝ) ≤ 57648 * ((q.totient : ℝ) * Real.log q) ^ 2 ∧
      (q.totient : ℝ) * (2 * Real.sqrt ((16 * m : ℕ) : ℝ) * Real.log ((16 * m : ℕ) : ℝ)
        + ((24 * Real.log q + 144) * Real.sqrt m + 27)) < 7 * (m : ℝ) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have ht : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have ht0 : (0 : ℝ) < q.totient := by linarith
  have hl : 2/3 < Real.log (q : ℝ) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (show (0 : ℝ) < 2 by norm_num) hq2]
  have hl0 : 0 < Real.log (q : ℝ) := by linarith
  let L := (q.totient : ℝ) * Real.log q
  have hL : 2/3 * (q.totient : ℝ) < L := by
    unfold L
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left hl ht0
  have hL' : 2/3 < L := by linarith
  have hL0 : 0 < L := by linarith
  let m := ⌈3600 * L ^ 2⌉₊
  have hm : 3600 * L ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm' : (m : ℝ) < 3600 * L ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hcut : q.totient + 1 ≤ m := by
    have h : (q.totient : ℝ) + 1 ≤ m := by nlinarith [sq_nonneg (L - 1)]
    exact_mod_cast h
  have hXm : ((16 * m : ℕ) : ℝ) = 16 * (m : ℝ) := by norm_cast
  have hX : ((16 * m : ℕ) : ℝ) ≤ 57648 * L ^ 2 := by
    rw [hXm]
    nlinarith
  refine ⟨m, hcut, hX, ?_⟩
  have hm0 : 0 < m := by omega
  have hXpos : (0 : ℝ) < (↑(16 * m : ℕ) : ℝ) := by rw [hXm]; positivity
  have hLq : L ≤ (q : ℝ) ^ 2 := by
    have htq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    rw [sq]
    exact mul_le_mul htq (Real.log_le_self hq0.le) hl0.le hq0.le
  have hXq : ((16 * m : ℕ) : ℝ) ≤ (q : ℝ) ^ 20 := by
    calc
      _ ≤ 57648 * L ^ 2 := hX
      _ ≤ (q : ℝ) ^ 16 * ((q : ℝ) ^ 2) ^ 2 := by
        apply mul_le_mul _ (pow_le_pow_left₀ hL0.le hLq 2) (sq_nonneg _) (by positivity)
        exact le_trans (by norm_num : (57648 : ℝ) ≤ 2 ^ 16)
          (pow_le_pow_left₀ (by norm_num) hq2 _)
      _ = (q : ℝ) ^ 20 := by ring
  have hlog : Real.log ((16 * m : ℕ) : ℝ) ≤ 20 * Real.log (q : ℝ) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hXpos hXq
  have hs : 60 * L ≤ Real.sqrt m := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
    linarith only [hm]
  have hs40 : 40 ≤ Real.sqrt m := by linarith
  have hs0 : 0 < Real.sqrt m := by linarith
  have hsX : Real.sqrt ((16 * m : ℕ) : ℝ) = 4 * Real.sqrt m := by
    rw [hXm, Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have he : 2 * Real.sqrt ((16 * m : ℕ) : ℝ) * Real.log ((16 * m : ℕ) : ℝ) +
      ((24 * Real.log q + 144) * Real.sqrt m + 27) < 420 * Real.sqrt m * Real.log q := by
    rw [hsX]
    linarith only [mul_le_mul_of_nonneg_left hlog hs0.le, mul_lt_mul_of_pos_left hl hs0, hs40]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left he ht0)
  have hmul := mul_le_mul_of_nonneg_right hs hs0.le
  unfold L at hmul
  linarith only [hmul, Real.mul_self_sqrt (Nat.cast_nonneg m)]

/-- A single family of primitive estimates, including conductor one, suffices.
No GRH or zero-distribution theorem is asserted here. -/
theorem exists_prime_modEq_of_primitive_estimate (w : ℕ → ℕ → ℝ)
    (hcut : ∀ m : ℕ, 1 ≤ m → ∀ n ≤ m, w m n = 0)
    (hw : ∀ m : ℕ, 1 ≤ m → ∀ n ∈ Ioo 0 (16 * m), |w m n| ≤ 1)
    (hest : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ m : ℕ, 1 ≤ m →
        ‖(∑ n ∈ Ioo 0 (16 * m), χ n * (Λ n : ℂ) * (w m n : ℂ)) -
          (if χ = 1 then 7 * (m : ℂ) else 0)‖ ≤
          (24 * Real.log d + 144) * Real.sqrt m + 27)
    (q a : ℕ) (hq : 2 ≤ q) (ha : a.Coprime q) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ q.totient + 1 < p ∧
      (p : ℝ) < 57648 * ((q.totient : ℝ) * Real.log q) ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨m, hmq, hX, hgap⟩ := exists_moment_scale q hq
  have hm : 1 ≤ m := by omega
  have he : ∀ χ : DirichletCharacter ℂ q,
      ‖primitiveMoment (16 * m) (w m) χ - (if χ = 1 then 7 * (m : ℂ) else 0)‖ ≤
        (24 * Real.log q + 144) * Real.sqrt m + 27 := by
    intro χ
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hp := hest χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive m hm
    have hi : χ.primitiveCharacter = 1 ↔ χ = 1 := by
      constructor
      · intro h
        exact χ.changeLevel_primitiveCharacter.symm.trans
          ((congrArg (changeLevel χ.conductor_dvd_level) h).trans (map_one _))
      · rintro rfl
        exact primitiveCharacter_one
    simp only [hi] at hp
    have hlog := Real.log_le_log
      (Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos χ.conductor))
      (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level))
    exact hp.trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) _)
  have hmain : ‖7 * (m : ℂ)‖ = 7 * (m : ℝ) := by
    rw [norm_mul]
    norm_num
  obtain ⟨p, hp, heq, hpX, hpw⟩ := exists_prime_of_primitiveMoments ha
    (X := 16 * m) (by omega) (w m) (7 * (m : ℂ)) _
    (fun n _ hn => hcut m hm n (hn.trans hmq)) (hw m hm) he (by rw [hmain]; exact hgap)
  have hmp : m < p := lt_of_not_ge fun h => hpw (hcut m hm p h)
  exact ⟨p, hp, heq, lt_of_le_of_lt hmq hmp, lt_of_lt_of_le (by exact_mod_cast hpX) hX⟩

end GRHLeastPrimeAP

#print axioms GRHLeastPrimeAP.prime_coprime_of_totient_lt
#print axioms GRHLeastPrimeAP.primeMoment_primitive_eq
#print axioms GRHLeastPrimeAP.primitiveMoment_sub_primeMoment_le
#print axioms GRHLeastPrimeAP.exists_prime_of_primeMoments
#print axioms GRHLeastPrimeAP.exists_prime_of_primitiveMoments
#print axioms GRHLeastPrimeAP.exists_moment_scale
#print axioms GRHLeastPrimeAP.exists_prime_modEq_of_primitive_estimate
