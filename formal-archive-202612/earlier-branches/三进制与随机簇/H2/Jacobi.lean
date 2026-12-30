import OMAReductions.R_oeis_a402459_R2

/- The geometric-sum obstruction for repeated ternary words.
   Uses the repeated-block reduction by YizhiJiao. -/

open Finset

private def repSum (x n : ℕ) : ℕ := ∑ i ∈ range n, x ^ i

private theorem rep_add (x m n : ℕ) :
    repSum x (m + n) = repSum x m + x ^ m * repSum x n := by
  simp [repSum, sum_range_add, pow_add, mul_sum]

private theorem rep_geom (x n : ℕ) (hx : 1 ≤ x) :
    repSum x n * (x - 1) + 1 = x ^ n := by
  simpa only [repSum, Nat.sub_add_cancel hx] using geom_sum_mul_add (x - 1) n

private theorem rep_mod (x n m : ℕ) :
    repSum x m ≡ repSum x (m % n) [MOD repSum x n] := by
  have h (q : ℕ) : repSum x n ∣ repSum x (n * q) := by
    induction q with
    | zero => simp [repSum]
    | succ q ih =>
      rw [Nat.mul_succ, rep_add]
      exact dvd_add ih (dvd_mul_left _ _)
  conv_lhs => rw [← Nat.mod_add_div m n, rep_add]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right (h (m / n)) _)

private theorem rep_one {x n : ℕ} (hx : x ≡ 1 [MOD n]) (k : ℕ) :
    repSum x k ≡ k [MOD n] := by
  simpa [repSum] using Nat.ModEq.sum (s := range k) (fun i _ => hx.pow i)

private theorem rep_four {x n : ℕ} (hx : x % 4 = 3) (hn : Odd n) :
    repSum x n % 4 = 1 := by
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => simp [repSum]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, rep_add]
    have h2 : repSum x 2 % 4 = 0 := by
      rw [repSum, geom_sum_two]
      omega
    rw [Nat.add_mod, Nat.mul_mod, h2, ih]
    simp

private theorem jac_rep_x (x : ℕ) {n : ℕ} (hn : 0 < n) :
    Int.gcd (x : ℤ) (repSum x n) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Int.gcd_natCast_natCast, repSum, geom_sum_succ, Nat.gcd_mul_left_add_right,
    Nat.gcd_one_right]

/-- If r is even, the factor -x^r has Jacobi symbol one modulo the odd sum. -/
private theorem rep_complement {x n r : ℕ} (h4 : repSum x n % 4 = 1)
    (hr : r < n) (heven : Even r) :
    jacobiSym (repSum x r) (repSum x n) = jacobiSym (repSum x (n - r)) (repSum x n) := by
  have hodd : Odd (repSum x n) := Nat.odd_iff.mpr (by omega)
  have hneg : (repSum x r : ℤ) ≡ (-1 : ℤ) * (x : ℤ) ^ r * repSum x (n - r)
      [ZMOD repSum x n] := by
    have he : repSum x r + x ^ r * repSum x (n - r) = repSum x n := by
      rw [← rep_add, Nat.add_sub_of_le hr.le]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-1, ?_⟩
    rw [Int.mul_assoc, ← Int.natCast_pow, ← Int.natCast_mul]
    omega
  have hpow : jacobiSym x (repSum x n) ^ r = 1 := by
    obtain ⟨k, hk⟩ := heven
    rw [hk, ← two_mul, pow_mul, jacobiSym.sq_one (jac_rep_x x (by omega : 0 < n)), one_pow]
  rw [jacobiSym.mod_left' hneg.eq]
  simp only [jacobiSym.mul_left, jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_one_mod_four h4,
    jacobiSym.pow_left, hpow, one_mul]

/-- Only the denominator index must be odd. After reducing m modulo n,
use r if odd and n - r otherwise, so reciprocity always has sign +1. -/
private theorem rep_jac {x : ℕ} (hx4 : x % 4 = 3)
    (n : ℕ) (hn : Odd n) (m : ℕ) (hc : m.Coprime n) :
    jacobiSym (repSum x m) (repSum x n) = 1 := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    have hn2 := Nat.odd_iff.mp hn
    have hn0 : 0 < n := by omega
    by_cases hn1 : n = 1
    · subst n
      simp [repSum]
    let r := m % n
    have hr : r < n := Nat.mod_lt _ hn0
    have hrn : r.Coprime n := by
      change Nat.gcd (m % n) n = 1
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hc
    have hr0 : 0 < r := by
      apply Nat.pos_of_ne_zero
      intro he
      rw [he, Nat.coprime_zero_left] at hrn
      contradiction
    have h4 := rep_four hx4 hn
    have hodd : Odd (repSum x n) := Nat.odd_iff.mpr (by omega)
    have sub (t : ℕ) (ht : t < n) (ho : Odd t) (htc : t.Coprime n) :
        jacobiSym (repSum x t) (repSum x n) = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four (rep_four hx4 ho) hodd]
      exact ih t ht ho n htc.symm
    have hmod : (repSum x m : ℤ) ≡ repSum x r [ZMOD repSum x n] :=
      Int.natCast_modEq_iff.mpr (rep_mod x n m)
    rw [jacobiSym.mod_left' hmod.eq]
    by_cases ho : Odd r
    · exact sub _ hr ho hrn
    rw [rep_complement h4 hr (Nat.not_odd_iff_even.mp ho)]
    have ht : Odd (n - r) := by
      rw [Nat.odd_iff] at ho ⊢
      omega
    exact sub (n - r) (by omega) ht ((Nat.coprime_self_sub_left hr.le).mpr hrn)

/-- Reduce the geometric sum modulo p and test it against a nonsquare. -/
private theorem odd_obstruction {x p z : ℕ} (hx : 1 < x) (hx4 : x % 4 = 3)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : repSum x p = p * z ^ 2) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hx1 : x ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hg := congrArg (fun t : ℕ => (t : ZMod p)) (rep_geom x p hx.le)
    rw [he] at hg
    simpa [ZMod.natCast_self, ZMod.pow_card] using hg.symm
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]
    exact hp2)
  have po := hp.odd_of_ne_two hp2
  let m := a.val
  have hma : (m : ZMod p) = a := ZMod.natCast_zmod_val a
  have hcop : m.Coprime p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have ha0 := hma.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h)
    exact ha ⟨0, by simp [ha0]⟩
  have hns : jacobiSym (repSum x m) p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (rep_one hx1 m), hma]
    exact ha
  have h := rep_jac hx4 p po m hcop
  have hz : z ≠ 0 := by
    intro h0
    have hpos := rep_four hx4 po
    simp [he, h0] at hpos
  rw [he, jacobiSym.mul_right' _ hp.ne_zero (pow_ne_zero 2 hz), hns,
    jacobiSym.pow_right] at h
  have hnonneg := Int.sq_nonneg (jacobiSym (repSum x m) z)
  omega
