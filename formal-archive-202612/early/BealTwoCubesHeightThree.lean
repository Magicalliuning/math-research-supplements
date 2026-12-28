import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Height of a primitive sum of two positive cubes when three divides the
base of the resulting perfect power. The exponent is an arbitrary natural. -/

namespace BealTwoCubesHeightThree

/-- `u² - uv + v²`, with subtraction last so it is exact in `ℕ` in either order. -/
def cubicFactor (u v : ℕ) : ℕ := u^2 + v^2 - u*v

private theorem factor_identities (u v : ℕ) :
    (u+v)^2 = cubicFactor u v + 3*(u*v) ∧
    (u+v)*cubicFactor u v = u^3 + v^3 ∧ (u+v)^2 ≤ 4*cubicFactor u v := by
  have amgm : 2*(u*v) ≤ u^2 + v^2 := by
    have h : 2*((u:ℤ)*v) ≤ (u:ℤ)^2 + (v:ℤ)^2 := by
      nlinarith only [sq_nonneg ((u:ℤ)-v)]
    exact_mod_cast h
  have restore : cubicFactor u v + u*v = u^2+v^2 :=
    Nat.sub_add_cancel (by omega)
  refine ⟨by nlinarith only [restore], ?_, by nlinarith only [amgm, restore]⟩
  nlinarith only [congrArg (fun x : ℕ => (u+v)*x) restore]

/-- Moving one factor of three from the quadratic factor to the linear
factor gives coprime factors of `cⁿ`, and therefore exact nth powers. -/
theorem decomposition {u v c n : ℕ} (hu : 0 < u) (hv : 0 < v) (cop : u.Coprime v)
    (h3 : 3 ∣ c) (eqn : u^3 + v^3 = c^n) :
    let L := u+v
    let F := cubicFactor u v
    L^2 = F+3*(u*v) ∧ 3 ∣ L ∧ F.factorization 3 = 1 ∧
    ∃ s t : ℕ, 3*L = s^n ∧ F/3 = t^n ∧ c = s*t ∧ 0 < t ∧
      t < s^2 ∧ (s^2)^n ≤ 108*t^n := by
  let L := u+v
  let F := cubicFactor u v
  obtain ⟨shape, prod, upper⟩ := factor_identities u v
  change L^2 = F + 3*(u*v) at shape
  change L^2 ≤ 4*F at upper
  have product : L*F = c^n := prod.trans eqn
  have lhsPos : 0 < u^3 := Nat.pow_pos hu
  have rhsPos : 0 < v^3 := Nat.pow_pos hv
  have hn : n ≠ 0 := by rintro rfl; simp only [pow_zero] at eqn; omega
  have fpos : 0 < F := by
    by_contra! hz
    have h : F = 0 := by omega
    rw [h, mul_zero, ← eqn] at product
    omega
  have prime : Nat.Prime 3 := by decide
  have powerDiv : 3 ∣ L*F := product ▸ h3.trans (dvd_pow_self c hn)
  have threeL : 3 ∣ L := by
    rcases prime.dvd_mul.mp powerDiv with h | h
    · exact h
    · exact prime.dvd_of_dvd_pow (shape ▸ dvd_add h (dvd_mul_right 3 (u*v)))
  have threeF : 3 ∣ F := (Nat.dvd_add_iff_left (dvd_mul_right 3 (u*v))).mpr
    (shape ▸ threeL.trans (dvd_pow_self L (by decide : 2 ≠ 0)))
  obtain ⟨w, hw⟩ := threeF
  have wpos : 0 < w := by omega
  have copUV : L.Coprime (u*v) :=
    (Nat.coprime_self_add_left.mpr cop.symm).mul_right (Nat.coprime_add_self_left.mpr cop)
  have threeFree : ¬ 3 ∣ w := by
    obtain ⟨q, hq⟩ := threeL
    have reduced : w + u*v = 3*q^2 := by
      rw [hq, hw] at shape
      nlinarith only [shape]
    intro dw
    exact (Nat.not_coprime_of_dvd_of_dvd prime.one_lt ⟨q, hq⟩ (by omega)) copUV
  have valuation : F.factorization 3 = 1 := by
    rw [hw, Nat.factorization_mul (by decide) wpos.ne', Finsupp.add_apply,
      prime.factorization_self, Nat.factorization_eq_zero_of_not_dvd threeFree, add_zero]
  have separated : (3*L).Coprime w := by
    apply Nat.coprime_of_dvd
    intro p hp hpL hpw
    have pl : p ∣ L := (hp.dvd_mul.mp hpL).elim (fun h => h.trans threeL) id
    have pf : p ∣ F := hw ▸ hpw.trans (dvd_mul_left w 3)
    have pm : p ∣ 3*(u*v) := (Nat.dvd_add_iff_right pf).mpr
      (shape ▸ pl.trans (dvd_pow_self L (by decide : 2 ≠ 0)))
    rcases hp.dvd_mul.mp pm with p3 | puv
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp prime).mp p3
      exact threeFree hpw
    · exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt pl puv) copUV
  have newProduct : (3*L)*w = c^n := by rw [← product, hw]; ring
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (α := ℕ)
    (show IsUnit (Nat.gcd (3*L) w) by rw [separated.gcd_eq_one]; exact isUnit_one) newProduct
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow (α := ℕ)
    (show IsUnit (Nat.gcd w (3*L)) by rw [separated.symm.gcd_eq_one]; exact isUnit_one)
    ((mul_comm w (3*L)).trans newProduct)
  have cst : c = s*t := by
    apply Nat.pow_left_injective hn
    change c^n = (s*t)^n
    rw [mul_pow, ← hs, ← ht, newProduct]
  have tpos : 0 < t := by
    by_contra! h
    have h0 : t = 0 := by omega
    rw [h0, zero_pow hn] at ht
    omega
  have square : (s^2)^n = (3*L)^2 := by
    rw [hs, ← pow_mul, ← pow_mul, Nat.mul_comm 2 n]
  refine ⟨shape, threeL, valuation, s, t, hs,
    (Nat.div_eq_of_eq_mul_right (by decide) hw).trans ht, cst, tpos, ?_, ?_⟩
  · apply (Nat.pow_lt_pow_iff_left hn).mp
    rw [square, ← ht]
    nlinarith only [shape, hw, wpos, Nat.zero_le (u*v)]
  · rw [square, ← ht]
    nlinarith only [upper, hw]

/-- The constant and linear terms of `(t+1)ⁿ` already give `n ≤ 107t`. -/
private theorem gap {s t n : ℕ} (ht : 0 < t) (hlt : t < s^2) (near : (s^2)^n ≤ 108*t^n) :
    n ≤ 107*t := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    have lower := pow_add_mul_le_add_pow (Nat.zero_le t) (Nat.zero_le (2*t+1)) (k+1)
    simp only [Nat.add_sub_cancel, Nat.cast_id, mul_one] at lower
    have upper := lower.trans ((Nat.pow_le_pow_left hlt (k+1)).trans near)
    rw [pow_succ t] at upper
    have cancel : (k+1)*t^k ≤ (107*t)*t^k := by nlinarith only [upper]
    exact Nat.le_of_mul_le_mul_right cancel (Nat.pow_pos ht)

/-- Exponent-height bound in the branch `3 ∣ c`. -/
theorem bound {u v c n : ℕ} (hu : 0 < u) (hv : 0 < v) (cop : u.Coprime v)
    (h3 : 3 ∣ c) (eqn : u^3 + v^3 = c^n) : n^3 < 107^3*c^2 := by
  obtain ⟨_, _, _, s, t, _, _, rfl, ht, lt, near⟩ := decomposition hu hv cop h3 eqn
  have hn := Nat.pow_le_pow_left (gap ht lt near) 3
  have strict := Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (n := 2) ht)
  nlinarith only [hn, strict]

end BealTwoCubesHeightThree
