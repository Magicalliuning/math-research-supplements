import ThabitOddCoefficientDivisor
import ThabitPrimePowerBudget
import Mathlib.Algebra.Order.Chebyshev

/-! Bounds for the exponent of a composite Thābit entry in terms of its actual
number of distinct prime factors and its loss in divisor-sum valuation. -/

namespace ThabitFactorCountLoss

open ArithmeticFunction
open ThabitPrimePowerBudget (total shift weight)

/-- Sum the local quadratic estimates before cancelling the total width.
The estimate also applies to an empty set or to zero total width. -/
theorem exponent_of_sums {ι : Type*} (s : Finset ι) (t L : ι → ℕ) {e D : ℕ}
    (quadratic : ∀ p ∈ s, t p ^ 2 ≤ 2 * L p * e + (2 * L p + 12) * t p)
    (near : e ≤ (∑ p ∈ s, t p) + D) :
    e ≤ s.card * (6 * (∑ p ∈ s, L p) + 12) + 2 * D := by
  let T := ∑ p ∈ s, t p
  change e ≤ T + D at near
  by_cases small : T ≤ D
  · omega
  have positive : 0 < T := by omega
  have eBound : e ≤ 2 * T := by omega
  have squares : (∑ p ∈ s, t p ^ 2) ≤ (6 * (∑ p ∈ s, L p) + 12) * T := calc
    _ ≤ ∑ p ∈ s, (L p * (6 * T) + t p * 12) := by
      apply Finset.sum_le_sum
      intro p hp
      have term : t p ≤ T := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
      have h₁ := Nat.mul_le_mul_left (2 * L p) eBound
      have h₂ := Nat.mul_le_mul_left (2 * L p) term
      nlinarith only [quadratic p hp, h₁, h₂]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]; dsimp [T]; ring
  have cauchy : T ^ 2 ≤ s.card * ∑ p ∈ s, t p ^ 2 := sq_sum_le_card_mul_sum_sq
  have scaled := cauchy.trans (Nat.mul_le_mul_left s.card squares)
  rw [pow_two, ← Nat.mul_assoc] at scaled
  have width := Nat.le_of_mul_le_mul_right scaled positive
  omega

/-- Threshold in terms of the allowed loss `H` and the distinct prime count `w`. -/
def bound (H w : ℕ) : ℕ :=
  w * (6 * (H + 2 * w + 3) + 12) + 2 * (2 * H + w + 3)

/-- A composite entry near full valuation satisfies the count-sensitive bound.
Coefficient three allows every positive exponent; coefficient nine requires an odd one. -/
theorem single {a e H : ℕ} (form : a = 3 ∨ a = 9 ∧ Odd e) (he : 0 < e)
    (composite : ¬ (a * 2 ^ e - 1).Prime)
    (near : e ≤ padicValNat 2 (sigma 1 (a * 2 ^ e - 1)) + H) :
    e ≤ bound H (a * 2 ^ e - 1).primeFactors.card := by
  let x := a * 2 ^ e - 1
  let w := x.primeFactors.card
  have coef : a = 3 ∨ a = 9 := form.imp_right And.left
  have large := Nat.mul_le_mul_left a (Nat.two_pow_pos e)
  have hx : 0 < x := by dsimp [x]; omega
  change ¬ x.Prime at composite
  change e ≤ padicValNat 2 (sigma 1 x) + H at near
  change e ≤ bound H w
  have strict : x < a * 2 ^ H * ThabitDyadicSigma.sigmaPart x := by
    have power := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show e ≤ H + padicValNat 2 (sigma 1 x) by omega)
    have lt : x < a * 2 ^ e := by dsimp [x]; omega
    simpa only [pow_add, Nat.mul_assoc, ThabitDyadicSigma.sigmaPart, ThabitDyadicSigma.part]
      using lt.trans_le (Nat.mul_le_mul_left a power)
  obtain ⟨_, bits, valuation⟩ := ThabitPrimePowerBudget.near_budgets hx
    (ThabitSevenCost.entry coef he) (by omega : a ≤ 9) strict
  have allBits : (∑ p ∈ x.primeFactors, (weight p + 1)) ≤ H + 2 * w + 3 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    change total x weight + w ≤ H + 2 * w + 3
    change total x weight ≤ H + w + 3 at bits
    omega
  have localBound (p : ℕ) (hp : p ∈ x.primeFactors) :
      shift p ^ 2 ≤ 2 * (weight p + 1) * e + (2 * (weight p + 1) + 12) * shift p := by
    obtain ⟨pp, dv, _⟩ := Nat.mem_primeFactors.mp hp
    have proper : p < x := lt_of_le_of_ne (Nat.le_of_dvd hx dv) (fun eq => composite (eq ▸ pp))
    obtain ⟨odd, shape, size⟩ := ThabitPrimePowerBudget.oddPart_spec p
    exact ThabitOddCoefficientDivisor.quadratic form odd shape proper dv size
  change padicValNat 2 (sigma 1 x) ≤ total x shift + w + H + 3 at valuation
  have close : e ≤ total x shift + (2 * H + w + 3) := by omega
  have estimate := exponent_of_sums x.primeFactors shift (fun p => weight p + 1) localBound close
  apply estimate.trans
  exact Nat.add_le_add_right (Nat.mul_le_mul_left w
    (Nat.add_le_add_right (Nat.mul_le_mul_left 6 allBits) 12)) _

private theorem entry_gap {a e H : ℕ} (form : a = 3 ∨ a = 9 ∧ Odd e) (he : 0 < e)
    (above : bound H (a * 2 ^ e - 1).primeFactors.card < e) :
    let x := a * 2 ^ e - 1
    let v := padicValNat 2 (sigma 1 x)
    v ≤ e ∧ (e ≤ v + H → x.Prime) := by
  let x := a * 2 ^ e - 1
  change padicValNat 2 (sigma 1 x) ≤ e ∧ (e ≤ padicValNat 2 (sigma 1 x) + H → x.Prime)
  have force (near : e ≤ padicValNat 2 (sigma 1 x) + H) : x.Prime := by
    by_contra composite
    exact above.not_ge (single form he composite near)
  refine ⟨?_, force⟩
  by_contra! excess
  have prime := force (by omega)
  have coef : a = 3 ∨ a = 9 := form.imp_right And.left
  have ap : 0 < a := by omega
  have plus : x + 1 = a * 2 ^ e := Nat.sub_add_cancel (Nat.mul_pos ap (Nat.two_pow_pos e))
  have va : padicValNat 2 a = 0 := by rcases coef with rfl | rfl <;> decide +kernel
  rw [ThabitDyadicProducts.sigma_prime prime, plus, padicValNat.mul ap.ne' (Nat.two_pow_pos e).ne',
    va, padicValNat.prime_pow] at excess
  omega

open ThabitIntervalSieve (Triple)
open ThabitLogarithmicEscape (product)
open ThabitRoughComposite (tripleAt)

/-- Beyond each entry's own count-sensitive bound, loss at most `H` for the
product is equivalent to primality of all three entries. -/
theorem triple {n H : ℕ} (hn : 7 < n)
    (h₀ : bound H (tripleAt n 0).primeFactors.card < n - 1)
    (h₁ : bound H (tripleAt n 1).primeFactors.card < n)
    (h₂ : bound H (tripleAt n 2).primeFactors.card < 2 * n - 1) :
    Triple n ↔ 4 * n - 2 ≤ padicValNat 2 (sigma 1 (product n)) + H := by
  let v (i : Fin 3) := padicValNat 2 (sigma 1 (tripleAt n i))
  have pos (i : Fin 3) : 0 < sigma 1 (tripleAt n i) :=
    sigma_pos_iff.mpr (ThabitPrimeIndexTransport.properties hn i).1
  obtain ⟨pq, pr, qr⟩ := ThabitProductPrimeFactors.pairwise_coprime hn
  have sum : padicValNat 2 (sigma 1 (product n)) = v 0 + v 1 + v 2 := by
    change padicValNat 2 (sigma 1 ((tripleAt n 0 * tripleAt n 1) * tripleAt n 2)) = _
    rw [isMultiplicative_sigma.map_mul_of_coprime (pr.mul_left qr),
      isMultiplicative_sigma.map_mul_of_coprime pq,
      padicValNat.mul (Nat.mul_pos (pos 0) (pos 1)).ne' (pos 2).ne',
      padicValNat.mul (pos 0).ne' (pos 1).ne']
  constructor
  · intro prime
    have prodPos : 0 < sigma 1 (product n) := sigma_pos_iff.mpr (Nat.mul_pos (Nat.mul_pos
      (ThabitPrimeIndexTransport.properties hn 0).1 (ThabitPrimeIndexTransport.properties hn 1).1)
      (ThabitPrimeIndexTransport.properties hn 2).1)
    exact ((padicValNat_dvd_iff_le prodPos.ne').mp ((ThabitTripleDyadic.triple_iff hn).mp prime)).trans
      (Nat.le_add_right ..)
  · rw [sum]
    intro near
    have gap₀ : v 0 ≤ n - 1 ∧ (n - 1 ≤ v 0 + H → (tripleAt n 0).Prime) :=
      entry_gap (a := 3) (e := n - 1) (Or.inl rfl) (by omega) h₀
    have gap₁ : v 1 ≤ n ∧ (n ≤ v 1 + H → (tripleAt n 1).Prime) :=
      entry_gap (a := 3) (e := n) (Or.inl rfl) (by omega) h₁
    have gap₂ : v 2 ≤ 2 * n - 1 ∧ (2 * n - 1 ≤ v 2 + H → (tripleAt n 2).Prime) :=
      entry_gap (a := 9) (e := 2 * n - 1) (Or.inr ⟨rfl, Nat.odd_iff.mpr (by omega)⟩) (by omega) h₂
    exact ⟨gap₀.2 (by omega), gap₁.2 (by omega), gap₂.2 (by omega)⟩

#print axioms exponent_of_sums
#print axioms single
#print axioms triple

end ThabitFactorCountLoss
