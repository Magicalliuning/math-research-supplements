import ThabitSevenCost

/-! Budgets for the shifted prime factors of an entry with large dyadic divisor sum. -/
namespace ThabitPrimePowerBudget

open ArithmeticFunction
open ThabitDyadicSigma (part sigmaPart part_le sigmaPart_mul)
open ThabitSevenCost (ExceptSeven)

abbrev shift (p : ℕ) := padicValNat 2 (p + 1)
def oddPart (p : ℕ) := (p + 1) / part (p + 1)
abbrev weight (p : ℕ) := (oddPart p).log2
abbrev total (x : ℕ) (f : ℕ → ℕ) := ∑ p ∈ x.primeFactors, f p

theorem oddPart_mul (p : ℕ) : oddPart p * part (p + 1) = p + 1 :=
  Nat.div_mul_cancel ((padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mpr le_rfl)

/-- Inputs in the form used by a per-divisor width estimate. -/
theorem oddPart_spec (p : ℕ) :
    Odd (oddPart p) ∧ p + 1 = oddPart p * 2 ^ shift p ∧ oddPart p ≤ 2 ^ (weight p + 1) := by
  refine ⟨?_, (oddPart_mul p).symm, (Nat.lt_log2_self (n := oddPart p)).le⟩
  apply Nat.odd_iff.mpr
  by_contra h
  obtain ⟨m, hm⟩ : 2 ∣ oddPart p := by omega
  have dv : 2 ^ (shift p + 1) ∣ p + 1 := by
    refine ⟨m, ?_⟩
    calc
      p + 1 = oddPart p * 2 ^ shift p := (oddPart_mul p).symm
      _ = 2 ^ (shift p + 1) * m := by rw [hm, pow_succ]; ring
  have lim : shift p + 1 ≤ shift p := (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mp dv
  omega

/-- The excess from a repeated prime is absorbed even after squaring its dyadic part. -/
private theorem power_cost {p k : ℕ} (hp : p.Prime) (op : Odd p) (hk : 0 < k) :
    p * sigmaPart (p ^ k) ≤ part (p + 1) * p ^ k ∧
    p * sigmaPart (p ^ k) ^ 2 ≤ part (p + 1) ^ 2 * p ^ k := by
  have aPos := Nat.two_pow_pos (shift p)
  rcases Nat.even_or_odd k with ev | od
  · rw [ThabitDyadicSigma.even_exponent hp op ev]
    have pk := Nat.le_self_pow hk.ne' p
    exact ⟨by simpa using pk.trans (Nat.le_mul_of_pos_left _ aPos),
      by simpa using pk.trans (Nat.le_mul_of_pos_left _ (pow_pos aPos 2))⟩
  · obtain ⟨j, eq⟩ := od
    have grow : j + 1 ≤ p ^ j :=
      (show j + 1 ≤ 2 ^ j from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hp.two_le j)
    have lte := ThabitDyadicSigma.odd_exponent hp op (show Odd k from ⟨j, eq⟩)
    have small := Nat.mul_le_mul_left (part (p + 1)) (part_le (Nat.succ_pos k))
    have linear : sigmaPart (p ^ k) ≤ part (p + 1) * (j + 1) := by
      rw [eq] at lte small ⊢
      nlinarith only [lte, small]
    have bound := linear.trans (Nat.mul_le_mul_left _ grow)
    have split : p ^ k = p ^ j * p ^ j * p := by
      rw [show k = (j + j) + 1 by omega, pow_succ, pow_add]
    have square := Nat.mul_le_mul_left p (Nat.pow_le_pow_left bound 2)
    have extra := Nat.le_mul_of_pos_right (part (p + 1) * p ^ j) (pow_pos hp.pos j)
    have first := Nat.mul_le_mul_left p (bound.trans extra)
    rw [split] at first square ⊢
    constructor <;> nlinarith only [first, square]

/-- The odd part of each shifted prime divisor, including a repeated prime divisor. -/
theorem odd_part_bound {x p a H : ℕ} (hx : 0 < x) (good : ExceptSeven x)
    (near : x < a * 2 ^ H * sigmaPart x) (hp : p.Prime) (dv : p ∣ x) :
    oddPart p ≤ 2 * a * 2 ^ H := by
  obtain ⟨k, m, nd, fac⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx.ne' p hp.ne_one
  have hk : 0 < k := by
    by_contra! h
    simp [show k = 0 by omega] at fac
    exact nd (fac ▸ dv)
  have hm : 0 < m := by by_contra! h; simp [show m = 0 by omega] at fac; omega
  have md : m ∣ x := fac ▸ dvd_mul_left ..
  have rest := (ThabitSevenCost.bounds hm (fun q hq qd => good q hq (qd.trans md))).2
  have op := hp.odd_of_ne_two (by have := (good p hp dv).1; omega)
  have pp := (power_cost hp op hk).1
  have cop := (hp.coprime_iff_not_dvd.mpr nd).pow_left k
  rw [fac, sigmaPart_mul (pow_pos hp.pos _) hm cop] at near
  have scaled := (Nat.mul_lt_mul_of_pos_left near hp.pos).trans_le
    (show p * (a * 2 ^ H * (sigmaPart (p ^ k) * sigmaPart m)) ≤
        (2 * a * 2 ^ H * part (p + 1)) * (p ^ k * m) by
      have b := Nat.mul_le_mul_left (a * 2 ^ H) (Nat.mul_le_mul pp rest)
      nlinarith only [b])
  have lt : p < 2 * a * 2 ^ H * part (p + 1) :=
    Nat.lt_of_mul_lt_mul_right scaled
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (shift p))
  rw [oddPart_mul]
  exact lt

/-- Joint bounds retain the sum of the individual odd-part logarithms. -/
private theorem factor_budgets {x : ℕ} (hx : 0 < x) (good : ExceptSeven x) :
    2 ^ total x weight * sigmaPart x ≤ 2 ^ x.primeFactors.card * x ∧
    sigmaPart x ^ 2 ≤ 2 ^ (total x shift + x.primeFactors.card) * x := by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [total, sigmaPart, part]
  | prime_pow p k hp hk =>
    have dv : p ∣ p ^ k := dvd_pow_self p hk.ne'
    have op := hp.odd_of_ne_two (by have := (good p hp dv).1; omega)
    obtain ⟨linear, square⟩ := power_cost hp op hk
    have id := oddPart_mul p
    have pos : oddPart p ≠ 0 := by intro h; simp [h] at id
    have logBound := Nat.mul_le_mul_right (part (p + 1)) (Nat.log2_self_le pos)
    have pBound : p + 1 ≤ 2 * p := by have := hp.two_le; omega
    have aBound := (part_le (Nat.succ_pos p)).trans pBound
    simp only [total, Nat.primeFactors_pow p hk.ne', hp.primeFactors, Finset.sum_singleton,
      Finset.card_singleton, pow_succ]
    constructor
    · apply Nat.le_of_mul_le_mul_left _ hp.pos
      have b := Nat.mul_le_mul_left (2 ^ weight p) linear
      have c := Nat.mul_le_mul_right (p ^ k) (logBound.trans (id.le.trans pBound))
      nlinarith only [b, c]
    · apply Nat.le_of_mul_le_mul_left _ hp.pos
      have b := Nat.mul_le_mul_right (part (p + 1) * p ^ k) aBound
      change p * sigmaPart (p ^ k) ^ 2 ≤ p * (part (p + 1) * 2 * p ^ k)
      nlinarith only [square, b]
  | coprime a b ha hb cop ia ib =>
    obtain ⟨la, sa⟩ := ia (by omega) (fun p pp dv => good p pp (dvd_mul_of_dvd_left dv b))
    obtain ⟨lb, sb⟩ := ib (by omega) (fun p pp dv => good p pp (dvd_mul_of_dvd_right dv a))
    have dis := cop.disjoint_primeFactors
    simp only [total, cop.primeFactors_mul, Finset.sum_union dis, Finset.card_union_of_disjoint dis,
      sigmaPart_mul (by omega : 0 < a) (by omega : 0 < b) cop, mul_pow]
    constructor
    · simpa only [total, pow_add, mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul la lb
    · simpa only [total, pow_add, mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul sa sb

/-- Cardinality, total odd-part cost, and divisor-sum valuation under one near-fullness hypothesis. -/
theorem near_budgets {x a H : ℕ} (hx : 0 < x) (good : ExceptSeven x) (ha : a ≤ 9)
    (near : x < a * 2 ^ H * sigmaPart x) :
    x.primeFactors.card ≤ H + 5 ∧
    total x weight ≤ H + x.primeFactors.card + 3 ∧
    padicValNat 2 (sigma 1 x) ≤ total x shift + x.primeFactors.card + H + 3 := by
  obtain ⟨oddCost, shiftCost⟩ := factor_budgets hx good
  have cancel {L R : ℕ} (h : L * sigmaPart x ≤ R * x) (hr : 0 < R) :
      L < R * a * 2 ^ H := by
    exact Nat.lt_of_mul_lt_mul_right (show L * sigmaPart x < (R * a * 2 ^ H) * sigmaPart x by
      simpa only [mul_assoc] using h.trans_lt (Nat.mul_lt_mul_of_pos_left near hr))
  have coeff {j : ℕ} : 2 ^ j * a * 2 ^ H < 2 ^ (j + H + 4) := by
    have h := Nat.mul_lt_mul_of_pos_left (show a < 2 ^ 4 by omega)
      (Nat.mul_pos (Nat.two_pow_pos j) (Nat.two_pow_pos H))
    simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using h
  have cmp {i j : ℕ} (h : 2 ^ i < (2 : ℕ) ^ (j + 4)) : i ≤ j + 3 := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp h
    omega
  have count := (ThabitSevenCost.bounds hx good).1
  have card := cmp ((cancel count (by decide)).trans (coeff (j := 2)))
  have w := cmp ((cancel oddCost (Nat.two_pow_pos _)).trans coeff)
  rw [pow_two] at shiftCost
  have s := cmp ((cancel shiftCost (Nat.two_pow_pos _)).trans coeff)
  exact ⟨by omega, by omega, by omega⟩

/-- Direct interface for any uniform bound on the shifted-prime valuations. -/
theorem uniform_budget {x a H T : ℕ} (hx : 0 < x) (good : ExceptSeven x) (ha : a ≤ 9)
    (near : x < a * 2 ^ H * sigmaPart x)
    (cap : ∀ p, p.Prime → p ∣ x → shift p ≤ T) :
    padicValNat 2 (sigma 1 x) ≤ (H + 5) * (T + 1) + H + 3 := by
  obtain ⟨card, _, s⟩ := near_budgets hx good ha near
  have sumCap : total x shift ≤ x.primeFactors.card * T := by
    simpa using (Finset.sum_le_sum (s := x.primeFactors)
      (g := fun _ => T) fun p hp => cap p (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp))
  have scaled := Nat.mul_le_mul_right T card
  nlinarith only [s, card, sumCap, scaled]

/-- The odd part of `p+1` and the entire two-part of `k+1` cost at most three together. -/
theorem joint_prime_power {p k : ℕ} (hp : p.Prime) (op : Odd p) (hk : 0 < k) :
    oddPart p * part (k + 1) * sigmaPart (p ^ k) ≤ 3 * p ^ k := by
  rcases Nat.even_or_odd k with ev | od
  · have nd : ¬ 2 ∣ k + 1 := by have := Nat.even_iff.mp ev; omega
    have one : part (k + 1) = 1 := by simp [part, padicValNat.eq_zero_of_not_dvd nd]
    rw [one, ThabitDyadicSigma.even_exponent hp op ev, mul_one, mul_one]
    have small : oddPart p ≤ p + 1 := Nat.div_le_self ..
    have pk := Nat.le_self_pow hk.ne' p
    have := hp.two_le
    omega
  · obtain ⟨j, eq⟩ := od
    have grow : j + 1 ≤ p ^ j :=
      (show j + 1 ≤ 2 ^ j from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hp.two_le j)
    have multiplicity : part (k + 1) ≤ 2 * p ^ j :=
      (part_le (Nat.succ_pos k)).trans (by omega)
    have lte := ThabitDyadicSigma.odd_exponent hp op (show Odd k from ⟨j, eq⟩)
    have id : 2 * (oddPart p * part (k + 1) * sigmaPart (p ^ k)) =
        (p + 1) * part (k + 1) ^ 2 := calc
      _ = oddPart p * part (k + 1) * (2 * sigmaPart (p ^ k)) := by ring
      _ = (oddPart p * part (p + 1)) * part (k + 1) ^ 2 := by rw [lte]; ring
      _ = _ := by rw [oddPart_mul]
    have b := Nat.mul_le_mul_left (p + 1) (Nat.pow_le_pow_left multiplicity 2)
    have c := Nat.mul_le_mul_right ((p ^ j) ^ 2) (show 2 * (p + 1) ≤ 3 * p by have := hp.two_le; omega)
    have split : p ^ k = p ^ j * p ^ j * p := by
      rw [show k = (j + j) + 1 by omega, pow_succ, pow_add]
    nlinarith only [id, b, c, split]

abbrev repeatCost (x p : ℕ) := padicValNat 2 (x.factorization p + 1)
def jointProduct (x : ℕ) :=
  ∏ p ∈ x.primeFactors, oddPart p * part (x.factorization p + 1)

private theorem sigmaPart_factorization {x : ℕ} (hx : 0 < x) :
    sigmaPart x = ∏ p ∈ x.primeFactors, sigmaPart (p ^ x.factorization p) := by
  apply Nat.multiplicative_factorization sigmaPart _ (by simp [sigmaPart, part]) hx.ne'
  intro a b cop
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp_all [sigmaPart, part]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp_all [sigmaPart, part]
  exact sigmaPart_mul ha hb cop

/-- The product over the actual multiplicities, valid for every positive odd integer. -/
theorem joint_product {x : ℕ} (hx : 0 < x) (odd : Odd x) :
    jointProduct x * sigmaPart x ≤ 3 ^ x.primeFactors.card * x := by
  have h := Finset.prod_le_prod' (s := x.primeFactors) (fun p hp => by
    obtain ⟨pp, dv, _⟩ := Nat.mem_primeFactors.mp hp
    exact joint_prime_power pp (pp.odd_of_ne_two (fun eq => odd.not_two_dvd_nat (eq ▸ dv)))
      (pp.factorization_pos_of_dvd hx.ne' dv))
  have fac : ∏ p ∈ x.primeFactors, p ^ x.factorization p = x :=
    Nat.prod_factorization_pow_eq_self hx.ne'
  rw [jointProduct, sigmaPart_factorization hx, ← Finset.prod_mul_distrib]
  apply h.trans
  rw [Finset.prod_mul_distrib, Finset.prod_const, fac]

/-- Strict cancellation against the near-full divisor sum. -/
theorem near_joint_product {x a H : ℕ} (hx : 0 < x) (odd : Odd x)
    (near : x < a * 2 ^ H * sigmaPart x) :
    jointProduct x < 3 ^ x.primeFactors.card * a * 2 ^ H := by
  have h := (joint_product hx odd).trans_lt
    (Nat.mul_lt_mul_of_pos_left near (pow_pos (by decide : 0 < (3 : ℕ)) _))
  exact Nat.lt_of_mul_lt_mul_right (show jointProduct x * sigmaPart x <
    (3 ^ x.primeFactors.card * a * 2 ^ H) * sigmaPart x by simpa only [mul_assoc] using h)

/-- Both logarithmic costs share the same budget, including repeated prime factors. -/
theorem joint_log_budget {x a H : ℕ} (hx : 0 < x) (odd : Odd x) (ha : a ≤ 9)
    (near : x < a * 2 ^ H * sigmaPart x) :
    total x weight + total x (repeatCost x) ≤ H + 2 * x.primeFactors.card + 3 := by
  have powBound : 2 ^ (total x weight + total x (repeatCost x)) ≤ jointProduct x := by
    rw [pow_add]
    rw [total, total, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib, jointProduct]
    apply Finset.prod_le_prod'
    intro p _
    have id := oddPart_mul p
    have pos : oddPart p ≠ 0 := by intro h; simp [h] at id
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le pos)
  have b := powBound.trans_lt (near_joint_product hx odd near)
  have c := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) x.primeFactors.card)
    (show a ≤ 2 ^ 4 by omega)
  have lim := b.trans_le (Nat.mul_le_mul_right (2 ^ H) c)
  rw [← pow_mul, ← pow_add, ← pow_add] at lim
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp lim
  omega

/-- For the bit lengths `L = floor(log₂ u) + 1`, bound `∑(L+6)` and repetition costs jointly. -/
theorem bit_budget {x a H : ℕ} (hx : 0 < x) (odd : Odd x) (ha : a ≤ 9)
    (near : x < a * 2 ^ H * sigmaPart x) :
    total x (fun p => (weight p + 1) + 6) + total x (repeatCost x) ≤
      H + 9 * x.primeFactors.card + 3 := by
  have h := joint_log_budget hx odd ha near
  simp only [total, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h ⊢
  omega

/-- Near-full Thābit entries have a uniformly bounded odd part and one joint bit budget. -/
theorem entry_budget {a e H : ℕ} (coef : a = 3 ∨ a = 9) (he : 0 < e)
    (near : a * 2 ^ e - 1 < a * 2 ^ H * sigmaPart (a * 2 ^ e - 1)) :
    let x := a * 2 ^ e - 1
    (∀ p, p.Prime → p ∣ x → oddPart p ≤ 2 ^ (H + 5)) ∧
    total x (fun p => (weight p + 1) + 6) + total x (repeatCost x) ≤ 10 * H + 48 := by
  let x := a * 2 ^ e - 1
  have ap : 0 < a := by omega
  have ax := Nat.mul_le_mul_left a (Nat.two_pow_pos e)
  have hx : 0 < x := by dsimp [x]; omega
  have good : ExceptSeven x := ThabitSevenCost.entry coef he
  have odd : Odd x := by
    have dv : 2 ∣ a * 2 ^ e :=
      dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show 1 ≤ e by omega)) a
    apply Nat.odd_iff.mpr
    dsimp [x]
    omega
  have ha : a ≤ 9 := by omega
  have card := (near_budgets hx good ha near).1
  have b := bit_budget hx odd ha near
  change (∀ p, p.Prime → p ∣ x → _) ∧ total x _ + total x _ ≤ _
  constructor
  · intro p pp dv
    apply (odd_part_bound hx good near pp dv).trans
    have small : 2 * a ≤ 2 ^ 5 := by omega
    simpa only [pow_add, mul_comm] using Nat.mul_le_mul_right (2 ^ H) small
  · exact b.trans (show H + 9 * x.primeFactors.card + 3 ≤ 10 * H + 48 by omega)

#print axioms odd_part_bound
#print axioms oddPart_spec
#print axioms near_budgets
#print axioms uniform_budget
#print axioms joint_prime_power
#print axioms joint_product
#print axioms near_joint_product
#print axioms joint_log_budget
#print axioms bit_budget
#print axioms entry_budget

end ThabitPrimePowerBudget
