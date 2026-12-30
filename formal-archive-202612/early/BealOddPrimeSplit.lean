import Mathlib

/-!
# Splitting a primitive sum of odd prime powers

The arithmetic helpers through `roots_of_coprime_product` are taken from the
Apache-2.0 licensed `lefttosolve2/open-math-agents` R3 reduction (lines 43–215).
The proof of `separate_cofactor` adapts the valuation argument in lines 235–278.
All helpers are local to this module. The result applies to every `n > 2`.

Source: https://github.com/lefttosolve2/open-math-agents/blob/acff6eb3768069c75325f52eafaef5168e68e448/reductions/BealConjecture.beal_conjecture.R3.lean
Git blob: `0b4ae10caf8f00d676ba37b645bb4a40ad8c08f7`.
Inspect the source with `git -C open-math-agents show acff6eb3768069c75325f52eafaef5168e68e448:reductions/BealConjecture.beal_conjecture.R3.lean`.

Replay in the existing Lean 4.33.1 project (mathlib `0df444a360eaa60ab8c11dca51a86af692955474`):
`lake env lean -DwarningAsError=true --stdin < /path/to/BealOddPrimeSplit.lean`.
Append `#print axioms BealOddPrimeSplit.split` to the input to audit dependencies.
-/

namespace BealOddPrimeSplit

/-- For an odd exponent the 2-part of the sum is the 2-part of the linear factor. -/
private theorem twoVal_sum {u v n : ℕ} (hn : Odd n) (hu : 0 < u)
    (he : 2 ∣ u + v) (hnu : ¬ 2 ∣ u) :
    padicValNat 2 (u ^ n + v ^ n) = padicValNat 2 (u + v) := by
  have he' : (2 : ℤ) ∣ (u : ℤ) - -(v : ℤ) := by
    rw [sub_neg_eq_add]
    exact_mod_cast he
  have hnu' : ¬ (2 : ℤ) ∣ (u : ℤ) := by exact_mod_cast hnu
  have hnn' : ¬ (2 : ℤ) ∣ (n : ℤ) := by exact_mod_cast hn.not_two_dvd_nat
  have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two he' hnu' hnn'
  rw [hn.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at h
  apply Nat.cast_injective (R := ℕ∞)
  rw [padicValNat_eq_emultiplicity (by positivity), padicValNat_eq_emultiplicity (by omega),
    ← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
  push_cast
  exact h

/-- If the sum of powers has no prime outside the support of the linear factor,
it divides the linear factor times the exponent. -/
private theorem sum_dvd_of_no_new_prime {u v n : ℕ} (hu : 0 < u) (hc : u.Coprime v)
    (hn : Odd n) (hs : ∀ q : ℕ, q.Prime → q ∣ u ^ n + v ^ n → q ∣ u + v) :
    u ^ n + v ^ n ∣ (u + v) * n := by
  have hn0 := hn.pos
  apply (Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)).mp
  intro q hq
  by_cases hdiv : q ∣ u ^ n + v ^ n
  · have hsum := hs q hq hdiv
    have hqu : ¬ q ∣ u := by
      intro h
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, h, (Nat.dvd_add_iff_right h).mpr hsum⟩) hc
    let : Fact q.Prime := ⟨hq⟩
    rw [Nat.factorization_mul (by omega) hn0.ne', Finsupp.add_apply]
    simp only [Nat.factorization_def _ hq]
    rcases hq.eq_two_or_odd with rfl | ho
    · rw [twoVal_sum hn hu hsum hqu]
      omega
    · exact (padicValNat.pow_add_pow (Nat.odd_iff.mpr ho) hsum hqu hn).le
  · simp [Nat.factorization_eq_zero_of_not_dvd hdiv]

/-- Once the larger base has passed the initial threshold, exponential growth
preserves the strict inequality for every subsequent exponent. -/
private theorem grow {u v n k : ℕ} (huv : u ≤ v) (hv : 2 ≤ v) (hk : 1 ≤ k)
    (hstart : 2 * v * k < v ^ k) (hkn : k ≤ n) :
    (u + v) * n < u ^ n + v ^ n := by
  have step : 2 * v * n < v ^ n := by
    induction n, hkn using Nat.le_induction with
    | base => exact hstart
    | succ m hkm ih =>
      rw [pow_succ]
      have h1 : 2 * v * (m+1) ≤ 2 * v * m * 2 := by
        have hm : m + 1 ≤ m * 2 := by omega
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2*v) hm
      calc
        _ ≤ _ := h1
        _ < v ^ m * 2 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ hv
  have hsmall := Nat.mul_le_mul_right n (show u + v ≤ 2*v by omega)
  omega

private theorem two_or_nine_ne_high_power {c z : ℕ} (hz : 2 < z) :
    c ^ z ≠ 2 ∧ c ^ z ≠ 9 := by
  rcases lt_or_ge c 3 with hc | hc
  · interval_cases c
    · simp [Nat.ne_of_gt (show 0 < z by omega)]
    · simp
    · rcases eq_or_lt_of_le (show 3 ≤ z by omega) with rfl | h
      · decide
      · have h16 : 16 ≤ 2 ^ z := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ z by omega)
        omega
  · have h27 : 27 ≤ c ^ z := (Nat.pow_le_pow_left hc 3).trans
          (Nat.pow_le_pow_right (by omega) (show 3 ≤ z by omega))
    omega

private theorem new_prime_ordered {u v c n z : ℕ} (hu : 0 < u) (huv : u ≤ v)
    (hc : u.Coprime v) (hn : Odd n) (hn3 : 3 ≤ n) (hz : 2 < z)
    (he : u ^ n + v ^ n = c ^ z) :
    ∃ q : ℕ, q.Prime ∧ q ∣ c ∧ ¬ q ∣ u + v := by
  by_contra! h
  have hs := sum_dvd_of_no_new_prime hu hc hn (by
    intro q hq hd
    exact h q hq (hq.dvd_of_dvd_pow (he ▸ hd)))
  have hn0 := hn.pos
  have bound := Nat.le_of_dvd (by positivity) hs
  by_cases h3 : 3 ≤ v
  · have hstart : 2 * v * 3 < v ^ 3 := by nlinarith [Nat.pow_le_pow_left h3 2]
    exact (not_lt_of_ge bound) (grow huv (by omega) (by decide) hstart hn3)
  by_cases h1 : v = 1
  · have hu1 : u = 1 := by omega
    simp [h1, hu1] at he
    exact (two_or_nine_ne_high_power hz).1 he.symm
  have hv2 : v = 2 := by omega
  subst v
  have hu1 : u = 1 := by
    interval_cases u <;> simp_all
  subst u
  by_cases h5 : 5 ≤ n
  · exact (not_lt_of_ge bound) (grow (by decide : 1 ≤ 2) (by decide) (by decide : 1 ≤ 5) (by decide) h5)
  have hn' : n = 3 := by have := Nat.odd_iff.mp hn; omega
  subst n
  exact (two_or_nine_ne_high_power hz).2 he.symm

private theorem exists_new_prime {u v c n z : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) (hn : Odd n) (hn3 : 3 ≤ n) (hz : 2 < z)
    (he : u ^ n + v ^ n = c ^ z) :
    ∃ q : ℕ, q.Prime ∧ q ∣ c ∧ ¬ q ∣ u + v := by
  rcases le_total u v with h | h
  · exact new_prime_ordered hu h hc hn hn3 hz he
  · simpa only [add_comm v u] using
      new_prime_ordered hv h hc.symm hn hn3 hz (he := (add_comm ..).trans he)

/-- At a new prime the ratio of the signed bases has the full prime-power order. -/
private theorem new_prime_congruence {u v p q k : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (hc : u.Coprime v) (hs : q ∣ u ^ (p ^ (k+1)) + v ^ (p ^ (k+1)))
    (hns : ¬ q ∣ u ^ (p ^ k) + v ^ (p ^ k)) :
    2 * p ^ (k+1) ∣ q - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hsum : (u : ZMod q) ^ (p ^ (k+1)) + (v : ZMod q) ^ (p ^ (k+1)) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 hs
  have hnot : (u : ZMod q) ^ (p ^ k) + (v : ZMod q) ^ (p ^ k) ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow] using mt (ZMod.natCast_eq_zero_iff _ _).mp hns
  have hv : (v : ZMod q) ≠ 0 := by
    intro hv
    have hu : (u : ZMod q) ^ (p ^ (k+1)) = 0 := by simpa [hv, hp.ne_zero] using hsum
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq,
      (ZMod.natCast_eq_zero_iff _ _).1 (by by_contra h; exact pow_ne_zero _ h hu), (ZMod.natCast_eq_zero_iff _ _).1 hv⟩) hc
  have hu : (u : ZMod q) ≠ 0 := by
    intro hu
    simp [hu, hp.ne_zero, pow_ne_zero _ hv] at hsum
  let t := -(u : ZMod q) / (v : ZMod q)
  have hratio (j : ℕ) : t ^ (p ^ j) = 1 ↔
      (u : ZMod q) ^ (p ^ j) + (v : ZMod q) ^ (p ^ j) = 0 := by
    rw [show t = _ from rfl, div_pow, (ho.pow).neg_pow, div_eq_iff (pow_ne_zero _ hv), one_mul]
    constructor <;> intro h <;> linear_combination -h
  have horder : orderOf t = p ^ (k+1) :=
    orderOf_eq_prime_pow (mt (hratio k).mp hnot) ((hratio (k+1)).mpr hsum)
  have hd : p ^ (k+1) ∣ q - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one (div_ne_zero (neg_ne_zero.mpr hu) hv)
  have hpdiv : p ∣ q - 1 := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hd
  have hq2 : q ≠ 2 := by
    intro e
    simp [e, hp.not_dvd_one] at hpdiv
  have hqo := hq.eq_two_or_odd.resolve_left hq2
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr (ho.pow.not_two_dvd_nat)).mul_dvd_of_dvd_of_dvd
    (by omega) hd

private theorem odd_prime_ge_three {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  have := hp.two_le
  have := Nat.odd_iff.mp ho
  omega

/-- Compute the valuation of the quotient at every prime of the linear factor. -/
private theorem quotient_valuation {u v p q f : ℕ} (hu : 0 < u) (hf : 0 < f)
    (hc : u.Coprime v) (ho : Odd p) (hq : q.Prime) (hd : q ∣ u + v)
    (hfac : u ^ p + v ^ p = (u + v) * f) :
    f.factorization q = p.factorization q := by
  have hqu : ¬ q ∣ u := by
    intro h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, h, (Nat.dvd_add_iff_right h).mpr hd⟩) hc
  let : Fact q.Prime := ⟨hq⟩
  simp only [Nat.factorization_def _ hq]
  have h : padicValNat q (u ^ p + v ^ p) = padicValNat q (u+v) + padicValNat q p := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · rw [twoVal_sum ho hu hd hqu, padicValNat.eq_zero_of_not_dvd ho.not_two_dvd_nat, add_zero]
    · exact padicValNat.pow_add_pow (Nat.odd_iff.mpr hodd) hd hqu ho
  rw [hfac, padicValNat.mul (by omega) hf.ne'] at h
  omega

private theorem roots_of_coprime_product {a b c r : ℕ}
    (hc : a.Coprime b) (he : a * b = c ^ r) :
    ∃ s t : ℕ, a = s ^ r ∧ b = t ^ r := by
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) he
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm.gcd_eq_one) ((mul_comm b a).trans he)
  exact ⟨s, t, hs, ht⟩

/-- Transfer exactly one `p` to the linear factor if it divides that factor. -/
private theorem separate_cofactor {L f p : ℕ} (hp : p.Prime) (hf : 0 < f)
    (valuation : ∀ q : ℕ, q.Prime → q ∣ L → f.factorization q = p.factorization q) :
    let h := if p ∣ L then p else 1
    ∃ g : ℕ, f = h*g ∧ (L*h).Coprime g := by
  have common {q : ℕ} (hq : q.Prime) (ql : q ∣ L) (qf : q ∣ f) : q = p := by
    apply (Nat.prime_dvd_prime_iff_eq hq hp).mp
    apply (hq.dvd_iff_one_le_factorization hp.ne_zero).mpr
    rw [← valuation q hq ql]
    exact (hq.dvd_iff_one_le_factorization hf.ne').mp qf
  by_cases hpl : p ∣ L
  · simp only [if_pos hpl]
    have vp : f.factorization p = 1 := (valuation p hp hpl).trans hp.factorization_self
    obtain ⟨g, hfg⟩ := (hp.dvd_iff_one_le_factorization hf.ne').mpr vp.ge
    have hg : g ≠ 0 := by rintro rfl; simp [hfg] at hf
    have pg : ¬ p ∣ g := by
      rw [hfg, Nat.factorization_mul hp.ne_zero hg, Finsupp.add_apply, hp.factorization_self] at vp
      rw [hp.dvd_iff_one_le_factorization hg]
      omega
    refine ⟨g, hfg, Nat.coprime_of_dvd ?_⟩
    intro q hq qlp qg
    have qp : q = p := (hq.dvd_mul.mp qlp).elim
      (fun ql => common hq ql (hfg ▸ dvd_mul_of_dvd_right qg p))
      (Nat.prime_dvd_prime_iff_eq hq hp).mp
    exact pg (qp ▸ qg)
  · simp only [if_neg hpl, mul_one, one_mul]
    refine ⟨f, rfl, Nat.coprime_of_dvd ?_⟩
    intro q hq ql qf
    exact hpl (common hq ql qf ▸ ql)

/-- The linear and cyclotomic factors yield compatible nth roots. Every prime
of the second root is `1 mod 2p`, and one of those primes divides `c`. -/
theorem split {u v c p n : ℕ} (hu : 0 < u) (hv : 0 < v) (cop : u.Coprime v)
    (hp : p.Prime) (ho : Odd p) (hn : 2 < n) (eqn : u^p + v^p = c^n) :
    ∃ s t : ℕ, let h := if p ∣ u+v then p else 1
               (u+v)*h = s^n ∧ (u+v)*(h*t^n) = c^n ∧ c = s*t ∧ 1 < t ∧
               (∀ q : ℕ, q.Prime → q ∣ t → 2*p ∣ q-1) ∧
               (∃ q : ℕ, q.Prime ∧ q ∣ c ∧ 2*p ∣ q-1) := by
  let h := if p ∣ u+v then p else 1
  have hd : h ∣ u+v := by
    by_cases d : p ∣ u+v <;> simp [h, d]
  have hn0 : n ≠ 0 := by omega
  obtain ⟨f, hfac⟩ := ho.nat_add_dvd_pow_add_pow u v
  have hf : 0 < f := by
    by_contra! hz
    have f0 : f = 0 := by omega
    have pos := pow_pos hu p
    rw [f0, mul_zero] at hfac
    omega
  obtain ⟨g, hfg, separated⟩ := separate_cofactor hp hf
    (fun q hq ql => quotient_valuation hu hf cop ho hq ql hfac)
  change f = h*g at hfg
  change ((u+v)*h).Coprime g at separated
  have prod : ((u+v)*h)*g = c^n := by rw [mul_assoc, ← hfg, ← hfac, eqn]
  obtain ⟨s, t, hs, ht⟩ := roots_of_coprime_product separated prod
  have cst : c = s*t := by
    apply Nat.pow_left_injective hn0
    change c^n = (s*t)^n
    rw [mul_pow, ← hs, ← ht, prod]
  have support (q : ℕ) (hq : q.Prime) (qt : q ∣ t) : 2*p ∣ q-1 := by
    have qg : q ∣ g := ht ▸ dvd_pow qt hn0
    have outside : ¬ q ∣ u+v := fun ql =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, ql, qg⟩) separated.coprime_mul_right
    have qf : q ∣ f := hfg ▸ dvd_mul_of_dvd_right qg h
    have qsum : q ∣ u^p+v^p := hfac ▸ dvd_mul_of_dvd_right qf _
    simpa using new_prime_congruence (k := 0) hp ho hq cop
      (by simpa using qsum) (by simpa using outside)
  obtain ⟨q, hq, qc, outside⟩ := exists_new_prime hu hv cop ho (odd_prime_ge_three hp ho) hn eqn
  have qf : q ∣ f := (hq.dvd_mul.mp (hfac ▸ eqn ▸ dvd_pow qc hn0)).resolve_left outside
  have qg : q ∣ g := (hq.dvd_mul.mp (hfg ▸ qf)).resolve_left (fun qh => outside (qh.trans hd))
  have qt : q ∣ t := hq.dvd_of_dvd_pow (ht ▸ qg)
  have tpos : 0 < t := by
    by_contra! hz
    have t0 : t = 0 := by omega
    simp [hfg, ht, t0, hn0] at hf
  refine ⟨s, t, hs, ?_, cst, hq.one_lt.trans_le (Nat.le_of_dvd tpos qt),
    support, q, hq, qc, support q hq qt⟩
  rw [← ht, ← hfg, ← hfac, eqn]

/-- The output has a prime from the linear factor and another one outside
it. The common odd exponent may be composite. -/
theorem two_prime_divisors {u v c m n : ℕ} (hu : 0 < u) (hv : 0 < v)
    (cop : u.Coprime v) (ho : Odd m) (hm : 3 ≤ m) (hn : 2 < n)
    (eqn : u^m+v^m = c^n) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ∣ c ∧ q ∣ c ∧ r ∣ u+v ∧ ¬ q ∣ u+v ∧ r ≠ q := by
  obtain ⟨q,hq,qc,outside⟩ := exists_new_prime hu hv cop ho hm hn eqn
  obtain ⟨r,hr,rl⟩ := Nat.exists_prime_and_dvd (show u+v ≠ 1 by omega)
  have rc : r ∣ c := hr.dvd_of_dvd_pow (eqn ▸ rl.trans (ho.nat_add_dvd_pow_add_pow u v))
  exact ⟨r,q,hr,hq,rc,qc,rl,outside,fun e => outside (e ▸ rl)⟩

/-- Back in the original exponents, an odd common divisor greater than one
excludes every prime-power output base at once. -/
theorem no_prime_power_output {a b r m x y z k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (cop : a.Coprime b) (hr : r.Prime) (ho : Odd m) (hm : 3 ≤ m)
    (mx : m ∣ x) (my : m ∣ y) (hz : 2 < z) : a^x+b^y ≠ (r^k)^z := by
  obtain ⟨i,rfl⟩ := mx
  obtain ⟨j,rfl⟩ := my
  intro eqn
  have e : (a^i)^m+(b^j)^m = (r^k)^z := by
    simpa only [← pow_mul, Nat.mul_comm i m, Nat.mul_comm j m] using eqn
  obtain ⟨l,q,hl,hq,ld,qd,_,_,ne⟩ := two_prime_divisors
    (Nat.pow_pos (n := i) ha) (Nat.pow_pos (n := j) hb)
    ((cop.pow_left i).pow_right j) ho hm hz e
  exact ne (((Nat.prime_dvd_prime_iff_eq hl hr).mp (hl.dvd_of_dvd_pow ld)).trans
    ((Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow qd)).symm)

#print axioms no_prime_power_output

/-- For distinct positive odd bases the linear factor already contains both
possible primes of `2*q^k`, contradicting growth of the cofactor. -/
private theorem no_twice_prime_power {u v q m k : ℕ} (ou : Odd u) (ov : Odd v)
    (uv : u < v) (cop : u.Coprime v) (hq : q.Prime) (ho : Odd m) (hm : 3 ≤ m) :
    u^m+v^m ≠ 2*q^k := by
  intro eqn
  have up := ou.pos
  have v3 : 3 ≤ v := by have := Nat.odd_iff.mp ov; omega
  have dl : 2 ∣ u+v := by
    have := Nat.odd_iff.mp ou
    have := Nat.odd_iff.mp ov
    omega
  obtain ⟨d,hd⟩ := dl
  have dd : d ∣ q^k := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [← hd, ← eqn]
    exact ho.nat_add_dvd_pow_add_pow u v
  obtain ⟨l,hl,ld⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have lq := (Nat.prime_dvd_prime_iff_eq hl hq).mp (hl.dvd_of_dvd_pow (ld.trans dd))
  have ql : q ∣ u+v := lq ▸ (ld.trans (hd ▸ dvd_mul_left d 2))
  have whole := sum_dvd_of_no_new_prime up cop ho (by
    intro r hr dr
    rcases hr.dvd_mul.mp (eqn ▸ dr) with d2 | dq
    · exact d2.trans ⟨d,hd⟩
    · exact (hr.dvd_of_dvd_pow dq).trans ql)
  have upper := Nat.le_of_dvd (Nat.mul_pos (by omega) ho.pos) whole
  have start : 2*v*3 < v^3 := by nlinarith [Nat.pow_le_pow_left v3 2]
  exact (not_lt_of_ge upper) (grow uv.le (by omega) (by decide) start hm)

/-- If an odd summand has an odd exponent at least three, the other summand
is an even square, and their bases are coprime, the sum cannot be the square
of an odd prime power. The two original input exponents may be coprime. -/
theorem no_squared_prime_power {a b q m k : ℕ} (oa : Odd a) (eb : Even b) (hb : 0 < b)
    (cop : a.Coprime b) (hq : q.Prime) (oq : Odd q) (ho : Odd m) (hm : 3 ≤ m) :
    a^m+b^2 ≠ (q^k)^2 := by
  intro eqn
  have bh : b < q^k := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad 2
    have := Nat.pow_pos (n := m) oa.pos
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le bh.le
  have fac : d*(d+2*b) = a^m := by rw [hd] at eqn; nlinarith only [eqn]
  have od : Odd d := by
    have := Nat.odd_iff.mp (oq.pow (n := k))
    have := Nat.even_iff.mp eb
    exact Nat.odd_iff.mpr (by omega)
  have oc : d.Coprime (d+2*b) := by
    apply Nat.coprime_of_dvd
    intro l hl ld ldb
    have lb := (hl.dvd_mul.mp ((Nat.dvd_add_iff_right ld).mpr ldb)).resolve_left
      (fun l2 => od.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp l2 ▸ ld))
    have la := hl.dvd_of_dvd_pow (fac ▸ dvd_mul_of_dvd_left ld (d+2*b))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l,hl,la,lb⟩) cop
  obtain ⟨u,v,du,dv⟩ := roots_of_coprime_product oc fac
  have ou := (Nat.odd_pow_iff ho.pos.ne').mp (du ▸ od)
  have ov := (Nat.odd_pow_iff ho.pos.ne').mp (dv ▸ (show Odd (d+2*b) by
    apply Nat.odd_iff.mpr; have := Nat.odd_iff.mp od; omega))
  rw [dv,du] at oc
  have ord : u < v := by
    by_contra! bad
    have bound := Nat.pow_le_pow_left bad m
    omega
  apply no_twice_prime_power (k := k) ou ov ord
    ((Nat.coprime_pow_right_iff ho.pos ..).mp ((Nat.coprime_pow_left_iff ho.pos ..).mp oc)) hq ho hm
  omega

#print axioms no_squared_prime_power
end BealOddPrimeSplit

