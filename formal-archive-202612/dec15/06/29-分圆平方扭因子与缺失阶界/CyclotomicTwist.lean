import Mathlib

/-! New Jacobi test for a quotient of geometric sums.
Geometric-sum helpers and the descent below build on the local A402459 H2 Jacobi file.
The analytic bound and the application to H1 are separate written arguments. -/
namespace A402459.CyclotomicTwist

open Finset

def repSum (x n : ℕ) : ℕ := ∑ i ∈ range n, x ^ i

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


private theorem rep_odd {x n : ℕ} (hx : Odd x) (hn : Odd n) : Odd (repSum x n) := by
  apply Nat.odd_iff.mpr
  exact Eq.trans (rep_one (n := 2) (x := x) (Nat.odd_iff.mp hx) n) (Nat.odd_iff.mp hn)

private theorem rep_complement {x n r : ℕ}
    (hr : r < n) (heven : Even r) :
    jacobiSym (repSum x r) (repSum x n) =
      jacobiSym (-1) (repSum x n) * jacobiSym (repSum x (n - r)) (repSum x n) := by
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
  simp only [jacobiSym.mul_left, jacobiSym.pow_left, hpow, mul_one]

theorem geom_character {x : ℕ} (hx : Odd x)
    (n : ℕ) (hn : Odd n) (m : ℕ) (hc : m.Coprime n) :
    jacobiSym (repSum x m) (repSum x n) =
      if x % 4 = 1 then jacobiSym m n else 1 := by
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
    have hodd := rep_odd hx hn
    have sub (t : ℕ) (ht : t < n) (ho : Odd t) (htc : t.Coprime n) :
        jacobiSym (repSum x t) (repSum x n) =
          if x % 4 = 1 then jacobiSym t n else 1 := by
      rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp (rep_odd hx ho))
        (Nat.odd_iff.mp hodd), ih t ht ho n htc.symm]
      rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hx) with h | h
      · have h1 : repSum x t % 4 = t % 4 := rep_one (x := x) (n := 4) h t
        have h2 : repSum x n % 4 = n % 4 := rep_one (x := x) (n := 4) h n
        simp only [h1, h2, h, ↓reduceIte]
        exact jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp ho) hn2
      · simp [rep_four h ho, h]
    have hmn : (m : ℤ) ≡ (r : ℤ) [ZMOD n] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq m n).symm
    rw [jacobiSym.mod_left' hmn.eq]
    have hmod : (repSum x m : ℤ) ≡ repSum x r [ZMOD repSum x n] :=
      Int.natCast_modEq_iff.mpr (rep_mod x n m)
    rw [jacobiSym.mod_left' hmod.eq]
    by_cases ho : Odd r
    · exact sub _ hr ho hrn

    have ht : Odd (n - r) := by
      rw [Nat.odd_iff] at ho ⊢
      omega
    rw [rep_complement hr (Nat.not_odd_iff_even.mp ho),
      sub (n - r) (by omega) ht ((Nat.coprime_self_sub_left hr.le).mpr hrn)]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hx) with h | h
    · have h4 := rep_one (n := 4) (x := x) h n
      have he : jacobiSym (-1) (repSum x n) = jacobiSym (-1) n := by
        rw [jacobiSym.at_neg_one hodd, jacobiSym.at_neg_one hn]
        exact congrArg ZMod.χ₄ ((ZMod.natCast_eq_natCast_iff _ _ _).mpr h4)
      have hv := rep_complement (x := 1) hr (Nat.not_odd_iff_even.mp ho)
      simp only [he, h, ↓reduceIte]
      simpa [repSum] using hv.symm
    · simp [h, jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_one_mod_four (rep_four h hn)]

theorem geom_product (x m b : ℕ) :
    repSum x (m*b) = repSum x m * repSum (x^m) b := by
  induction b with
  | zero => simp [repSum]
  | succ b ih =>
    rw [Nat.mul_succ, rep_add, ih, pow_mul]
    unfold repSum
    rw [Finset.sum_range_succ]
    ring


theorem geom_quotient_character {x m p b : ℕ} (hx : Odd x) (hm : Odd m)
    (hp : Odd p) (hc : m.Coprime p) (hb : b.Coprime p) :
    jacobiSym (repSum (x^m) b) (repSum x p) =
      jacobiSym (repSum (x^m) b) (repSum (x^m) p) := by
  have ht := geom_character hx p hp (m*b) (hc.mul_left hb)
  rw [geom_product, Nat.cast_mul, jacobiSym.mul_left, geom_character hx p hp m hc] at ht
  rw [geom_character (show Odd (x^m) from hx.pow) p hp b hb]
  have h4 : x^m % 4 = x % 4 := by
    obtain ⟨k, hk⟩ := hm
    have hh : x^2 % 4 = 1 := by
      rw [sq, Nat.mul_mod]
      rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hx) with h | h <;> simp [h]
    rw [hk, pow_succ, pow_mul]
    exact (((show x^2 ≡ 1 [MOD 4] from hh).pow k).mul_right x).trans (by simp only [one_pow, one_mul]; rfl)
  rw [h4]
  split_ifs at ht ⊢ with h
  · rw [Nat.cast_mul, jacobiSym.mul_left] at ht
    exact mul_left_cancel₀ (jacobiSym.ne_zero (by rw [Int.gcd_natCast_natCast]; exact hc)) ht
  · simpa using ht

theorem no_prime_twist {x m p z : ℕ} (hx : Odd x) (hxpos : 1 < x)
    (hp : p.Prime) (hp2 : p ≠ 2) (hm : Odd m) (hc : m.Coprime p)
    (he : repSum (x^m) p = p*z^2 * repSum x p) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hx1 : x^m ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hg := congrArg (fun t : ℕ => (t : ZMod p))
      (rep_geom (x^m) p (one_le_pow₀ hxpos.le))
    rw [he] at hg
    simpa [ZMod.natCast_self, ZMod.pow_card] using hg.symm
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]
    exact hp2)
  have po := hp.odd_of_ne_two hp2
  let b := a.val
  have hma : (b : ZMod p) = a := ZMod.natCast_zmod_val a
  have hcop : b.Coprime p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have ha0 := hma.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h)
    exact ha ⟨0, by simp [ha0]⟩
  have hns : jacobiSym (repSum (x^m) b) p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (rep_one hx1 b), hma]
    exact ha
  have hz : z ≠ 0 := by
    intro heq
    have hpos := (rep_odd (show Odd (x^m) from hx.pow) po).pos
    simp [he, heq] at hpos
  have ht := (geom_quotient_character hx hm po hc hcop).symm
  have hn : jacobiSym (repSum (x^m) b) (repSum x p) ≠ 0 := by
    rw [← ht, geom_character (show Odd (x^m) from hx.pow) p po b hcop]
    split
    · exact jacobiSym.ne_zero (by rw [Int.gcd_natCast_natCast]; exact hcop)
    · decide
  rw [he, jacobiSym.mul_right' _ (mul_ne_zero hp.ne_zero (pow_ne_zero 2 hz))
     (rep_odd hx po).pos.ne',
     jacobiSym.mul_right' _ hp.ne_zero (pow_ne_zero 2 hz), hns, jacobiSym.pow_right] at ht
  have hf := mul_right_cancel₀ hn (ht.trans (one_mul _).symm)
  have hnonneg := Int.sq_nonneg (jacobiSym (repSum (x^m) b) z)
  omega


def blockProduct (x p : ℕ) (ds : List ℕ) := (ds.map (fun d => repSum (x^d) p)).prod

theorem product_character {x m p b : ℕ} (hx : Odd x) (hm : Odd m)
    (hp : Odd p) (hc : m.Coprime p) (hb : b.Coprime p)
    (ds : List ℕ) (hd : ∀ d ∈ ds, d ∣ m) :
    blockProduct x p ds ≠ 0 ∧
    jacobiSym (repSum (x^m) b) (blockProduct x p ds) =
      jacobiSym (repSum (x^m) b) (repSum (x^m) p) ^ ds.length := by
  induction ds with
  | nil => simp [blockProduct]
  | cons d ds ih =>
    obtain ⟨hne, hi⟩ := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))
    have hpos := (rep_odd (show Odd (x^d) from hx.pow) hp).pos.ne'
    have hd0 : blockProduct x p (d :: ds) = repSum (x^d) p * blockProduct x p ds := by
      simp [blockProduct]
    have hs : jacobiSym (repSum (x^m) b) (repSum (x^d) p) =
          jacobiSym (repSum (x^m) b) (repSum (x^m) p) := by
      obtain ⟨e, he⟩ := hd d (by simp)
      have heo : Odd e := by
        by_contra hh
        exact (Nat.not_even_iff_odd.mpr hm) (he.symm ▸ (Nat.not_odd_iff_even.mp hh).mul_left d)
      have hec : e.Coprime p := hc.of_dvd_left ⟨d, by rw [he, mul_comm]⟩
      rw [he, pow_mul]
      exact geom_quotient_character hx.pow heo hp hec hb
    rw [hd0, jacobiSym.mul_right' _ hpos hne, hs, hi, List.length_cons, pow_succ']
    exact ⟨mul_ne_zero hpos hne, rfl⟩

theorem no_product_twist {x m p z : ℕ} (hx : Odd x)
    (hp : p.Prime) (hp2 : p ≠ 2) (hm : Odd m) (hc : m.Coprime p)
    (hx1 : x^m ≡ 1 [MOD p])
    (A B : List ℕ) (ha' : ∀ d ∈ A, d ∣ m) (hb' : ∀ d ∈ B, d ∣ m)
    (hlen : A.length = B.length)
    (he : blockProduct x p A = p*z^2 * blockProduct x p B) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]
    exact hp2)
  have po := hp.odd_of_ne_two hp2
  let b := a.val
  have hma : (b : ZMod p) = a := ZMod.natCast_zmod_val a
  have hcop : b.Coprime p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have ha0 := hma.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h)
    exact ha ⟨0, by simp [ha0]⟩
  have hns : jacobiSym (repSum (x^m) b) p = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (rep_one hx1 b), hma]
    exact ha
  obtain ⟨hnA, hA⟩ := product_character hx hm po hc hcop A ha'
  obtain ⟨hnB, hB⟩ := product_character hx hm po hc hcop B hb'
  have hz : z ≠ 0 := by
    intro heq
    simp [he, heq] at hnA
  have hn : jacobiSym (repSum (x^m) b) (blockProduct x p B) ≠ 0 := by
    rw [hB, geom_character (show Odd (x^m) from hx.pow) p po b hcop]
    apply pow_ne_zero
    split
    · exact jacobiSym.ne_zero (by rw [Int.gcd_natCast_natCast]; exact hcop)
    · decide
  rw [hlen, ← hB, he, jacobiSym.mul_right' _ (mul_ne_zero hp.ne_zero (pow_ne_zero 2 hz))
     hnB, jacobiSym.mul_right' _ hp.ne_zero (pow_ne_zero 2 hz), hns, jacobiSym.pow_right] at hA
  have hf := mul_right_cancel₀ hn (hA.trans (one_mul _).symm)
  have hnonneg := Int.sq_nonneg (jacobiSym (repSum (x^m) b) z)
  omega

#print axioms geom_character
#print axioms geom_product
#print axioms geom_quotient_character
#print axioms no_prime_twist
#print axioms product_character
#print axioms no_product_twist
end A402459.CyclotomicTwist
