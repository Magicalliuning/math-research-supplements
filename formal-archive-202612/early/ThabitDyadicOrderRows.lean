import ThabitOrderGrid

/-! Two short exponent relations can rule out a common prime factor with a Mersenne
number. The checker verifies both congruences explicitly, so its soundness is
independent of the Euclidean algorithm used to select the relations. -/
namespace ThabitDyadicOrderRows
open ThabitMersenneOrderGap (collision)
open ThabitLogarithmicEscape (product)

private abbrev Row := ℕ × ℤ

private def rows (cut : ℕ) : ℕ → Row → Row → Row × Row
  | 0, x, y => (x,y)
  | k+1, x, y => if y.1≤cut then (x,y) else
      rows cut k y (x.1%y.1,x.2-(x.1/y.1:ℕ)*y.2)

private def valid (e m : ℕ) (r : Row) :=
  if r.2≥0 then r.1 % m == (e*r.2.natAbs) % m else (r.1+e*r.2.natAbs) % m == 0 % m

private def value (a : ℕ) (r : Row) :=
  if r.2≥0 then 2^r.1*a^r.2.natAbs-1 else ThabitOrderGrid.spread (2^r.1) (a^r.2.natAbs)

private theorem dvd_value {a e m p : ℕ} (ha : 0<a) (hit : p∣a*2^e-1) (ret : 2^m≡1 [MOD p])
    {r : Row} (ok : valid e m r = true) : p∣value a r := by
  by_cases sign : r.2≥0
  · simp only [valid,value,if_pos sign,beq_iff_eq] at ok ⊢
    exact ThabitOrderRelation.positive ha hit ret ok
  · simp only [valid,value,if_neg sign,beq_iff_eq] at ok ⊢
    have h := ThabitOrderRelation.negative ha hit ret ok
    exact dvd_add h.symm.dvd' h.dvd'

private def pass (a e m : ℕ) :=
  let (x,y) := rows m.sqrt 48 (m,0) (e%m,1)
  valid e m x && valid e m y && (value a x).gcd (value a y) == 1

private theorem no_member {a e m p : ℕ} (ha : 0<a) (hp : p.Prime) (ok : pass a e m = true)
    (ret : 2^m≡1 [MOD p]) : ¬p∣a*2^e-1 := by
  intro hit
  unfold pass at ok
  cases h : rows m.sqrt 48 (m,0) (e%m,1) with
  | mk x y =>
    rw [h] at ok
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact hp.not_dvd_one (ok.2 ▸ Nat.dvd_gcd (dvd_value ha hit ret ok.1.1) (dvd_value ha hit ret ok.1.2))

private def test (n m : ℕ) := pass 3 (n-1) m && pass 3 n m && pass 9 (2*n-1) m

private theorem no_at {n m : ℕ} (ok : test n m=true) : ¬collision n m := by
  rintro ⟨p,hp,hit,ret⟩
  change p ∣ ((3*2^(n-1)-1)*(3*2^n-1))*(9*2^(2*n-1)-1) at hit
  simp only [test,Bool.and_eq_true] at ok
  rcases hp.dvd_mul.mp hit with h|h
  · exact (hp.dvd_mul.mp h).elim (no_member (by decide) hp ok.1.1 ret) (no_member (by decide) hp ok.1.2 ret)
  · exact no_member (by decide) hp ok.2 ret h

def block (n start : ℕ) : ℕ → Bool
  | 0 => test n start
  | h+1 => block n start h && block n (start+2^h) h

theorem no_in_block {n start h : ℕ} (ok : block n start h=true) {m : ℕ} (lo : start ≤ m)
    (hi : m < start+2^h) : ¬collision n m := by
  induction h generalizing start with
  | zero => have eq : m=start := by simp only [pow_zero] at hi; omega
            exact eq ▸ no_at ok
  | succ h ih =>
    simp only [block,Bool.and_eq_true] at ok
    rw [pow_succ] at hi
    by_cases left : m < start+2^h
    · exact ih ok.1 lo left
    · exact ih ok.2 (by omega) (by omega)

theorem from_upper_half {n B : ℕ} (upper : ∀ m, B/2 < m → m ≤ B → ¬collision n m)
    {j : ℕ} (pos : 0<j) (hi : j≤B) : ¬collision n j := by
  rintro ⟨p,hp,hit,ret⟩
  have eq := Nat.mod_add_div B j
  have small := Nat.mod_lt B pos
  have mult : j≤j*(B/j) := Nat.le_mul_of_pos_right _ (Nat.div_pos hi pos)
  apply upper (j*(B/j)) (by omega) (by omega)
  exact ⟨p,hp,hit,by simpa only [pow_mul,one_pow] using ret.pow (B/j)⟩

#print axioms no_in_block
#print axioms from_upper_half
end ThabitDyadicOrderRows
