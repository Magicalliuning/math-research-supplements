import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import BealOddPrimeSplit
import BealOddPrimeGap

namespace BealOddPrimeHeight

/-- Each block of `w` powers at least doubles the ratio if `w*d ≥ t`. -/
private theorem blocks {t a d w n m : ℕ} (ht : 0 < t) (hd : 0 < d) (hw : 0 < w)
    (gap : t+d ≤ a) (length : t ≤ w*d) (upper : a^n ≤ 2^m*t^n) : n ≤ m*w := by
  have double : 2*t^w ≤ a^w := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    have bern := pow_add_mul_le_add_pow (Nat.zero_le t) (Nat.zero_le (2*t+d)) (k+1)
    simp only [Nat.add_sub_cancel, Nat.cast_id] at bern
    apply le_trans _ (bern.trans (Nat.pow_le_pow_left gap (k+1)))
    rw [pow_succ t k]
    nlinarith only [Nat.mul_le_mul_left (t^k) length]
  by_contra! h
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h.le
  have bulk : 2^m*t^(m*w) ≤ a^(m*w) := by
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm w m] using Nat.pow_le_pow_left double m
  have tail := Nat.pow_lt_pow_left (show t < a by omega) (show j ≠ 0 by omega)
  have strict := Nat.mul_lt_mul_of_le_of_lt bulk tail (Nat.pow_pos (by omega : 0 < a))
  rw [hj,pow_add,pow_add] at upper
  nlinarith only [strict,upper]

private theorem residue {t m : ℕ} (ht : 0 < t)
    (support : ∀ q : ℕ, q.Prime → q ∣ t → m ∣ q-1) : Nat.ModEq m t 1 := by
  induction t using induction_on_primes with
  | zero => omega
  | one => rfl
  | prime_mul q a hq ih =>
    have h1 : Nat.ModEq m 1 q := (Nat.modEq_iff_dvd' hq.one_lt.le).mpr
      (support q hq (dvd_mul_right q a))
    have h2 := ih (Nat.pos_of_mul_pos_left ht) (fun l hl hd =>
      support l hl (hd.trans (dvd_mul_left a q)))
    simpa using h1.symm.mul h2

private theorem size_and_gap {s t p : ℕ} (hp : p.Prime) (ht : 1 < t)
    (support : ∀ q : ℕ, q.Prime → q ∣ t → 2*p ∣ q-1) (lt : t < s^(p-1)) :
    2*p < t ∧ t+(p-1) ≤ s^(p-1) := by
  have rt := residue (by omega : 0 < t) support
  have dt := rt.symm.dvd'
  have large := Nat.le_of_dvd (by omega : 0 < t-1) dt
  have rt' : Nat.ModEq p t 1 := rt.of_dvd (dvd_mul_left p 2)
  refine ⟨by omega, ?_⟩
  by_cases div : p ∣ s
  · have d : p ∣ s^(p-1) := div.trans (dvd_pow_self s hp.pred_pos.ne')
    have zero := Nat.modEq_zero_iff_dvd.mpr d
    have r : Nat.ModEq p (s^(p-1)+1) 1 := by simpa using zero.add (Nat.ModEq.refl (n := p) 1)
    have dd := (rt'.trans r.symm).dvd'
    have := Nat.le_of_dvd (show 0 < s^(p-1)+1-t by omega) dd
    omega
  · have r := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr div).symm
    have dd := (rt'.trans r.symm).dvd'
    have := Nat.le_of_dvd (show 0 < s^(p-1)-t by omega) dd
    omega

private theorem archimedean {u v s t h p n : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hp : 1 < p) (hn : 0 < n) (hh : 0 < h) (linear : (u+v)*h = s^n)
    (product : (u+v)*(h*t^n) = u^p+v^p) :
    t < s^(p-1) ∧ (s^(p-1))^n ≤ (2^(p-1)*h^p)*t^n := by
  let l := u+v
  have lp : 0 < l := by dsimp [l]; omega
  have factor : l*h*t^n = u^p+v^p := (Nat.mul_assoc ..).trans product
  have key : l*h*(s^(p-1))^n = (l*h)^p := by
    rw [show (s^(p-1))^n = (s^n)^(p-1) by simp only [← pow_mul, Nat.mul_comm n (p-1)]]
    rw [← linear, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have pw (x : ℕ) : x^p = x^(p-1)*x := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have strict : u^p+v^p < l^p := by
    rw [pw u,pw v,pw l]
    change _ < l^(p-1)*(u+v)
    rw [mul_add]
    apply Nat.add_lt_add
    · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by dsimp [l]; omega) (by omega)) hu
    · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by dsimp [l]; omega) (by omega)) hv
  constructor
  · apply (Nat.pow_lt_pow_iff_left hn.ne').mp
    apply Nat.lt_of_mul_lt_mul_left (a := l*h)
    rw [key, factor]
    exact strict.trans_le (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hh) p)
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos lp hh)
    calc
      l*h*(s^(p-1))^n = l^p*h^p := key.trans (mul_pow ..)
      _ ≤ (2^(p-1)*(u^p+v^p))*h^p := Nat.mul_le_mul_right _ (add_pow_le (Nat.zero_le u) (Nat.zero_le v) p)
      _ = l*h*((2^(p-1)*h^p)*t^n) := by rw [← factor]; ring

/-- The normalized linear and cyclotomic factors force a bound independent
of the common prime exponent. -/
theorem strict_bound_of_split {u v c p n s t : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hp : p.Prime) (ho : Odd p) (hn : 0 < n) (eqn : u^p+v^p = c^n) (ct : c = s*t)
    (ht : 1 < t) (support : ∀ q : ℕ, q.Prime → q ∣ t → 2*p ∣ q-1)
    (lin : (u+v)*(if p ∣ u+v then p else 1) = s^n)
    (prod : (u+v)*((if p ∣ u+v then p else 1)*t^n) = c^n) :
    n < c ∧ n^p < p^p*c^(p-1) := by
  let h := if p ∣ u+v then p else 1
  have hpos : 0 < h := by dsimp [h]; split <;> first | exact hp.pos | decide
  obtain ⟨lt,near⟩ := archimedean hu hv hp.one_lt hn hpos lin (prod.trans eqn.symm)
  obtain ⟨tlarge,gap⟩ := size_and_gap hp ht support lt
  let d := p-1
  let w := t/d+1
  have dp : 0 < d := hp.pred_pos
  have wp : 0 < w := Nat.succ_pos _
  have sizing : t ≤ w*d ∧ w*d ≤ t+d := by
    have e := Nat.div_add_mod t d
    have r := Nat.mod_lt t dp
    dsimp [w]; rw [add_mul,one_mul,Nat.mul_comm (t/d) d]
    omega
  have base : 1 < s := by
    by_contra! bad
    have small := Nat.pow_le_pow_left bad (p-1)
    simp only [one_pow] at small
    omega
  rw [ct]
  have power_bound (len : n < p*t) : n^p < p^p*(s*t)^(p-1) := by
    have tbound : t^p < (s*t)^(p-1) := calc
      t^p = t*t^(p-1) := by rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
      _ < s^(p-1)*t^(p-1) := Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (by omega))
      _ = _ := (mul_pow ..).symm
    calc n^p < (p*t)^p := Nat.pow_lt_pow_left len hp.ne_zero
         _ = p^p*t^p := mul_pow ..
         _ < _ := Nat.mul_lt_mul_of_pos_left tbound (Nat.pow_pos hp.pos)
  by_cases div : p ∣ u+v
  · simp only [if_pos div] at lin
    dsimp only [h] at near
    rw [if_pos div] at near
    have ps : p ∣ s := hp.dvd_of_dvd_pow (lin ▸ dvd_mul_left p (u+v))
    have psle := Nat.le_of_dvd (by omega : 0 < s) ps
    have len := BealOddPrimeGap.ramified hp ho (le_refl p) tlarge gap near
    exact ⟨len.trans_le (Nat.mul_le_mul_right t psle), power_bound len⟩
  · simp only [h, if_neg div, one_pow, mul_one] at near
    have nb := blocks (by omega : 0 < t) dp wp gap sizing.1 near
    have bs := Nat.mul_le_mul_right t (show 2 ≤ s by omega)
    rw [Nat.mul_comm d w] at nb
    have small : d < t := by dsimp [d]; omega
    have len : n < 2*t := by omega
    exact ⟨len.trans_le bs, power_bound (len.trans_le (Nat.mul_le_mul_right t hp.two_le))⟩

private theorem base_growth {u v c p n s : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hp : p.Prime) (ho : Odd p) (hn : 2 < n) (eqn : u^p+v^p = c^n)
    (lin : (u+v)*(if p ∣ u+v then p else 1) = s^n) : 2^(2*p+1) ≤ c^3 := by
  have lin_large : 2^n ≤ u+v := by
    by_cases pd : p ∣ u+v
    · rw [if_pos pd] at lin
      have ps := hp.dvd_of_dvd_pow (lin ▸ dvd_mul_left p (u+v))
      have sp : 0 < s := by
        by_contra! bad
        have e : s=0 := by omega
        rw [e,zero_pow (by omega : n ≠ 0)] at lin
        have := Nat.mul_pos (by omega : 0 < u+v) hp.pos
        omega
      have order := Nat.le_of_dvd sp ps
      have p3 : 3 ≤ p := by have := Nat.odd_iff.mp ho; have := hp.two_le; omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
      have lo : 2^(3+k) ≤ p^(2+k) := by
        rw [pow_add,pow_add]
        exact Nat.mul_le_mul ((by decide : 2^3 ≤ 3^2).trans (Nat.pow_le_pow_left p3 2))
          (Nat.pow_le_pow_left hp.two_le k)
      apply lo.trans
      apply Nat.le_of_mul_le_mul_right _ hp.pos
      rw [← pow_succ, show 2+k+1=3+k by omega, lin]
      exact Nat.pow_le_pow_left order _
    · simp only [if_neg pd,mul_one] at lin
      have ss : 2 ≤ s := by
        by_contra! h
        have small := Nat.pow_le_pow_left (show s≤1 by omega) n
        simp only [one_pow,← lin] at small
        omega
      exact lin ▸ Nat.pow_le_pow_left ss n
  have convex := add_pow_le (Nat.zero_le u) (Nat.zero_le v) p
  rw [eqn] at convex
  have both := (Nat.pow_le_pow_left lin_large p).trans convex
  let d := p-1
  have dp : d+1=p := Nat.sub_add_cancel hp.one_lt.le
  have ex : 3*d+(2*p+1)*n ≤ n*p*3 := by
    nlinarith only [Nat.mul_le_mul_right d (show 3≤n by omega),congrArg (· * n) dp]
  apply (Nat.pow_le_pow_iff_left (by omega : n ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left (c := 2^(3*d)) _ (by positivity)
  calc 2^(3*d)*(2^(2*p+1))^n = 2^(3*d+(2*p+1)*n) := by rw [← pow_mul, ← pow_add]
       _ ≤ 2^(n*p*3) := Nat.pow_le_pow_right (by decide) ex
       _ = ((2^n)^p)^3 := by simp only [← pow_mul, Nat.mul_assoc]
       _ ≤ (2^d*c^n)^3 := Nat.pow_le_pow_left both 3
       _ = 2^(3*d)*(c^3)^n := by rw [mul_pow]; simp only [← pow_mul, Nat.mul_comm d 3, Nat.mul_comm n 3]

/-- Both exponents of the normalized sum are bounded once `c` is fixed. -/
theorem bounds {u v c p n : ℕ} (hu : 0 < u) (hv : 0 < v) (cop : u.Coprime v)
    (hp : p.Prime) (ho : Odd p) (hn : 2 < n) (eqn : u^p+v^p = c^n) :
    n < c ∧ n^p < p^p*c^(p-1) ∧ 2^(2*p+1) ≤ c^3 ∧ 2*p < c := by
  obtain ⟨s,t,lin,prod,ct,ht,support,q,hq,qc,dq⟩ := BealOddPrimeSplit.split hu hv cop hp ho hn eqn
  have cp : 0 < c := by
    by_contra! h
    have z : c=0 := by omega
    rw [z,zero_pow (by omega : n ≠ 0)] at eqn
    have := Nat.pow_pos (n := p) hu
    omega
  have qsize := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1) dq
  have qc' := Nat.le_of_dvd cp qc
  obtain ⟨linear_bound,power_bound⟩ := strict_bound_of_split hu hv hp ho (by omega) eqn ct ht support lin prod
  exact ⟨linear_bound, power_bound, base_growth hu hv hp ho hn eqn lin, by omega⟩

/-- Cover unequal original input exponents as soon as the same odd prime
divides both. Absorbing their respective quotients into the bases preserves coprimality. -/
theorem original {a b c x y z p : ℕ} (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b)
    (hp : p.Prime) (ho : Odd p) (px : p ∣ x) (py : p ∣ y) (hz : 2 < z)
    (eqn : a^x+b^y = c^z) : z < c ∧ z^p < p^p*c^(p-1) ∧ 2^(2*p+1) ≤ c^3 ∧ 2*p < c := by
  obtain ⟨i,rfl⟩ := px
  obtain ⟨j,rfl⟩ := py
  apply bounds (Nat.pow_pos (n := i) ha) (Nat.pow_pos (n := j) hb) ((cop.pow_left i).pow_right j) hp ho hz
  simpa only [← pow_mul, Nat.mul_comm i p, Nat.mul_comm j p] using eqn

#print axioms original

/-- Below `2^p` the linear factor is determined exactly, and the output
base has precisely one factor of two. -/
theorem small_output {u v c p n : ℕ} (hu : 0 < u) (hv : 0 < v) (cop : u.Coprime v)
    (hp : p.Prime) (ho : Odd p) (hn : 2 < n) (eqn : u^p+v^p = c^n) (hc : c ≤ 2^p) :
    u+v = 2^n ∧ c % 4 = 2 ∧ c < 2^p := by
  obtain ⟨s,t,lin,prod,ct,ht,support,_⟩ := BealOddPrimeSplit.split hu hv cop hp ho hn eqn
  let h := if p ∣ u+v then p else 1
  have hh : 0 < h := by dsimp [h]; split <;> first | exact hp.pos | decide
  obtain ⟨lt,_⟩ := archimedean hu hv hp.one_lt (by omega) hh lin (prod.trans eqn.symm)
  obtain ⟨tl,_⟩ := size_and_gap hp ht support lt
  have ss : 2 ≤ s := by
    by_contra! bad
    have b := Nat.pow_le_pow_left (show s ≤ 1 by omega) (p-1)
    simp only [one_pow] at b
    omega
  have p5 : 5 ≤ p := by
    have sm := Nat.mul_le_mul_right t ss
    have := hp.two_le
    have := Nat.odd_iff.mp ho
    by_contra! bad
    have e : p=3 := by omega
    subst p
    norm_num at hc
    omega
  have short : u+v < 2^(n+1) := by
    by_contra! big
    have convex := add_pow_le (Nat.zero_le u) (Nat.zero_le v) p
    rw [eqn] at convex
    have b := ((Nat.pow_le_pow_left big p).trans convex).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc n))
    rw [pow_succ (2 : ℕ) n, mul_pow, ← pow_mul, Nat.mul_comm n p, pow_mul] at b
    have strict := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (show p-1 < p by have := hp.pos; omega)
    nlinarith only [b,Nat.mul_lt_mul_of_pos_left strict (Nat.pow_pos (by positivity : 0 < 2^p) (n := n))]
  have pd : ¬ p ∣ u+v := by
    intro div
    rw [if_pos div] at lin
    have ps := hp.dvd_of_dvd_pow (lin ▸ dvd_mul_left p (u+v))
    have psle := Nat.le_of_dvd (by omega : 0 < s) ps
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    have low : 2^(3+k+1) ≤ p^(2+k) := by
      rw [show 3+k+1=4+k by omega, pow_add, pow_add]
      exact Nat.mul_le_mul ((by decide : 2^4 ≤ 5^2).trans (Nat.pow_le_pow_left p5 2))
        (Nat.pow_le_pow_left hp.two_le k)
    have scaled := Nat.mul_le_mul_right p low
    rw [← pow_succ, show 2+k+1=3+k by omega] at scaled
    exact short.not_ge (Nat.le_of_mul_le_mul_right
      (scaled.trans ((Nat.pow_le_pow_left psle _).trans lin.symm.le)) hp.pos)
  simp only [if_neg pd, mul_one] at lin
  have s2 : s=2 := by
    by_contra! ne
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    have low : 2^(3+k+1) ≤ s^(3+k) := by
      rw [show 3+k+1=4+k by omega, pow_add, pow_add]
      exact Nat.mul_le_mul ((by decide : 2^4 ≤ 3^3).trans (Nat.pow_le_pow_left (by omega : 3 ≤ s) 3))
        (Nat.pow_le_pow_left ss k)
    exact short.not_ge (lin ▸ low)
  subst s
  have rt : Nat.ModEq 2 t 1 := (residue (by omega : 0 < t) support).of_dvd (dvd_mul_right 2 p)
  change t%2=1%2 at rt
  have strict := Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < (2:ℕ))
  rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le] at strict
  exact ⟨lin, by omega, ct ▸ strict⟩

#print axioms small_output
end BealOddPrimeHeight
