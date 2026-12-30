import A248036FixedWitness
import Mathlib.NumberTheory.SumTwoSquares

/-! For a fixed input of Sun's A248036, construct arbitrarily large witnesses
of the shape n*p². The finite input classification uses the remaining modulus
n/gcd(n,σ(n)²), the square roots of -1, and Dirichlet's theorem. -/

namespace A248036VaryingWitness

open A248036FixedWitness
private abbrev σ := ArithmeticFunction.sigma 1

def residual (n : ℕ) := n / n.gcd (σ n^2)
def Many (n : ℕ) : Prop := ∀ B : ℕ, ∃ p > B, p.Prime ∧ Witness n (n*p^2)

private theorem swapped {n p : ℕ} (hn : 0<n) (hp : p.Prime) :
    Witness n (n*p^2) ↔ Witness (n*p^2) n := by
  simp only [Witness,and_iff_right hn,and_iff_right (Nat.mul_pos hn (pow_pos hp.pos 2))]
  rw [add_comm (n*p^2) n,add_comm (ArithmeticFunction.sigma 1 (n*p^2)^2) _]

private theorem coprime_large {a p : ℕ} (ha : 0<a) (hp : p.Prime) (h : a<p) :
    a.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (fun d => (Nat.not_le_of_lt h) (Nat.le_of_dvd ha d))).symm

private theorem odd_of_dvd {a b : ℕ} (h : a ∣ b) (hb : Odd b) : Odd a :=
  Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr (fun ha =>
    (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr hb)) (ha.trans h)))

private theorem residual_pos {n : ℕ} (hn : 0<n) : 0<residual n :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n (σ n^2))) (Nat.gcd_pos_of_pos_left _ hn)

/-- Choose an arbitrarily large prime p from a unit residue z−1,
where z²=−1. The product (z−1)(−z−1)=2 is invertible at an odd modulus. -/
private theorem prime_roots {d : ℕ} (ho : Odd d) (hr : IsSquare (-1 : ZMod d)) (B : ℕ) :
    ∃ p > B, p.Prime ∧ d ∣ poly p := by
  have hd : 0 < d := by obtain ⟨j,hj⟩ := ho; omega
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨z,hz⟩ := hr
  have hu : IsUnit (2 : ZMod d) := by
    simpa using (ZMod.isUnit_iff_coprime 2 d).mpr (Nat.coprime_two_left.mpr ho)
  have eq : (z-1)*(-z-1) = 2 := by linear_combination hz
  have hunit : IsUnit (z-1) := isUnit_of_mul_isUnit_left (eq ▸ hu)
  obtain ⟨p,hl,hp,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit B
  refine ⟨p,hl,hp,(ZMod.natCast_eq_zero_iff (poly p) d).mp ?_⟩
  push_cast [poly]
  rw [he]
  linear_combination -hz

/-- d can be any odd modulus that supplies the remaining divisibility. -/
theorem many_of_modulus {n d : ℕ} (hn : 0<n) (hd : Odd d)
    (hr : IsSquare (-1 : ZMod d)) (hnd : n ∣ σ n^2*d) : Many n := by
  intro B
  obtain ⟨p,hl,hp,hdiv⟩ := prime_roots hd hr (max n B)
  have hc := coprime_large hn hp ((Nat.le_max_left n B).trans_lt hl)
  exact ⟨p,(Nat.le_max_right n B).trans_lt hl,hp,(swapped hn hp).mpr
    ((diagonal_iff hn hp hc).mpr (hnd.trans (Nat.mul_dvd_mul_left _ hdiv)))⟩

/-- An exact criterion for this shape of witnesses at a fixed positive input. -/
theorem many_iff {n : ℕ} (hn : 0<n) :
    Many n ↔ Odd (residual n) ∧ IsSquare (-1 : ZMod (residual n)) := by
  constructor
  · intro h
    obtain ⟨p,hpB,hp,hw⟩ := h (max n 2)
    have hc := coprime_large hn hp ((Nat.le_max_left n 2).trans_lt hpB)
    have hd : residual n ∣ poly p := (reduced_diagonal_iff hn hp hc).mp ((swapped hn hp).mp hw)
    have oddp := hp.odd_of_ne_two ((Nat.le_max_right n 2).trans_lt hpB).ne'
    have oddpoly : Odd (poly p) := by
      obtain ⟨k,hk⟩ := oddp
      exact ⟨2*(k+1)^2,by rw [poly,hk]; ring⟩
    have z := (ZMod.natCast_eq_zero_iff (poly p) (residual n)).mpr hd
    push_cast [poly] at z
    refine ⟨?_,(p:ZMod (residual n))+1,?_⟩
    · exact odd_of_dvd hd oddpoly
    · linear_combination -z
  · rintro ⟨ho,hr⟩ B
    obtain ⟨p,hl,hp,hdiv⟩ := prime_roots ho hr (max n B)
    have hc := coprime_large hn hp ((Nat.le_max_left n B).trans_lt hl)
    exact ⟨p,(Nat.le_max_right n B).trans_lt hl,hp,
      (swapped hn hp).mpr ((reduced_diagonal_iff hn hp hc).mpr hdiv)⟩

private theorem root_as_nat {d : ℕ} (hd : 0<d) :
    IsSquare (-1 : ZMod d) ↔ ∃ x : ℕ, d ∣ x^2+1 := by
  let : NeZero d := ⟨hd.ne'⟩
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z.val,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination -hz
  · rintro ⟨x,hx⟩
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hx
    push_cast at h
    exact ⟨(x:ZMod d),by linear_combination -h⟩

/-- x(x²+3)/2 lifts a square root of -1 to the square of any odd modulus. -/
theorem lift_odd_square {d : ℕ} (ho : Odd d) (hr : IsSquare (-1 : ZMod d)) :
    IsSquare (-1 : ZMod (d^2)) := by
  have hd : 0<d := by obtain ⟨k,hk⟩ := ho; omega
  obtain ⟨x,hx⟩ := (root_as_nat hd).mp hr
  have heven : 2 ∣ x*(x^2+3) := by
    rcases Nat.even_or_odd x with ⟨k,hk⟩|⟨k,hk⟩
    · exact ⟨k*(x^2+3),by rw [hk]; ring⟩
    · exact ⟨(2*k+1)*(2*k^2+2*k+2),by rw [hk]; ring⟩
  obtain ⟨y,hy⟩ := heven
  have id : 4*(y^2+1) = (x^2+1)^2*(x^2+4) := by
    have eq := congrArg (fun z : ℕ => z^2) hy
    nlinarith only [eq]
  have dv : d^2 ∣ (x^2+1)^2*(x^2+4) := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx 2) _
  rw [←id] at dv
  have cop : (d^2).Coprime 4 := ((Nat.coprime_two_right.mpr ho).pow_left 2).pow_right 2
  exact (root_as_nat (pow_pos hd 2)).mpr ⟨y,cop.dvd_mul_left.mp dv⟩

private theorem prime_power_roots {q : ℕ} (hq : q.Prime) (h4 : q%4=1) (k : ℕ) :
    IsSquare (-1 : ZMod (q^k)) := by
  let : Fact q.Prime := ⟨hq⟩
  have oddq := hq.odd_of_ne_two (by omega)
  induction k with
  | zero => rw [pow_zero]; exact ⟨0,Subsingleton.elim _ _⟩
  | succ e ih =>
    by_cases he : e=0
    · subst e
      rw [Nat.zero_add,pow_one]
      exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    · have dv : q^(e+1) ∣ (q^e)^2 := by
        rw [←pow_mul]
        exact pow_dvd_pow _ (by omega)
      exact ZMod.isSquare_neg_one_of_dvd dv (lift_odd_square (show Odd (q^e) from oddq.pow) ih)

/-- On positive moduli the odd square-root test is exactly a prime-divisor
test, including prime powers and repeated factors. -/
theorem root_and_odd_iff {d : ℕ} :
    (Odd d ∧ IsSquare (-1 : ZMod d)) ↔ ∀ q : ℕ, q.Prime → q ∣ d → q%4=1 := by
  constructor
  · rintro ⟨ho,hr⟩ q hq hv
    let : Fact q.Prime := ⟨hq⟩
    have neq := ZMod.exists_sq_eq_neg_one_iff.mp (ZMod.isSquare_neg_one_of_dvd hv hr)
    obtain ⟨k,hk⟩ := odd_of_dvd hv ho
    omega
  · intro good
    have oddd := Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h =>
      (by decide : ¬ 2%4=1) (good 2 Nat.prime_two h)))
    refine ⟨oddd,?_⟩
    clear oddd
    induction d using Nat.recOnPrimeCoprime with
    | zero => exact ((by decide : ¬2%4=1) (good 2 Nat.prime_two (dvd_zero _))).elim
    | prime_pow p e hp =>
      by_cases he : e=0
      · subst e
        rw [pow_zero]
        exact ⟨0,Subsingleton.elim _ _⟩
      · exact prime_power_roots hp (good p hp (dvd_pow_self _ he)) e
    | coprime a b _ _ hc ia ib =>
      exact ZMod.isSquare_neg_one_mul hc
        (ia (fun q hq hqa => good q hq (hqa.trans (dvd_mul_right _ _))))
        (ib (fun q hq hqb => good q hq (hqb.trans (dvd_mul_left _ _))))

theorem many_iff_prime_divisors {n : ℕ} (hn : 0<n) :
    Many n ↔ ∀ q : ℕ, q.Prime → q ∣ residual n → q%4=1 :=
  (many_iff hn).trans root_and_odd_iff

private theorem remaining_dvd {n v : ℕ} (hn : 0<n) (h : n ∣ σ n^2*v) : residual n ∣ v := by
  let s := σ n^2
  let g := n.gcd s
  have hg : 0<g := Nat.gcd_pos_of_pos_left s hn
  have cop : (n/g).Coprime (s/g) := Nat.coprime_div_gcd_div_gcd hg
  have en : g*(n/g)=n := by rw [mul_comm,Nat.div_mul_cancel (Nat.gcd_dvd_left n s)]
  have es : g*(s/g)=s := by rw [mul_comm,Nat.div_mul_cancel (Nat.gcd_dvd_right n s)]
  apply cop.dvd_mul_left.mp
  apply (Nat.mul_dvd_mul_iff_left hg).mp
  rw [en,←mul_assoc,es]
  exact h

/-- A primitive sum of two squares recovers the root from any multiple witness,
without assuming that the witness has the construction's special shape. -/
theorem root_of_multiple {n m : ℕ} (hn : 0<n) (hm : n ∣ m) (hw : Witness n m) :
    IsSquare (-1 : ZMod (residual n)) := by
  let t := (σ m).gcd (σ n)
  obtain ⟨u,v,hc,hu,hv⟩ := Nat.exists_coprime (σ m) (σ n)
  have eu : u*t = σ m := hu.symm
  have ev : v*t = σ n := hv.symm
  have e : t^2*(u^2+v^2) = σ m^2+σ n^2 := by
    calc
      _ = (u*t)^2+(v*t)^2 := by ring
      _ = _ := by rw [eu,ev]
  have hsum : n ∣ t^2*(u^2+v^2) := e ▸ (dvd_add hm (dvd_refl n)).trans hw.2
  have dt : t^2 ∣ σ n^2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 2
  have d := remaining_dvd hn (hsum.trans (Nat.mul_dvd_mul dt (dvd_refl (u^2+v^2))))
  exact ZMod.isSquare_neg_one_of_dvd d (ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl hc)

theorem large_multiple {n : ℕ} (hn : 0<n) (h : Many n) (B : ℕ) :
    ∃ m > B, n ∣ m ∧ Witness n m := by
  obtain ⟨p,hl,hp,hw⟩ := h B
  have hp2 : p ≤ p^2 := by nlinarith [Nat.mul_le_mul_left p hp.one_lt.le]
  have hm : p ≤ n*p^2 := by nlinarith [Nat.mul_le_mul_right (p^2) hn]
  exact ⟨n*p^2,hl.trans_le hm,dvd_mul_right _ _,hw⟩

theorem multiple_iff_many_of_odd_residual {n : ℕ} (hn : 0<n) (ho : Odd (residual n)) :
    (∃ m : ℕ, n ∣ m ∧ Witness n m) ↔ Many n := by
  constructor
  · rintro ⟨m,hm,hw⟩
    exact (many_iff hn).mpr ⟨ho,root_of_multiple hn hm hw⟩
  · intro h
    obtain ⟨m,_,hm,hw⟩ := large_multiple hn h 0
    exact ⟨m,hm,hw⟩

theorem multiple_iff_many_of_odd {n : ℕ} (hn : 0<n) (ho : Odd n) :
    (∃ m : ℕ, n ∣ m ∧ Witness n m) ↔ Many n :=
  multiple_iff_many_of_odd_residual hn (odd_of_dvd (show residual n ∣ n from
    ⟨n.gcd (σ n^2),(Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩) ho)

theorem primitive_two_squares {n x y : ℕ} (hn : 0<n) (ho : Odd n)
    (he : n=x^2+y^2) (hc : x.Coprime y) : Many n :=
  many_of_modulus hn ho (ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime he hc)
    (dvd_mul_left n _)

theorem prime_one_mod_four {q : ℕ} (hq : q.Prime) (h4 : q%4=1) : Many q := by
  let : Fact q.Prime := ⟨hq⟩
  have hne : q ≠ 2 := by omega
  exact many_of_modulus hq.pos (hq.odd_of_ne_two hne) (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
    (dvd_mul_left q _)

/-- The even inputs 2q include another infinite class. -/
theorem twice_prime_one_mod_four {q : ℕ} (hq : q.Prime) (h4 : q%4=1) : Many (2*q) := by
  let : Fact q.Prime := ⟨hq⟩
  have hne : q ≠ 2 := by omega
  have oddq := hq.odd_of_ne_two hne
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr oddq
  apply many_of_modulus (Nat.mul_pos (by decide) hq.pos) oddq (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
  have sq : σ q = 1+q := by
    simpa [Finset.sum_range_succ] using ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hq
  have s2 : σ 2 = 3 := by decide +kernel
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,s2,sq]
  obtain ⟨k,hk⟩ := oddq
  exact ⟨18*(k+1)^2,by rw [hk];ring⟩

/-- This obstruction excludes *all* witnesses sharing the indicated prime. -/
theorem excludes_shared_prime {q n m : ℕ} (hq : q.Prime) (h4 : q%4=3)
    (hn : q ∣ n) (hs : ¬q ∣ σ n) (hw : Witness n m) : ¬q ∣ m := by
  intro hm
  let : Fact q.Prime := ⟨hq⟩
  have dv : q ∣ σ m^2+σ n^2 := (dvd_add hm hn).trans hw.2
  have hv := (ZMod.natCast_eq_zero_iff (σ m^2+σ n^2) q).mpr dv
  push_cast at hv
  have nz : (σ n : ZMod q) ≠ 0 := fun h => hs ((ZMod.natCast_eq_zero_iff _ _).mp h)
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' nz (eq_neg_of_add_eq_zero_left hv) h4

theorem prime_multiple_iff {q : ℕ} (hq : q.Prime) :
    (∃ m : ℕ, q ∣ m ∧ Witness q m) ↔ q%4 ≠ 3 := by
  constructor
  · rintro ⟨m,hm,hw⟩ h3
    have sq : σ q = 1+q := by
      simpa [Finset.sum_range_succ] using ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hq
    have hs : ¬ q ∣ σ q := by
      rw [sq,Nat.dvd_add_left (dvd_refl q)]
      exact fun h => (Nat.not_le_of_lt hq.one_lt) (Nat.le_of_dvd (by decide) h)
    exact excludes_shared_prime hq h3 (dvd_refl _) hs hw hm
  · intro h3
    by_cases h2 : q=2
    · subst q
      exact ⟨32,by decide,by unfold Witness; decide +kernel⟩
    have h4 : q%4=1 := by have := hq.eq_two_or_odd.resolve_left h2; omega
    obtain ⟨p,_,_,h⟩ := prime_one_mod_four hq h4 0
    exact ⟨q*p^2,dvd_mul_right _ _,h⟩

end A248036VaryingWitness

#print axioms A248036VaryingWitness.many_of_modulus
#print axioms A248036VaryingWitness.many_iff
#print axioms A248036VaryingWitness.lift_odd_square
#print axioms A248036VaryingWitness.root_and_odd_iff
#print axioms A248036VaryingWitness.many_iff_prime_divisors
#print axioms A248036VaryingWitness.root_of_multiple
#print axioms A248036VaryingWitness.large_multiple
#print axioms A248036VaryingWitness.multiple_iff_many_of_odd_residual
#print axioms A248036VaryingWitness.multiple_iff_many_of_odd
#print axioms A248036VaryingWitness.primitive_two_squares
#print axioms A248036VaryingWitness.prime_one_mod_four
#print axioms A248036VaryingWitness.twice_prime_one_mod_four
#print axioms A248036VaryingWitness.excludes_shared_prime
#print axioms A248036VaryingWitness.prime_multiple_iff
