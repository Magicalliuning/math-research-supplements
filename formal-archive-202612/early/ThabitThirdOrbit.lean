import ThabitPrimeDivisorOrbit

/-! A prime occurs in the third entry precisely when the order of 9 divides
that of 2 with odd quotient. This also separates primes usable only in the
linear entries from primes usable in the quadratic entry. -/
namespace ThabitThirdOrbit
open ThabitPrimeSieve (third)

private theorem centered {n p : ℕ} (hn : 0<n) : p ∣ third n ↔ (18:ZMod p)*4^(n-1)=1 := by
  have h : 9*2^(2*n-1)=18*4^(n-1) := by
    rw [show 2*n-1=2*(n-1)+1 by omega,pow_succ,pow_mul]; ring
  unfold third; rw [h]
  have pos : 0 < 18*4^(n-1) := by positivity
  rw [←Nat.modEq_iff_dvd' pos, Nat.ModEq.comm, ← ZMod.natCast_eq_natCast_iff]
  push_cast; rfl

private theorem finite {p : ℕ} [Fact p.Prime] {x : ℕ} (pos : 0<x) (lt : x<p) :
    0<orderOf (x:ZMod p) := by
  apply (isOfFinOrder_iff_pow_eq_one.mpr ⟨p-1,by omega,?_⟩).orderOf_pos
  apply ZMod.pow_card_sub_one_eq_one
  intro h; exact (Nat.not_le_of_lt lt) (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff ..).mp h))

/-- The third entry alone has an exact order test. -/
theorem occurs {p : ℕ} (hp : p.Prime) (big : 3<p) (N : ℕ) :
    (∃ n>max N 7, p ∣ third n) ↔ (18:ZMod p)^orderOf (4:ZMod p)=1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let b : ZMod p := 4
  let t := orderOf b
  have four : 4<p := by
    by_contra! h
    have eq : p=4 := by omega
    exact (by decide : ¬Nat.Prime 4) (eq ▸ hp)
  have pos : 0<t := finite (x:=4) (by decide) four
  constructor
  · rintro ⟨n,lo,h⟩
    have h1 := (centered (p:=p) (by omega : 0<n)).mp h
    have h2 := congrArg (fun x : ZMod p => x^t) h1
    simpa [t,b,mul_pow,pow_right_comm (a:=(4:ZMod p)) (n-1) (orderOf (4:ZMod p)),pow_orderOf_eq_one] using h2
  · intro power
    let _ : NeZero (orderOf b) := ⟨pos.ne'⟩
    obtain ⟨j,hj,heq⟩ := (IsPrimitiveRoot.orderOf b).eq_pow_of_pow_eq_one power
    change j<t at hj
    let e := (t-j)+t*(max N 7+1)
    have large : max N 7+1≤t*(max N 7+1) := Nat.le_mul_of_pos_left _ pos
    refine ⟨e+1,by dsimp [e]; omega,(centered (by omega : 0<e+1)).mpr ?_⟩
    change (18:ZMod p)*b^e=1
    rw [←heq,←pow_add,show j+e=t*(max N 7+2) by dsimp [e]; rw [Nat.mul_succ t (max N 7+1)]; omega,pow_mul]
    simp [t,pow_orderOf_eq_one]

private theorem half_character {F : Type*} [Field F] (b : F) {s : ℕ}
    (hs : 0<s) (half : orderOf b=2*s) : b^s = -1 := by
  have sq : (b^s)^2=1 := by rw [←pow_mul,Nat.mul_comm,←half,pow_orderOf_eq_one]
  exact (sq_eq_one_iff.mp sq).resolve_left (pow_ne_one_of_lt_orderOf hs.ne' (by omega))

/-- No discrete logarithm is needed: the order ratio must be an odd integer. -/
theorem occurs_iff_odd_quotient {p : ℕ} (hp : p.Prime) (big : 3<p) (N : ℕ) :
    (∃ n>max N 7, p ∣ third n) ↔ ∃ k : ℕ, Odd k ∧ orderOf (2:ZMod p) = orderOf (9:ZMod p)*k := by
  let _ : Fact p.Prime := ⟨hp⟩
  let t := orderOf (2:ZMod p)
  let s := orderOf (4:ZMod p)
  let g := orderOf (9:ZMod p)
  have pos : 0<t := finite (x:=2) (by decide) (by omega)
  have ninePos : 0<g := by
    apply (isOfFinOrder_iff_pow_eq_one.mpr ⟨p-1,by omega,?_⟩).orderOf_pos
    apply ZMod.pow_card_sub_one_eq_one
    have nz : (3:ZMod p)≠0 := by
      intro zero
      have dv : p∣3 := (ZMod.natCast_eq_zero_iff ..).mp (by simpa using zero)
      have := Nat.le_of_dvd (by decide : 0<3) dv; omega
    rw [show (9:ZMod p)=3^2 by norm_num]
    exact pow_ne_zero 2 nz
  have sEq : s=t/(t.gcd 2) := by
    dsimp [s,t]; rw [show (4:ZMod p)=(2:ZMod p)^2 by norm_num,orderOf_pow' (2:ZMod p) (by decide : (2:ℕ)≠0)]
  rw [occurs hp big N]
  change (18:ZMod p)^s=1 ↔ ∃ k, Odd k ∧ t=g*k
  rw [show (18:ZMod p)=2*9 by norm_num,mul_pow]
  rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right t 2) with d|d
  · have st : s=t := by simpa [d] using sEq
    have odd : ¬2∣t := by intro h; have v := Nat.dvd_gcd h (dvd_refl 2); rw [d] at v; omega
    rw [st,show (2:ZMod p)^t=1 from pow_orderOf_eq_one _,one_mul,←orderOf_dvd_iff_pow_eq_one]
    constructor
    · rintro ⟨k,hk⟩; refine ⟨k,?_,hk⟩; rw [Nat.odd_iff]; by_contra! bad
      have hk2 : 2∣k := by omega
      exact odd (hk ▸ dvd_mul_of_dvd_right hk2 _)
    · rintro ⟨k,_,hk⟩; exact ⟨k,hk⟩
  · have two := Nat.gcd_dvd_left t 2; rw [d] at two
    have half : 2*s=t := by rw [sEq,d,Nat.mul_div_cancel' two]
    have sp : 0<s := by omega
    rw [half_character (2:ZMod p) sp half.symm,neg_one_mul,neg_eq_iff_eq_neg]
    have minus : (-1:ZMod p)≠1 := by
      intro h; have z : (2:ZMod p)=0 := by linear_combination -h
      have dd : p∣2 := (ZMod.natCast_eq_zero_iff ..).mp (by simpa using z)
      have := Nat.le_of_dvd (by decide : 0<2) dd; omega
    constructor
    · intro h
      have ht : (9:ZMod p)^t=1 := by rw [←half,Nat.mul_comm,pow_mul,h]; norm_num
      obtain ⟨k,hk⟩ := orderOf_dvd_iff_pow_eq_one.mpr ht
      refine ⟨k,?_,hk⟩; rw [Nat.odd_iff]; by_contra! bad
      obtain ⟨j,hj⟩ : 2∣k := by omega
      have eq : s=g*j := by change t=g*k at hk; rw [hj] at hk; nlinarith only [half,hk]
      apply minus; rw [←h,eq,pow_mul,show (9:ZMod p)^g=1 from pow_orderOf_eq_one _,one_pow]
    · rintro ⟨k,odd,hk⟩
      have sq : ((9:ZMod p)^s)^2=1 := by rw [←pow_mul,Nat.mul_comm,half,hk,pow_mul,show (9:ZMod p)^g=1 from pow_orderOf_eq_one _,one_pow]
      apply (sq_eq_one_iff.mp sq).resolve_left
      intro prime; obtain ⟨j,hj⟩ := orderOf_dvd_iff_pow_eq_one.mpr prime
      change s=g*j at hj
      have eq : g*k=g*(2*j) := by rw [←hk,←half,hj]; ring
      have := Nat.eq_of_mul_eq_mul_left ninePos eq
      rw [Nat.odd_iff] at odd; omega

#print axioms occurs
#print axioms occurs_iff_odd_quotient
end ThabitThirdOrbit
