import ThabitJointCertificate
import ThabitPeriodBound

/-! Factored short exponents in the third member of Thābit's rule. -/
namespace ThabitFermatFactors

/-- If both factors are one modulo `2*L`, the special quadratic shape bounds `L`
in terms of its cofactor `b` in `p+2`. -/
private theorem factor_bound {p b L i j : ℕ} (hL : 0 < L) (hi : 0 < i) (hj : 0 < j)
    (hshape : p+2=b*L) (he : (2*L*i+1)*(2*L*j+1)=2*p*(p+2)+1) :
    2*L ≤ b^2+4*b+1 := by
  have hb : 0 < b := by by_contra! h; simp [show b=0 by omega] at hshape
  have eq : L*b^2 = L*(2*(i*j))+i+j+2*b := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*L by omega)
    suffices H : 2*L*(L*b^2)+1=2*L*(L*(2*(i*j))+i+j+2*b)+1 by omega
    calc
      2*L*(L*b^2)+1 = 2*(p+2)^2+1 := by rw [hshape]; ring
      _ = 2*p*(p+2)+1+4*(p+2) := by ring
      _ = 2*L*(L*(2*(i*j))+i+j+2*b)+1 := by rw [←he,hshape]; ring
  have ltij : 2*(i*j) < b^2 := by
    by_contra! h
    have hu := Nat.mul_le_mul_left L h
    omega
  have step := Nat.mul_le_mul_left L (Nat.succ_le_of_lt ltij)
  rw [Nat.mul_succ] at step
  have sum : i+j ≤ i*j+1 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    simp only [Nat.succ_mul,Nat.mul_succ,Nat.succ_eq_add_one]; omega
  omega

private theorem order_factor {d L : ℕ} {x : ZMod d} (hd : d.Prime) (hdOdd : Odd d)
    (hL : L.Prime) (hLOdd : Odd L) (hx : x^L=1) (hx' : x≠1) : d ≡ 1 [MOD 2*L] := by
  let _ : Fact d.Prime := ⟨hd⟩
  let _ : Fact L.Prime := ⟨hL⟩
  have h0 : x≠0 := by rintro rfl; simp [zero_pow hL.ne_zero] at hx
  have div : L ∣ d-1 := by rw [←orderOf_eq_prime hx hx']; exact ZMod.orderOf_dvd_card_sub_one h0
  obtain ⟨t,ht⟩ := hdOdd
  exact ((Nat.modEq_iff_dvd' hd.pos).mpr (hLOdd.coprime_two_left.mul_dvd_of_dvd_of_dvd
    (show 2∣d-1 from ⟨t, by omega⟩) div)).symm

private theorem param_of_one {v L : ℕ} (hv : 1 < v) (h : v ≡ 1 [MOD 2*L]) :
    ∃ i, 0 < i ∧ v=2*L*i+1 := by
  obtain ⟨i,hi⟩ := h.symm.dvd'
  refine ⟨i,?_,by omega⟩
  by_contra! h; simp [show i=0 by omega] at hi; omega

/-- For an exceptional composite every prime divisor divides `a^(2*b)-1` if
`p+2=b*L` with prime `L` above the quadratic threshold. -/
theorem short_power_at_all_factors {p b L a : ℕ} (hp : p.Prime) (hbig : 5 ≤ p)
    (hL : L.Prime) (hshape : p+2=b*L) (hbound : b^2+4*b+1 < 2*L) (ha : 0 < a) :
    let r := 2*p*(p+2)+1
    (a:ZMod r)^(r-1)=1 → ¬r.Prime → ∀ d, d.Prime → d∣r → (a:ZMod d)^(2*b)=1 := by
  let r := 2*p*(p+2)+1
  change (a:ZMod r)^(r-1)=1 → ¬r.Prime → ∀ d : ℕ, d.Prime → d∣r → (a:ZMod d)^(2*b)=1
  intro hf hc d hd hdr
  have short := ThabitJointCertificate.third_fermat_exception hp hbig ha hf hc
  let f := ZMod.castHom hdr (ZMod d)
  have hs : (a:ZMod d)^(2*(p+2))=1 := by simpa only [map_pow,map_natCast,map_one] using congrArg f short
  by_contra hne
  have oddR : Odd r := ⟨p*(p+2),by dsimp [r]; ring⟩
  have oddD := Nat.coprime_two_left.mp (oddR.coprime_two_left.of_dvd_right hdr)
  have bpos : 0 < b := by by_contra! h; simp [show b=0 by omega] at hshape
  have oddL := hL.odd_of_ne_two (by rintro rfl; nlinarith only [hbound,bpos])
  have hx : ((a:ZMod d)^(2*b))^L=1 := by rw [←pow_mul, Nat.mul_assoc,←hshape]; exact hs
  have dm := order_factor hd oddD hL oddL hx hne
  obtain ⟨u,hu⟩ := hdr
  have up : 1 < u := by
    by_contra! h
    rcases (show u=0 ∨ u=1 by omega) with h0 | h1
    · rw [h0,mul_zero] at hu; dsimp [r] at hu; omega
    · rw [h1,mul_one] at hu; exact hc (hu ▸ hd)
  have rm : r ≡ 1 [MOD 2*L] := by
    dsimp [r]; rw [show 2*p*(p+2)=2*L*(p*b) by rw [hshape]; ring]; simp [Nat.ModEq]
  have um : u ≡ 1 [MOD 2*L] := by
    have e := (dm.mul_right u).symm
    rw [one_mul,←hu] at e; exact e.trans rm
  obtain ⟨i,hi,di⟩ := param_of_one hd.one_lt dm
  obtain ⟨j,hj,uj⟩ := param_of_one up um
  have bound := factor_bound hL.pos hi hj hshape (show (2*L*i+1)*(2*L*j+1)=2*p*(p+2)+1 by rw [←di,←uj,←hu])
  omega

/-- A small coprimality check makes one base-a Fermat congruence conclusive. -/
theorem third_prime_iff_fermat {p b L a : ℕ} (hp : p.Prime) (hbig : 5 ≤ p)
    (hL : L.Prime) (hshape : p+2=b*L) (hbound : b^2+4*b+1 < 2*L) (ha : 0 < a)
    (ha' : a < 2*p*(p+2)+1) (hcop : (a^(2*b)-1).Coprime (2*p*(p+2)+1)) :
    let r := 2*p*(p+2)+1
    r.Prime ↔ (a:ZMod r)^(r-1)=1 := by
  let r := 2*p*(p+2)+1
  constructor
  · intro hr
    let _ : Fact r.Prime := ⟨hr⟩
    exact ZMod.pow_card_sub_one_eq_one (fun hz => (not_le_of_gt ha') (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff ..).mp hz)))
  · intro hf
    by_contra hc
    have hd := Nat.minFac_prime (show r≠1 by dsimp [r]; nlinarith)
    have hdr := Nat.minFac_dvd r
    have h := short_power_at_all_factors hp hbig hL hshape hbound ha hf hc _ hd hdr
    have hm : a^(2*b) ≡ 1 [MOD r.minFac] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa only [Nat.cast_pow,Nat.cast_one] using h)
    exact hd.not_dvd_one (hcop ▸ Nat.dvd_gcd hm.symm.dvd' hdr)

#print axioms third_prime_iff_fermat

private theorem fermat_at_product {p : ℕ} (hbig : 5 ≤ p)
    (hq : (2*p+1).Prime) (hr : (2*p*(p+2)+1).Prime) :
    let q := 2*p+1
    let r := 2*p*(p+2)+1
    2^(r-1) ≡ 1 [MOD q*r] := by
  let q := 2*p+1
  let r := 2*p*(p+2)+1
  have qr : q < r := by dsimp [q,r]; nlinarith only [hbig]
  have qpos : 2 < q := by dsimp [q]; omega
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hq hr).mpr qr.ne)).mp
  have ferm {m : ℕ} (hm : m.Prime) (h : 2 < m) : (2:ℕ)^(m-1) ≡ 1 [MOD m] := by
    let _ : Fact m.Prime := ⟨hm⟩
    have z : (2:ZMod m)≠0 := by
      intro hz
      have d := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa using hz)
      exact (not_le_of_gt h) (Nat.le_of_dvd (by decide) d)
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using ZMod.pow_card_sub_one_eq_one z
  refine ⟨?_,ferm hr (qpos.trans qr)⟩
  have he : r-1=(q-1)*(p+2) := by dsimp [q,r]
  rw [he,pow_mul]; simpa only [one_pow] using (ferm (m:=q) hq qpos).pow (p+2)

/-- A root of unity of order coprime to the modulus is already one if it
reduces to one at every prime divisor, including when the modulus has squares. -/
private theorem lift_identity {m k B : ℕ} (hc : k.Coprime m) (h : (B:ZMod m)^k=1)
    (red : ∀ d : ℕ, d.Prime → d ∣ m → (B:ZMod d)=1) : (B:ZMod m)=1 := by
  let G := ThabitJointCertificate.geometric k B
  have cop : G.Coprime m := by
    apply Nat.coprime_of_dvd
    intro d hd hdG hdm
    have zero := (ZMod.natCast_eq_zero_iff ..).mpr hdG
    change ((∑ i ∈ Finset.range k, B^i : ℕ):ZMod d) = 0 at zero
    simp only [Nat.cast_sum,Nat.cast_pow,red d hd hdm,one_pow,Finset.sum_const,Finset.card_range,nsmul_one] at zero
    exact hd.not_dvd_one (hc ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp zero) hdm)
  have unit := (ZMod.isUnit_iff_coprime ..).mpr cop
  change IsUnit ((∑ i ∈ Finset.range k, B^i : ℕ):ZMod m) at unit
  simp only [Nat.cast_sum,Nat.cast_pow] at unit
  exact sub_eq_zero.mp (unit.mul_right_eq_zero.mp (by rw [geom_sum_mul,h,sub_self]))

/-- A composite Fermat pseudoprime in the third position actually passes the
short power modulo the full number, including its prime powers. -/
theorem short_power_at_third {p b L a : ℕ} (hp : p.Prime) (hbig : 5 ≤ p)
    (hL : L.Prime) (hshape : p+2=b*L) (hbound : b^2+4*b+1 < 2*L) (ha : 0 < a) :
    let r := 2*p*(p+2)+1
    (a:ZMod r)^(r-1)=1 → ¬r.Prime → (a:ZMod r)^(2*b)=1 := by
  let r := 2*p*(p+2)+1
  change (a:ZMod r)^(r-1)=1 → ¬r.Prime → (a:ZMod r)^(2*b)=1
  intro hf hc
  have h := ThabitJointCertificate.third_fermat_exception hp hbig ha hf hc
  have cop : L.Coprime r := by
    dsimp [r]; rw [show 2*p*(p+2)=(2*p*b)*L by rw [hshape]; ring]; simp [Nat.coprime_add_iff_right]
  rw [←Nat.cast_pow]
  apply lift_identity (k:=L) cop
  · rw [Nat.cast_pow,←pow_mul,Nat.mul_assoc,←hshape]; exact h
  · intro d hd hdR; rw [Nat.cast_pow]; exact short_power_at_all_factors hp hbig hL hshape hbound ha hf hc d hd hdR

/-- When the short power is smaller than the third number, its single Fermat
congruence is a deterministic primality criterion without a gcd. -/
theorem third_iff_base_two {p b L : ℕ} (hp : p.Prime) (hbig : 5 ≤ p)
    (hL : L.Prime) (hshape : p+2=b*L) (hbound : b^2+4*b+1 < 2*L)
    (hsmall : 4^b < 2*p*(p+2)+1) :
    let r := 2*p*(p+2)+1
    r.Prime ↔ (2:ZMod r)^(r-1)=1 := by
  let r := 2*p*(p+2)+1
  have bp : 0 < b := by by_contra! h; simp [show b=0 by omega] at hshape
  have lower : 4^1 ≤ (4:ℕ)^b := Nat.pow_le_pow_right (by decide) bp
  have two : 2 < r := by dsimp [r]; nlinarith only [hbig]
  constructor
  · intro hr
    let _ : Fact r.Prime := ⟨hr⟩
    apply ZMod.pow_card_sub_one_eq_one
    intro hz
    have d : r ∣ 2 := (ZMod.natCast_eq_zero_iff ..).mp (by simpa only [Nat.cast_ofNat] using hz)
    exact (not_le_of_gt two) (Nat.le_of_dvd (by decide) d)
  · intro hf; by_contra hc
    have short := short_power_at_third hp hbig hL hshape hbound (by decide : 0 < 2) hf hc
    have eq : (4^b:ℕ) ≡ 1 [MOD r] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simpa only [pow_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,show (2:ZMod r)^2=4 by norm_num] using short
    change (4^b)%r=1%r at eq
    rw [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt (by omega)] at eq; omega

#print axioms third_iff_base_two

/-- In a composite second member, no prime factor can be `1 mod 2*L`:
the complementary factor would be too small to be `-3 mod 2*L`. -/
private theorem second_factor_exclusions {p b L d : ℕ}
    (hshape : p+2=b*L) (hbound : b^2+4*b+1 < 2*L) (hd : d.Prime) (hdq : d ∣ 2*p+1)
    (hc : ¬(2*p+1).Prime) : ¬d ≡ 1 [MOD 2*L] ∧ ¬d ≡ 1 [MOD 2*p] := by
  let q := 2*p+1
  obtain ⟨u,hu⟩ := hdq
  have qshape : q+3=2*L*b := by dsimp [q]; nlinarith only [hshape]
  have bp : 0 < b := by by_contra! h; simp [show b=0 by omega] at hshape
  have u0 : 0 < u := by by_contra! h; rw [show u=0 by omega,mul_zero] at hu; omega
  have dsmall : d < q := by
    have le := Nat.le_mul_of_pos_right d u0
    change 2*p+1=d*u at hu
    change d < 2*p+1
    by_contra! h
    exact hc ((show d=2*p+1 by omega) ▸ hd)
  have small {t : ℕ} (h : d ≡ 1 [MOD 2*t]) : 2*t+1 ≤ d := by
    have lower := Nat.le_of_dvd (Nat.sub_pos_of_lt hd.one_lt) (show 2*t ∣ d-1 from h.symm.dvd')
    have := hd.one_lt; omega
  constructor
  · intro dm
    have dlow := small dm
    have ub : u < b := by
      by_contra! h
      have lb := Nat.mul_le_mul_left (2*L) h
      have ld := Nat.mul_le_mul_right u dlow
      change q=d*u at hu
      rw [Nat.add_mul,one_mul] at ld; omega
    have um : u ≡ q [MOD 2*L] := by simpa only [one_mul,←hu] using (dm.mul_right u).symm
    have qD : 2*L ∣ q+3 := ⟨b,qshape⟩
    have uD := Nat.modEq_zero_iff_dvd.mp ((um.add_right 3).trans (Nat.modEq_zero_iff_dvd.mpr qD))
    have low := Nat.le_of_dvd (by omega : 0 < u+3) uD
    omega
  · exact fun dm => (not_le_of_gt dsmall) (small dm)

/-- A composite second member passing the common Fermat exponent has its
short power equal to one, even at repeated prime factors. -/
private theorem short_power_at_second {p b L a : ℕ} (hp : p.Prime) (hbig : 5 ≤ p)
    (hL : L.Prime) (hshape : p+2=b*L) (hbound : b^2+4*b+1 < 2*L)
    (hf : a^(2*p*(p+2)) ≡ 1 [MOD 2*p+1]) (hc : ¬(2*p+1).Prime) :
    a^(2*b) ≡ 1 [MOD 2*p+1] := by
  let q := 2*p+1
  have bp : 0 < b := by by_contra! h; simp [show b=0 by omega] at hshape
  have L3 : 3 < L := by nlinarith only [bp,hbound]
  have pc : p.Coprime q := by dsimp [q]; simp [Nat.coprime_add_iff_right]
  have Lc : L.Coprime q := by
    apply hL.coprime_iff_not_dvd.mpr
    intro hd
    have both : L ∣ q+3 := ⟨2*b,by dsimp [q]; nlinarith only [hshape]⟩
    have div : L ∣ 3 := (Nat.dvd_add_right hd).mp both
    exact (not_le_of_gt L3) (Nat.le_of_dvd (by decide) div)
  have exp : (2*b)*(p*L)=2*p*(p+2) := by rw [hshape]; ring
  apply (ZMod.natCast_eq_natCast_iff ..).mp; rw [Nat.cast_one]
  apply lift_identity (k:=p*L) (pc.mul_left Lc)
  · rw [Nat.cast_pow,←pow_mul,exp]
    simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr hf
  · intro d hd hdq
    have oddQ : Odd q := ⟨p,rfl⟩
    have oddD := Nat.coprime_two_left.mp (oddQ.coprime_two_left.of_dvd_right hdq)
    have nope := second_factor_exclusions hshape hbound hd hdq hc
    let x := (a:ZMod d)^(2*b)
    have full : (x^p)^L=1 := by
      dsimp only [x]; rw [←pow_mul,←pow_mul,exp]
      simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr (hf.of_dvd hdq)
    have short : x^p=1 := by
      by_contra h
      exact nope.1 (order_factor hd oddD hL (hL.odd_of_ne_two (by omega)) full h)
    rw [Nat.cast_pow]; by_contra h
    exact nope.2 (order_factor hd oddD hp (hp.odd_of_ne_two (by omega)) short h)

/-- One fixed-base Fermat congruence decides both primalities in this range. -/
theorem joint_iff_fermat_only {p b L : ℕ} (hp : p.Prime) (hbig : 5 ≤ p)
    (hL : L.Prime) (hshape : p+2=b*L) (hbound : b^2+4*b+1 < 2*L) (hsmall : 4^b < 2*p+1) :
    let q := 2*p+1
    let r := 2*p*(p+2)+1
    (q.Prime ∧ r.Prime) ↔ 2^(r-1) ≡ 1 [MOD q*r] := by
  let q := 2*p+1
  let r := 2*p*(p+2)+1
  have qr : q < r := by dsimp [q,r]; nlinarith only [hbig]
  have bp : 0 < b := by by_contra! h; simp [show b=0 by omega] at hshape
  have lower : 4^1 ≤ (4:ℕ)^b := Nat.pow_le_pow_right (by decide) bp
  constructor
  · exact fun h => fermat_at_product hbig h.1 h.2
  · intro fermat
    have fq := fermat.of_dvd (dvd_mul_right q r)
    have fr := fermat.of_dvd (dvd_mul_left r q)
    refine ⟨?_,(third_iff_base_two hp hbig hL hshape hbound (hsmall.trans qr)).mpr ?_⟩
    · by_contra hc
      have short := short_power_at_second hp hbig hL hshape hbound fq hc
      rw [pow_mul] at short
      change 4^b%q=1%q at short
      rw [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt (by dsimp [q]; omega)] at short; omega
    · simpa only [Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff ..).mpr fr

#print axioms joint_iff_fermat_only

private theorem cubic_lt_pow {n : ℕ} (hn : 16 ≤ n) : (n+2)^3 < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    have h : (n+1+2)^3 ≤ 2*(n+2)^3 := by nlinarith only [hn, Nat.mul_le_mul_left (n^2) hn]
    change (n+1+2)^3 < _; omega

/-- At a Thābit exponent, a prime cofactor of `p+2` with remaining factor
at most `n/2` makes one fixed-base congruence equivalent to both primalities. -/
theorem thabit_iff_fermat {n b L : ℕ} (hn : 16 ≤ n) (hb : 2*b ≤ n)
    (hp : (ThabitNumber.thabitNumber (n-1)).Prime) (hL : L.Prime)
    (hshape : ThabitNumber.thabitNumber (n-1)+2=b*L) :
    let q := ThabitNumber.thabitNumber n
    let r := 9*2^(2*n-1)-1
    (q.Prime ∧ r.Prime) ↔ 2^(r-1) ≡ 1 [MOD q*r] := by
  let p := ThabitNumber.thabitNumber (n-1)
  have pos := Nat.two_pow_pos (n-1)
  have pval : p+1=3*2^(n-1) := by dsimp [p,ThabitNumber.thabitNumber]; omega
  have doubling : 2^n=2*2^(n-1) := by
    calc 2^n = 2^((n-1)+1) := congrArg (2^·) (by omega)
         _ = 2*2^(n-1) := by rw [pow_succ,Nat.mul_comm]
  have bn : b ≤ n := by omega
  have cubic := cubic_lt_pow hn
  have bound : b^2+4*b+1 < 2*L := by
    by_contra! h
    have mul := Nat.mul_le_mul_left b h
    have larger := Nat.pow_le_pow_left (Nat.add_le_add_right bn 2) 3
    have le : b*(b^2+4*b+1) ≤ (b+2)^3 := by nlinarith
    change p+2=b*L at hshape
    nlinarith only [mul,larger,le,cubic,doubling,pval,hshape]
  have small : 4^b < 2*p+1 := by
    have ex := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hb
    rw [pow_mul] at ex
    change 4^b ≤ 2^n at ex; omega
  have pbig : 5 ≤ p := by
    have lo : 2^2 ≤ (2:ℕ)^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨q,r⟩ := ThabitJointCertificate.thabit_values n (by omega)
  dsimp only; rw [q,r]; exact joint_iff_fermat_only hp pbig hL hshape bound small

#print axioms thabit_iff_fermat

/-- A positive period for doubling modulo `9 * 2^m - 1` cannot have a small
quotient by `m`. -/
private theorem third_period {m t : ℕ} (hm : 0 < m) (ht : 0 < t)
    (h : 2^t ≡ 1 [MOD 9*2^m-1]) : m*(m/4+1) ≤ t := by
  let M := 9*2^m-1
  let u := t/m
  let v := t%m
  have E : m*u+v=t := Nat.div_add_mod t m
  have V : v < m := Nat.mod_lt _ hm
  have T := Nat.two_pow_pos m
  have base : 9*2^m ≡ 1 [MOD M] := Nat.modEq_sub (by omega)
  have rem : 2^v ≡ 9^u [MOD M] := calc
    2^v ≡ (9*2^m)^u * 2^v [MOD M] := by simpa only [one_pow,one_mul] using (base.pow u).symm.mul_right (2^v)
    _ = 9^u*2^t := by rw [← E,pow_add,pow_mul,mul_pow,Nat.mul_assoc]
    _ ≡ 9^u [MOD M] := by simpa only [mul_one] using h.mul_left (9^u)
  by_contra! tooSmall
  have Q := Nat.div_mul_le_self t m
  have U : u ≤ m/4 := by
    by_contra! high
    have le := Nat.mul_le_mul_left m (Nat.succ_le_of_lt high)
    have fit : m*u ≤ t := by simpa only [u,Nat.mul_comm] using Q
    exact (Nat.not_le_of_gt tooSmall) (le.trans fit)
  have low : (9:ℕ)^u ≤ 2^m := calc
    _ ≤ 16^u := Nat.pow_le_pow_left (by decide) _
    _ = 2^(4*u) := (pow_mul 2 4 u).symm
    _ ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
  have powV := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) V.le
  have same := rem.eq_of_lt_of_lt (by dsimp [M]; omega) (by dsimp [M]; omega)
  have v0 : v=0 := by
    have odd9 : Odd (9^u : ℕ) := (by decide : Odd (9:ℕ)).pow
    obtain ⟨k,hk⟩ := odd9
    cases hV : v with
    | zero => rfl
    | succ j => rw [hV,pow_succ] at same; omega
  have u0 : u=0 := by
    rw [v0,pow_zero] at same
    cases hU : u with
    | zero => rfl
    | succ j => rw [hU,pow_succ] at same; omega
  simp only [u0,v0,Nat.mul_zero,Nat.add_zero] at E; omega

/-- A polynomial bound sufficient to make the cofactor inequality automatic. -/
private theorem sixth_lt_pow {n : ℕ} (hn : 64 ≤ n) : (n+2)^6 < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have grow : 9*(n+3) ≤ 10*(n+2) := by omega
    have powle := Nat.pow_le_pow_left grow 6
    rw [mul_pow,mul_pow] at powle
    norm_num at powle
    rw [pow_succ]; change (n+3)^6 < _; omega

/-- Extends the cofactor range from linear to quadratic in the exponent by
using lower bounds on the periods modulo both whole target numbers. -/
theorem thabit_iff_fermat_quadratic_cofactor {n b L : ℕ} (hn : 64 ≤ n) (hb : 4*b ≤ n^2)
    (hp : (ThabitNumber.thabitNumber (n-1)).Prime) (hL : L.Prime)
    (hs : ThabitNumber.thabitNumber (n-1)+2=b*L) :
    let q := ThabitNumber.thabitNumber n
    let r := 9*2^(2*n-1)-1
    (q.Prime ∧ r.Prime) ↔ 2^(r-1) ≡ 1 [MOD q*r] := by
  let p := ThabitNumber.thabitNumber (n-1)
  let q := ThabitNumber.thabitNumber n
  let m := 2*n-1
  let r := 9*2^m-1
  change p+2=b*L at hs
  have pos := Nat.two_pow_pos (n-1)
  have pval : p+1=3*2^(n-1) := by dsimp [p,ThabitNumber.thabitNumber]; omega
  have doubling : 2^n=2*2^(n-1) := by
    calc 2^n = 2^((n-1)+1) := congrArg (2^·) (by omega)
         _ = 2*2^(n-1) := by rw [pow_succ,Nat.mul_comm]
  have pbig : 5 ≤ p := by
    have h : 2^2 ≤ (2:ℕ)^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have bpos : 0<b := by by_contra! h; rw [show b=0 by omega,zero_mul] at hs; omega
  have bound : b^2+4*b+1 < 2*L := by
    by_contra! opposite
    have mul := Nat.mul_le_mul_left b opposite
    have le : b+2 ≤ (n+2)^2 := by nlinarith only [hb,hn]
    have high := Nat.pow_le_pow_left le 3
    rw [←pow_mul] at high
    have easy : b*(b^2+4*b+1) ≤ (b+2)^3 := by nlinarith
    have tiny : b*(2*L) < 2^n := lt_of_le_of_lt ((mul.trans easy).trans high) (sixth_lt_pow hn)
    have rearrange : b*(2*L)=2*(p+2) := by rw [hs]; ring
    rw [rearrange] at tiny
    omega
  have hql : n^2 < 2*(n*(n/2+1)) := by
    have e : n < 2*(n/2+1) := by omega
    nlinarith only [Nat.mul_lt_mul_of_pos_left e (show 0<n by omega)]
  have hrl : n^2 < 2*(m*(m/4+1)) := by
    have e : n ≤ 2*(m/4+1) := by dsimp [m]; omega
    have em : n < m := by dsimp [m]; omega
    nlinarith only [Nat.mul_le_mul_left m e,Nat.mul_lt_mul_of_pos_left em (show 0<n by omega)]
  have vals := ThabitJointCertificate.thabit_values n (by omega)
  change q=2*p+1 ∧ r=2*p*(p+2)+1 at vals
  change (q.Prime ∧ r.Prime) ↔ 2^(r-1) ≡ 1 [MOD q*r]
  constructor
  · rintro ⟨hq,hr⟩; rw [vals.1] at hq; rw [vals.2] at hr; rw [vals.1,vals.2]
    exact fermat_at_product pbig hq hr
  · intro fermat
    have fq := fermat.of_dvd (dvd_mul_right q r)
    have fr := fermat.of_dvd (dvd_mul_left r q)
    constructor
    · by_contra hq
      rw [vals.1,vals.2] at fq; rw [vals.1] at hq
      have short := short_power_at_second hp pbig hL hs bound fq hq
      rw [←vals.1] at short
      have le := ThabitPeriodBound.period_lower_bound (m:=n) (by omega) (by omega : 0<2*b) short
      omega
    · by_contra hr
      rw [vals.2] at hr fr
      have hz : (2:ZMod (2*p*(p+2)+1))^(2*p*(p+2)+1-1)=1 := by
        simpa only [Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff ..).mpr fr
      have short := short_power_at_third hp pbig hL hs bound (by decide : 0<2) hz hr
      have eq : 2^(2*b) ≡ 1 [MOD 2*p*(p+2)+1] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa only [Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using short)
      rw [←vals.2] at eq
      have le := third_period (m:=m) (by dsimp [m]; omega) (by omega : 0<2*b) eq
      omega

#print axioms thabit_iff_fermat_quadratic_cofactor

end ThabitFermatFactors
