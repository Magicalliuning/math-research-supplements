import ThabitFractionBound
import ThabitPrefix
import ThabitOrderCriterion
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum

/-! A common cyclotomic divisor test for the last two members of a Thabit triple. -/
namespace ThabitJointCertificate
open ThabitOrderCriterion (HasOrderPCertificate)

/-- The value of the prime-index cyclotomic polynomial at a natural number. -/
def geometric (p B : ℕ) : ℕ := ∑ i ∈ Finset.range p, B^i

private theorem geometric_cast (p B m : ℕ) :
    (geometric p B : ZMod m) = ∑ i ∈ Finset.range p, (B:ZMod m)^i := by
  simp [geometric]

private theorem dvd_of_pow {M p B : ℕ} (hM : M.Prime) (h : (B:ZMod M)^p = 1)
    (hne : (B:ZMod M) ≠ 1) : M ∣ geometric p B := by
  let _ : Fact M.Prime := ⟨hM⟩
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [geometric_cast]
  apply (mul_eq_zero.mp (show (∑ i ∈ Finset.range p, (B:ZMod M)^i)*((B:ZMod M)-1)=0 by
    rw [geom_sum_mul,h,sub_self])).resolve_right (sub_ne_zero.mpr hne)

private theorem fixed_certificate_of_dvd {M p B : ℕ} (hB : 0 < B) (hc : p.Coprime M)
    (hd : M ∣ geometric p B) : B^p ≡ 1 [MOD M] ∧ (B-1).Coprime M := by
  have h0 := (ZMod.natCast_eq_zero_iff ..).mpr hd
  rw [geometric_cast] at h0
  constructor
  · have h := geom_sum_mul (B:ZMod M) p
    rw [h0,zero_mul] at h
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [Nat.cast_one, Nat.cast_pow] using (sub_eq_zero.mp h.symm)
  · apply Nat.coprime_of_dvd
    intro d hdprime hdB hdM
    have hd1 : 1 ≡ B [MOD d] := (Nat.modEq_iff_dvd' hB).mpr hdB
    have hb : (B:ZMod d) = 1 := by simpa only [Nat.cast_one] using ((ZMod.natCast_eq_natCast_iff ..).mpr hd1).symm
    have hz := (ZMod.natCast_eq_zero_iff ..).mpr (hdM.trans hd)
    rw [geometric_cast,hb] at hz
    have dp : d ∣ p := (ZMod.natCast_eq_zero_iff ..).mp (by simpa using hz)
    exact hdprime.not_dvd_one (hc ▸ Nat.dvd_gcd dp hdM)

private theorem certificate_of_dvd {M p B : ℕ} (hB : 0 < B) (hc : p.Coprime M)
    (hd : M ∣ geometric p B) : HasOrderPCertificate M p :=
  ⟨B,hB,fixed_certificate_of_dvd hB hc hd⟩

/-- In this size range, even one common prime divisor with the cyclotomic
value proves that the entire target is prime. -/
theorem coprime_geometric_of_composite {p M B : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hM : 1 < M) (hodd : Odd M) (hshape : M ≡ 1 [MOD 2*p])
    (hbound : M < (2*p+1)^2) (hc : p.Coprime M) (hB : 0<B) (hn : ¬ M.Prime) :
    M.Coprime (geometric p B) := by
  apply Nat.coprime_of_dvd
  intro d hd hdM hdG
  have hpd := ThabitOrderCriterion.dvd_prime_factor_sub_one hp
    (certificate_of_dvd hB (hc.of_dvd_right hdM) hdG) hd dvd_rfl
  have dOdd := Nat.coprime_two_left.mp (hodd.coprime_two_left.of_dvd_right hdM)
  obtain ⟨t,ht⟩ := dOdd
  have htwo : 2 ∣ d-1 := ⟨t,by omega⟩
  have hdmod : d ≡ 1 [MOD 2*p] := ((Nat.modEq_iff_dvd' hd.pos).mpr
    (hpodd.coprime_two_left.mul_dvd_of_dvd_of_dvd htwo hpd)).symm
  obtain ⟨u,hu⟩ := hdM
  have up : 1 < u := by
    by_contra! h
    interval_cases u <;> simp_all
  have umod : u ≡ 1 [MOD 2*p] := by
    have he := (hdmod.mul_right u).symm
    rw [one_mul,←hu] at he
    exact he.trans hshape
  have lower {v : ℕ} (hv : 1<v) (hm : v ≡ 1 [MOD 2*p]) : 2*p+1 ≤ v := by
    have he := Nat.le_of_dvd (by omega : 0<v-1) hm.symm.dvd'; omega
  have big := Nat.mul_le_mul (lower hd.one_lt hdmod) (lower up umod)
  rw [←hu,←pow_two] at big; omega

/-- A composite target in the same range has no nonidentity `p`-th root of one.
This covers repeated prime factors as well. -/
theorem prime_of_nontrivial_root {p M B : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hM : 1 < M) (hodd : Odd M) (hshape : M ≡ 1 [MOD 2*p])
    (hbound : M < (2*p+1)^2) (hc : p.Coprime M) (hB : 0<B)
    (h : (B:ZMod M)^p = 1) (hne : (B:ZMod M) ≠ 1) : M.Prime := by
  by_contra hcomp
  have unit := (ZMod.isUnit_iff_coprime ..).mpr
    (coprime_geometric_of_composite hp hpodd hM hodd hshape hbound hc hB hcomp).symm
  rw [geometric_cast] at unit
  have eq := geom_sum_mul (B:ZMod M) p
  rw [h,sub_self] at eq
  exact hne (sub_eq_zero.mp (unit.mul_right_eq_zero.mp eq))

/-- An explicit upper bound on the prime bases to try. -/
def baseBound (p : ℕ) := (8*(p+2)).sqrt+1

private theorem natCast_ne_zero {a M : ℕ} (ha : 0<a) (hlt : a<M) : (a:ZMod M) ≠ 0 := by
  intro hz
  exact (not_le_of_gt hlt) (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff ..).mp hz))

private theorem q_base {p a : ℕ} (hp : p.Prime) (hbig : 5 ≤ p) (hq : (2*p+1).Prime)
    (ha : 2 ≤ a) (hsize : a ≤ p+3) : (a:ZMod (2*p+1))^(2*(p+2)) ≠ 1 := by
  let _ : Fact (2*p+1).Prime := ⟨hq⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have ha0 : (a:ZMod (2*p+1)) ≠ 0 := natCast_ne_zero (by omega) (by omega)
  have hs : (a:ZMod (2*p+1))^2 ≠ 1 := by
    rw [sq_ne_one_iff]; constructor
    · intro he
      have h := (ZMod.natCast_eq_natCast_iff' a 1 (2*p+1)).mp (by simpa using he)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
    · intro he
      apply natCast_ne_zero (a:=a+1) (M:=2*p+1) (by omega) (by omega)
      rw [Nat.cast_add,Nat.cast_one,he,neg_add_cancel]
  have hpow : ((a:ZMod (2*p+1))^2)^p = 1 := by
    rw [← pow_mul]; exact ZMod.pow_card_sub_one_eq_one ha0
  have hord := orderOf_eq_prime hpow hs
  rw [pow_mul]
  intro he
  have h := orderOf_dvd_iff_pow_eq_one.mpr he
  rw [hord] at h
  have h2 : p ∣ 2 := by simpa only [Nat.dvd_add_right dvd_rfl] using h
  have := Nat.le_of_dvd (by decide : 0<2) h2; omega

private theorem prime_base {r k N a : ℕ} (ha : 0 < a) (hsize : a ≤ N)
    (hfail : (a:ZMod r)^k ≠ 1) : ∃ l ≤ N, l.Prime ∧ (l:ZMod r)^k ≠ 1 := by
  by_contra! h
  have all (m : ℕ) : 0 < m → m ≤ N → (m:ZMod r)^k = 1 := by
    induction m using Nat.recOnMul with
    | zero => omega
    | one => simp
    | prime m hm => exact fun _ hle => h m hle hm
    | mul u v hu hv =>
      intro hpos hle
      have u0 : 0<u := by by_contra! hz; simp [show u=0 by omega] at hpos
      have v0 : 0<v := by by_contra! hz; simp [show v=0 by omega] at hpos
      rw [Nat.cast_mul,mul_pow,hu u0 ((Nat.le_mul_of_pos_right _ v0).trans hle),
        hv v0 ((Nat.le_mul_of_pos_left _ u0).trans hle),one_mul]
  exact hfail (all a ha hsize)

/-- Reduce the first power in the product modulus before testing the second power and the gcd. -/
def modularTest (p a : ℕ) : Prop :=
  let M := (2*p+1)*(2*p*(p+2)+1)
  let z := (a : ZMod M)^(2*(p+2))
  z^p = 1 ∧ (z-1).val.Coprime M

theorem modularTest_iff {p a : ℕ} (ha : 0 < a) : modularTest p a ↔
    (2*p+1)*(2*p*(p+2)+1) ∣ geometric p (a^(2*(p+2))) := by
  let M := (2*p+1)*(2*p*(p+2)+1)
  let B := a^(2*(p+2))
  have hB : 0<B := pow_pos ha _
  have hq : p.Coprime (2*p+1) := by simp [Nat.coprime_add_iff_right]
  have hr : p.Coprime (2*p*(p+2)+1) := by rw [show 2*p*(p+2)+1 = (2*(p+2))*p+1 by ring]; simp [Nat.coprime_add_iff_right]
  have hc : p.Coprime M := hq.mul_right hr
  let _ : NeZero M := ⟨by dsimp [M]; positivity⟩
  change ((a:ZMod M)^(2*(p+2)))^p=1 ∧ (((a:ZMod M)^(2*(p+2)))-1).val.Coprime M ↔ M ∣ geometric p B
  rw [← Nat.cast_pow]
  change (B:ZMod M)^p=1 ∧ ((B:ZMod M)-1).val.Coprime M ↔ _
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  constructor
  · rintro ⟨h,hu⟩
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [geometric_cast]
    exact hu.mul_left_eq_zero.mp (by rw [geom_sum_mul,h,sub_self])
  · intro hd
    obtain ⟨h,hu⟩ := fixed_certificate_of_dvd hB hc hd
    refine ⟨?_,?_⟩
    · simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr h
    · simpa only [Nat.cast_sub hB,Nat.cast_one] using (ZMod.isUnit_iff_coprime ..).mpr hu

/-- A base escaping the short exponent modulo the third prime works for both
primes whenever it is between `2` and `p+3`. -/
theorem modularTest_of_escaping {p a : ℕ} (hp : p.Prime) (hbig : 5≤p)
    (hq : (2*p+1).Prime) (hr : (2*p*(p+2)+1).Prime) (ha : 2≤a) (hlim : a≤p+3)
    (hnr : (a:ZMod (2*p*(p+2)+1))^(2*(p+2)) ≠ 1) : modularTest p a := by
  let q := 2*p+1
  let r := 2*p*(p+2)+1
  have hqr : q < r := by dsimp [q,r]; nlinarith
  have hs : (p+3)^2 < r := by dsimp [r]; nlinarith [Nat.mul_le_mul_right p hbig]
  let B := a^(2*(p+2))
  have hr0 : (a:ZMod r) ≠ 0 := natCast_ne_zero (by omega) (by nlinarith)
  have hq0 : (a:ZMod q) ≠ 0 := natCast_ne_zero (by omega) (by dsimp [q]; omega)
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact r.Prime := ⟨hr⟩
  have hQ : (B:ZMod q)^p = 1 := by
    dsimp only [B]; rw [Nat.cast_pow,←pow_mul,show 2*(p+2)*p=(q-1)*(p+2) by dsimp [q]; ring,pow_mul,ZMod.pow_card_sub_one_eq_one hq0,one_pow]
  have hR : (B:ZMod r)^p = 1 := by
    dsimp only [B]; rw [Nat.cast_pow,←pow_mul,show 2*(p+2)*p=r-1 by dsimp [r]; ring,ZMod.pow_card_sub_one_eq_one hr0]
  have cop : q.Coprime r := (Nat.coprime_primes hq hr).mpr (by omega)
  apply (modularTest_iff (by omega : 0<a)).mpr
  exact cop.mul_dvd_of_dvd_of_dvd (dvd_of_pow hq hQ (by simpa only [B,Nat.cast_pow] using q_base hp hbig hq ha hlim)) (dvd_of_pow hr hR (by simpa only [B,Nat.cast_pow] using hnr))

/-- Soundness does not require a bound on the base. -/
theorem primes_of_modularTest {p a : ℕ} (hp : p.Prime) (hbig : 5≤p) (ha : 0<a)
    (cert : modularTest p a) : (2*p+1).Prime ∧ (2*p*(p+2)+1).Prime := by
  let q := 2*p+1
  let r := 2*p*(p+2)+1
  have hd := (modularTest_iff ha).mp cert
  have hcQ : p.Coprime q := by dsimp [q]; simp [Nat.coprime_add_iff_right]
  have hcR : p.Coprime r := by dsimp [r]; rw [show 2*p*(p+2)+1 = (2*(p+2))*p+1 by ring]; simp [Nat.coprime_add_iff_right]
  have shape : 2*(p+1)^2-1 = r := by
    dsimp [r]
    have e : 2*(p+1)^2=2*p*(p+2)+2 := by ring
    omega
  have hodd := hp.odd_of_ne_two (by omega)
  have hpos : 0 < a^(2*(p+2)) := pow_pos (by omega) _
  refine ⟨(ThabitOrderCriterion.q_prime_iff hp hodd).2 (certificate_of_dvd hpos hcQ ((dvd_mul_right q r).trans hd)), ?_⟩
  change r.Prime
  rw [← shape]; apply (ThabitOrderCriterion.r_prime_iff hp hodd).2
  rw [shape]; exact certificate_of_dvd hpos hcR ((dvd_mul_left r q).trans hd)


/-- One base and one divisibility condition suffice for both primes, once the first is known. -/
theorem joint_iff {p : ℕ} (hp : p.Prime) (hbig : 5 ≤ p) :
    let q := 2*p+1
    let r := 2*p*(p+2)+1
    (q.Prime ∧ r.Prime) ↔ ∃ a, a.Prime ∧ a ≤ baseBound p ∧ q*r ∣ geometric p (a^(2*(p+2))) := by
  dsimp only
  let q := 2*p+1
  let r := 2*p*(p+2)+1
  have hs : (p+3)^2 < r := by dsimp [r]; nlinarith [Nat.mul_le_mul_right p hbig]
  have bound : baseBound p ≤ p+3 := by
    have h : 8*(p+2) < (p+3)^2 := by nlinarith [Nat.mul_le_mul_right p hbig]
    have ht := Nat.sqrt_le' (8*(p+2))
    have hlt : (8*(p+2)).sqrt < p+3 := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (ht.trans_lt h)
    unfold baseBound; omega
  constructor
  · rintro ⟨hq,hr⟩
    have hb : 2 ≤ baseBound p := by
      have h := (Nat.le_sqrt (m:=1) (n:=8*(p+2))).2 (by omega)
      unfold baseBound; omega
    have size := (Nat.pow_le_pow_left bound 2).trans_lt hs
    have count : 4*(2*(p+2)) < (baseBound p)^2 := by
      rw [show 4*(2*(p+2))=8*(p+2) by ring]; exact Nat.lt_succ_sqrt' _
    obtain ⟨b,hb,hbsize,hbr⟩ := ThabitFractionBound.exists_small_base hr (by omega) hb size count
    obtain ⟨a,hsize,haprime,hnr⟩ := prime_base (by omega : 0<b) hbsize hbr
    have ha := haprime.two_le
    have hlim := hsize.trans bound
    exact ⟨a,haprime,hsize,(modularTest_iff haprime.pos).mp (modularTest_of_escaping hp hbig hq hr ha hlim hnr)⟩
  · rintro ⟨a,haprime,_,hd⟩
    exact primes_of_modularTest hp hbig haprime.pos ((modularTest_iff haprime.pos).mpr hd)

/-- A base-`a` Fermat pseudoprime in the third position already passes the
shorter exponent `2*(p+2)`, provided the first member is prime. -/
theorem third_fermat_exception {p a : ℕ} (hp : p.Prime) (hbig : 5 ≤ p) (ha : 0<a) :
    let r := 2*p*(p+2)+1
    (a:ZMod r)^(r-1) = 1 → ¬r.Prime → (a:ZMod r)^(2*(p+2)) = 1 := by
  let r := 2*p*(p+2)+1
  change (a:ZMod r)^(r-1) = 1 → ¬r.Prime → (a:ZMod r)^(2*(p+2)) = 1
  intro h hcomp
  by_contra hne
  let B := a^(2*(p+2))
  have shape : r ≡ 1 [MOD 2*p] := by
    dsimp [r]; simp [Nat.ModEq,Nat.add_mod]
  have hc : p.Coprime r := by dsimp [r]; rw [show 2*p*(p+2)+1=(2*(p+2))*p+1 by ring]; simp [Nat.coprime_add_iff_right]
  apply hcomp
  apply prime_of_nontrivial_root (B:=B) hp (hp.odd_of_ne_two (by omega))
    (by dsimp [r]; nlinarith) ⟨p*(p+2), by dsimp [r]; ring⟩ shape (by dsimp [r]; nlinarith) hc
    (pow_pos ha _)
  · dsimp only [B]; rw [Nat.cast_pow,←pow_mul,show 2*(p+2)*p=r-1 by dsimp [r]; ring]; exact h
  · simpa only [B,Nat.cast_pow] using hne

#print axioms third_fermat_exception

theorem thabit_values (n : ℕ) (hn : 7<n) :
    let p := ThabitNumber.thabitNumber (n-1)
    ThabitNumber.thabitNumber n = 2*p+1 ∧ 9*2^(2*n-1)-1 = 2*p*(p+2)+1 := by
  let p := ThabitNumber.thabitNumber (n-1)
  have h : p+1 = 3*2^(n-1) := by dsimp [p,ThabitNumber.thabitNumber]; have := Nat.two_pow_pos (n-1); omega
  have q : ThabitNumber.thabitNumber n = 2*p+1 := by
    unfold ThabitNumber.thabitNumber; rw [show n=n-1+1 by omega,pow_succ]; omega
  have r : 9*2^(2*n-1)-1 = 2*p*(p+2)+1 := by
    rw [show 2*n-1=(n-1)*2+1 by omega,pow_succ,pow_mul]
    have e : 9*((2^(n-1))^2*2) = 2*p*(p+2)+2 := by
      calc _ = 2*(3*2^(n-1))^2 := by ring
           _ = 2*(p+1)^2 := by rw [h]
           _ = _ := by ring
    omega
  exact ⟨q,r⟩

theorem thabit_shape (n : ℕ) (hn : 7<n) :
    let p := ThabitNumber.thabitNumber (n-1)
    ((ThabitNumber.thabitNumber n).Prime ∧ (9*2^(2*n-1)-1).Prime) ↔
      ((2*p+1).Prime ∧ (2*p*(p+2)+1).Prime) := by
  obtain ⟨q,r⟩ := thabit_values n hn
  dsimp only; rw [q,r]

/-- Two and three have the same exceptional short power modulo a prime third
member. The dependence comes from `3^2 * 2^(2*n-1) = 1` in the residue field. -/
theorem two_three_exception {n : ℕ} (hn : 7<n)
    (hp : (ThabitNumber.thabitNumber (n-1)).Prime) (hr : (9*2^(2*n-1)-1).Prime) :
    let p := ThabitNumber.thabitNumber (n-1)
    let r := 9*2^(2*n-1)-1
    (2:ZMod r)^(2*(p+2)) = 1 ↔ (3:ZMod r)^(2*(p+2)) = 1 := by
  let p := ThabitNumber.thabitNumber (n-1)
  let e := 2*n-1
  let r := 9*2^e-1
  let d := 2*(p+2)
  let u := (2:ZMod r)^d
  let v := (3:ZMod r)^d
  change u=1 ↔ v=1
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨hr⟩
  have e0 : 2≤e := by dsimp [e]; omega
  have exp : e < p := by
    have le : n-1 < 2^(n-1) := Nat.lt_two_pow_self
    dsimp [e,p,ThabitNumber.thabitNumber]; omega
  have epos := Nat.two_pow_pos e
  have rhuge : 3<r := by dsimp [r]; omega
  have shape : r=2*p*(p+2)+1 := (thabit_values n hn).2
  have dp : d*p = r-1 := by rw [shape]; dsimp [d]; ring
  have uone : u^p=1 := by
    dsimp only [u]; rw [←pow_mul,dp]
    exact ZMod.pow_card_sub_one_eq_one (natCast_ne_zero (a:=2) (by decide) (by omega))
  have vone : v^p=1 := by
    dsimp only [v]; rw [←pow_mul,dp]
    exact ZMod.pow_card_sub_one_eq_one (natCast_ne_zero (a:=3) (by decide) (by omega))
  have relation : (2:ZMod r)^e*(3:ZMod r)^2=1 := by
    have hn' : 2^e*3^2=r+1 := by dsimp [r]; omega
    have h := congrArg (Nat.cast : ℕ → ZMod r) hn'
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,ZMod.natCast_self,zero_add] using h
  have uv : u^e*v^2=1 := by
    dsimp only [u,v]; rw [pow_right_comm (2:ZMod r) d e,pow_right_comm (3:ZMod r) d 2,←mul_pow,relation,one_pow]
  have short {w : ZMod r} {k : ℕ} (hwp : w^p=1) (hwk : w^k=1) (hk : 0<k) (hk' : k<p) : w=1 := by
    by_contra hw
    have he := orderOf_dvd_iff_pow_eq_one.mpr hwk
    rw [orderOf_eq_prime hwp hw] at he
    exact (not_le_of_gt hk') (Nat.le_of_dvd hk he)
  constructor
  · intro hu
    exact short vone (by simpa only [hu,one_pow,one_mul] using uv) (by decide : 0<2) (by omega)
  · intro hv
    exact short uone (by simpa only [hv,one_pow,mul_one] using uv) (by omega : 0<e) exp

private theorem escaping_of_test {p a : ℕ} (hbig : 5≤p) (ha : 0<a) (h : modularTest p a) :
    let r := 2*p*(p+2)+1
    (a:ZMod r)^(2*(p+2)) ≠ 1 := by
  let r := 2*p*(p+2)+1
  change (a:ZMod r)^(2*(p+2)) ≠ 1
  intro he
  have hd := (modularTest_iff ha).mp h
  have hz := (ZMod.natCast_eq_zero_iff ..).mpr ((dvd_mul_left r (2*p+1)).trans hd)
  rw [geometric_cast,Nat.cast_pow] at hz
  change (a:ZMod r)^(2*(p+2)) = 1 at he
  rw [he] at hz
  have hdiv : r ∣ p := (ZMod.natCast_eq_zero_iff ..).mp (by simpa using hz)
  have lo := Nat.le_of_dvd (by omega : 0<p) hdiv
  dsimp [r] at lo; nlinarith

/-- Even when the last two numbers have unknown primality, testing `3`
after a failed joint test at `2` gives exactly the same verdict. -/
theorem two_three_modularTest {n : ℕ} (hn : 7<n)
    (hp : (ThabitNumber.thabitNumber (n-1)).Prime) :
    let p := ThabitNumber.thabitNumber (n-1)
    modularTest p 2 ↔ modularTest p 3 := by
  let p := ThabitNumber.thabitNumber (n-1)
  have hbig : 5≤p := by
    have he : 2^2 ≤ (2:ℕ)^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [p,ThabitNumber.thabitNumber]; omega
  by_cases h : (2*p+1).Prime ∧ (2*p*(p+2)+1).Prime
  · obtain ⟨_,hr⟩ := (thabit_shape n hn).mpr h
    have ex := two_three_exception hn hp hr
    rw [(thabit_values n hn).2] at ex
    constructor
    · intro cert
      exact modularTest_of_escaping hp hbig h.1 h.2 (by decide) (by omega)
        ((not_congr ex).mp (escaping_of_test hbig (by decide) cert))
    · intro cert
      exact modularTest_of_escaping hp hbig h.1 h.2 (by decide) (by omega)
        ((not_congr ex).mpr (escaping_of_test hbig (by decide) cert))
  · exact iff_of_false (fun cert => h (primes_of_modularTest hp hbig (by decide) cert))
      (fun cert => h (primes_of_modularTest hp hbig (by decide) cert))

#print axioms two_three_modularTest

/-- The original existence proposition with a single shared divisibility test
for the last two members and the previously certified lower bound on `n`. -/
theorem exists_iff_joint :
    (∃ n > 7, (ThabitNumber.thabitNumber (n-1)).Prime ∧ (ThabitNumber.thabitNumber n).Prime ∧
        (9*2^(2*n-1)-1).Prime) ↔ ∃ n > 16384, let p := ThabitNumber.thabitNumber (n-1)
        p.Prime ∧ ∃ a, a.Prime ∧ a ≤ baseBound p ∧ modularTest p a := by
  have big (n : ℕ) (hn : 7<n) : 5 ≤ ThabitNumber.thabitNumber (n-1) := by
    unfold ThabitNumber.thabitNumber
    have h : 2^1 ≤ (2:ℕ)^(n-1) := Nat.pow_le_pow_right (by decide) (by omega); omega
  constructor
  · rintro ⟨n,hn,hp,hqr⟩
    obtain ⟨a,ha,hsize,hd⟩ := (joint_iff hp (big n hn)).mp ((thabit_shape n hn).mp hqr)
    exact ⟨n,ThabitPrefix.witness_gt_16384 hn ⟨hp,hqr⟩,hp,a,ha,hsize,(modularTest_iff ha.pos).mpr hd⟩
  · rintro ⟨n,hn,hp,a,ha,hsize,cert⟩
    have h : 7<n := by omega
    exact ⟨n,h,hp,(thabit_shape n h).mpr ((joint_iff hp (big n h)).mpr ⟨a,ha,hsize,(modularTest_iff ha.pos).mp cert⟩)⟩

#print axioms exists_iff_joint
#print axioms joint_iff
end ThabitJointCertificate
