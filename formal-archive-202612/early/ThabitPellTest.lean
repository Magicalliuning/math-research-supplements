import ThabitJointCertificate

/-! The trace of `(1 + √2)^j` as a test for the third member of Thābit's rule. -/
namespace ThabitPellTest

/-- Twice the rational part of `(1 + √2)^j`. -/
def pellTrace : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | j+2 => 2*pellTrace (j+1)+pellTrace j

private theorem trace_roots {S : Type*} [CommRing S] {u v : S}
    (hs : u+v=2) (hp : u*v= -1) (j : ℕ) : (pellTrace j : S)=u^j+v^j := by
  have f (x : S) (hx : x^2=2*x+1) (k : ℕ) : x^(k+2)=2*x^(k+1)+x^k := by
    rw [pow_add, hx,pow_succ]; ring
  have U : u^2=2*u+1 := by linear_combination u*hs - hp
  have V : v^2=2*v+1 := by linear_combination v*hs - hp
  suffices H : (pellTrace j : S)=u^j+v^j ∧ (pellTrace (j+1):S)=u^(j+1)+v^(j+1) from H.1
  induction j with
  | zero => simp [pellTrace,hs]; ring
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    change ((2*pellTrace (k+1)+pellTrace k:ℕ):S)=u^(k+2)+v^(k+2)
    push_cast; rw [ih.1,ih.2,f u U,f v V]; ring

/-- For odd `j` this identity applies modulo every divisor of the third candidate,
including when the candidate is composite. -/
theorem divisor_iff {p d j : ℕ} (hd : d ∣ 2*p*(p+2)+1) (hj : Odd j) :
    d ∣ pellTrace j ↔ ((2*p+1:ℕ):ZMod d)^(2*j)=1 := by
  let q : ZMod d := ((2*p+1:ℕ):ZMod d)
  have prod : q*(q+2)=1 := by
    have z := (ZMod.natCast_eq_zero_iff ..).mpr hd
    dsimp [q]; push_cast at z ⊢; linear_combination 2*z
  have tr := trace_roots (u:=q+2) (v:= -q) (by ring) (by linear_combination -prod) j
  rw [hj.neg_pow] at tr
  have eqone : q^j*(q+2)^j=1 := by rw [←mul_pow,prod,one_pow]
  rw [←ZMod.natCast_eq_zero_iff]; change _ ↔ q^(2*j)=1
  rw [tr,show 2*j=j+j by omega,pow_add]
  constructor
  · intro h
    have equal : (q+2)^j=q^j := by linear_combination h
    rwa [equal] at eqone
  · intro h; linear_combination q^j*eqone-(q+2)^j*h

/-- A composite passing the long Pell test always passes the short Pell test. -/
theorem composite_exception {p : ℕ} (hp : p.Prime) (hbig : 5≤p) :
    let r := 2*p*(p+2)+1
    ¬r.Prime → r ∣ pellTrace (p*(p+2)) → r ∣ pellTrace (p+2) := by
  let r := 2*p*(p+2)+1
  have op := hp.odd_of_ne_two (by omega)
  have os : Odd (p+2) := by exact Nat.odd_iff.mpr (by have := Nat.odd_iff.mp op; omega)
  change ¬r.Prime → r ∣ pellTrace (p*(p+2)) → r ∣ pellTrace (p+2)
  intro hc h
  apply (divisor_iff (dvd_refl r) os).mpr
  have full := (divisor_iff (dvd_refl r) (op.mul os)).mp h
  have E : 2*(p*(p+2))=r-1 := by dsimp [r]; ring
  rw [E] at full
  exact ThabitJointCertificate.third_fermat_exception hp hbig (by omega : 0<2*p+1) full hc

/-- A successful long test together with a failed short test certifies primality of the third member. -/
theorem prime_of_trace {p : ℕ} (hp : p.Prime) (hbig : 5≤p) :
    let r := 2*p*(p+2)+1
    r ∣ pellTrace (p*(p+2)) → ¬r ∣ pellTrace (p+2) → r.Prime := by
  dsimp only
  intro full short; by_contra no; exact short (composite_exception hp hbig no full)

/-- Failure of the long test proves compositeness. When the short test fails,
the long Pell test is both necessary and sufficient for the third prime. -/
theorem prime_iff_trace {p : ℕ} (hp : p.Prime) (hbig : 5≤p) :
    let r := 2*p*(p+2)+1
    ¬r ∣ pellTrace (p+2) → (r.Prime ↔ r ∣ pellTrace (p*(p+2))) := by
  let r := 2*p*(p+2)+1
  change ¬r ∣ pellTrace (p+2) → (r.Prime ↔ r ∣ pellTrace (p*(p+2)))
  intro short; refine ⟨?_,fun full => prime_of_trace hp hbig full short⟩
  intro hr
  let _ : Fact r.Prime := ⟨hr⟩
  have op := hp.odd_of_ne_two (by omega)
  have os : Odd (p+2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp op; omega)
  apply (divisor_iff (dvd_refl r) (op.mul os)).mpr
  rw [show 2*(p*(p+2))=r-1 by dsimp [r]; ring]
  apply ZMod.pow_card_sub_one_eq_one
  intro hz
  have dvd := (ZMod.natCast_eq_zero_iff ..).mp hz
  have le := Nat.le_of_dvd (by omega : 0<2*p+1) dvd
  dsimp [r] at le; nlinarith only [le,hbig]

#print axioms prime_iff_trace
#print axioms divisor_iff
#print axioms prime_of_trace
end ThabitPellTest
