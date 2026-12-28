import ThabitPellTest
import Mathlib.Tactic.NormNum.Prime
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Restrictions on orders at the prime divisors of the third Thābit number. -/
namespace ThabitPellFactorGap

/-- The only possible factorization above the improved cofactor bound. -/
def exceptional (b L : ℕ) : Prop :=
  ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ L = i+j+2*b ∧ b^2 = 2*i*j+1

/-- The quotient `(b²-2ij)` is one modulo four. Values other than one
improve the bound on `L` by a factor of five. -/
theorem factor_gap {p b L i j : ℕ} (hb : Odd b) (hL : Odd L)
    (hi : 0 < i) (hj : 0 < j) (hs : p+2=b*L)
    (hf : (2*L*i+1)*(2*L*j+1)=2*p*(p+2)+1) :
    10*L ≤ b^2+4*b+1 ∨ exceptional b L := by
  have eq : L*b^2 = L*(2*i*j)+i+j+2*b := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*L by have := hL.pos; omega)
    suffices H : 2*L*(L*b^2)+1 = 2*L*(L*(2*i*j)+i+j+2*b)+1 by omega
    calc
      2*L*(L*b^2)+1 = 2*(p+2)^2+1 := by rw [hs]; ring
      _ = 2*p*(p+2)+1+4*(p+2) := by ring
      _ = _ := by rw [←hf,hs]; ring
  have parity : (i+j)%2=1 := by
    have he := congrArg (·%2) eq
    simpa [Nat.add_mod,Nat.mul_mod,Nat.pow_mod, Nat.odd_iff.mp hb, Nat.odd_iff.mp hL] using he.symm
  have prod : 2*i*j%4=0 := by
    have H : i%2=0 ∨ j%2=0 := by omega
    rcases H with H|H
    · obtain ⟨s,hs⟩ := Nat.dvd_of_mod_eq_zero H
      rw [hs]; exact Nat.mod_eq_zero_of_dvd ⟨s*j,by ring⟩
    · obtain ⟨s,hs⟩ := Nat.dvd_of_mod_eq_zero H
      rw [hs]; exact Nat.mod_eq_zero_of_dvd ⟨i*s,by ring⟩
  have sq : b^2%4=1 := by
    obtain ⟨k,h⟩ := hb
    rw [h,show (2*k+1)^2=4*(k*k+k)+1 by ring]; omega
  have lt : 2*i*j<b^2 := by
    by_contra! h; have := Nat.mul_le_mul_left L h; omega
  let k := b^2-2*i*j
  have bk : b^2=2*i*j+k := by dsimp [k]; omega
  have lk : L*k=i+j+2*b := by
    conv_lhs at eq => rw [bk,Nat.mul_add]
    omega
  by_cases one : k=1
  · right; exact ⟨i,j,hi,hj,by simpa [one] using lk,by simpa [one] using bk⟩
  left
  have five : 5≤k := by omega
  have bound := Nat.mul_le_mul_left L five
  have ij : i+j ≤ i*j+1 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    simp only [Nat.succ_mul,Nat.mul_succ,Nat.succ_eq_add_one]; omega
  rw [show 2*i*j=2*(i*j) by ring] at bk
  omega

/-- The exception produces an explicit proper factorization. -/
theorem composite_of_exceptional {p b L : ℕ} (hL : 0<L) (hs : p+2=b*L)
    (h : exceptional b L) : ¬ (2*p*(p+2)+1).Prime := by
  obtain ⟨i,j,hi,hj,he,hb⟩ := h
  have F : (2*L*i+1)*(2*L*j+1)=2*p*(p+2)+1 := by
    have E : 2*L*(L*b^2) = 2*L*(L*(2*i*j)+i+j+2*b) := by
      rw [hb,show L*(2*i*j)+i+j+2*b=L*(2*i*j)+L by omega]; ring
    have H : (2*L*i+1)*(2*L*j+1)+4*(p+2)=2*(p+2)^2+1 := by
      rw [hs]; linear_combination -E
    nlinarith only [H]
  rw [←F,Nat.prime_mul_iff]; intro h
  rcases h with h|h <;> nlinarith [Nat.mul_pos hL hi,Nat.mul_pos hL hj,h.1,h.2]

#print axioms factor_gap
#print axioms composite_of_exceptional
/-- A shared cyclotomic root forces primality unless the displayed small
factorization occurs. The order `L` can itself be composite. -/
theorem prime_of_cyclotomic_factor {p b L d : ℕ} (hb : Odd b) (hL : Odd L)
    (hs : p+2=b*L) (bound : b^2+4*b+1 < 10*L) (safe : ¬ exceptional b L)
    (hd : d.Prime) (hdr : d ∣ 2*p*(p+2)+1) {a : ZMod d}
    (root : (Polynomial.cyclotomic L (ZMod d)).IsRoot a) : (2*p*(p+2)+1).Prime := by
  let r := 2*p*(p+2)+1
  have hrOdd : Odd r := ⟨p*(p+2),by dsimp [r]; ring⟩
  have oddD := Nat.coprime_two_left.mp (hrOdd.coprime_two_left.of_dvd_right hdr)
  have hr : r ≡ 1 [MOD 2*L] := by
    dsimp [r]; rw [show 2*p*(p+2)=2*L*(p*b) by rw [hs]; ring]; simp [Nat.ModEq]
  let _ : Fact d.Prime := ⟨hd⟩
  have nz : (L:ZMod d)≠0 := by
    intro hz
    have dv := (ZMod.natCast_eq_zero_iff ..).mp hz
    have one := (Nat.dvd_add_right (dvd_mul_of_dvd_right (show d ∣ p+2 by rw [hs]; exact dvd_mul_of_dvd_right dv b) (2*p))).mp hdr
    exact hd.not_dvd_one one
  let _ : NeZero (L:ZMod d) := ⟨nz⟩
  have prim := Polynomial.isRoot_cyclotomic_iff.mp root
  have nonzero : a≠0 := by rintro rfl; simpa [zero_pow hL.pos.ne'] using prim.pow_eq_one
  have ldiv : L ∣ d-1 := by rw [prim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one nonzero
  have two : 2 ∣ d-1 := by obtain ⟨u,h⟩ := oddD; exact ⟨u,by omega⟩
  have dm : d ≡ 1 [MOD 2*L] := ((Nat.modEq_iff_dvd' hd.pos).mpr
    (hL.coprime_two_left.mul_dvd_of_dvd_of_dvd two ldiv)).symm
  change r.Prime; by_contra hc
  obtain ⟨v,hv⟩ := hdr
  have vp : 1<v := by
    by_contra! h
    rcases (show v=0 ∨ v=1 by omega) with h|h
    · rw [h,mul_zero] at hv; omega
    · rw [h,mul_one] at hv; exact hc (show (2*p*(p+2)+1).Prime by rwa [hv])
  have vm : v ≡ 1 [MOD 2*L] := by
    have e := (dm.mul_right v).symm; rw [one_mul,←hv] at e; exact e.trans hr
  have param {x : ℕ} (big : 1<x) (eq : x ≡ 1 [MOD 2*L]) : ∃ i : ℕ, 0 < i ∧ x=2*L*i+1 := by
    obtain ⟨i,hi⟩ := eq.symm.dvd'; refine ⟨i,?_,by omega⟩
    by_contra! hn; simp [show i=0 by omega] at hi; omega
  obtain ⟨i,hi,di⟩ := param hd.one_lt dm
  obtain ⟨j,hj,vj⟩ := param vp vm
  have gap := factor_gap hb hL hi hj hs (show (2*L*i+1)*(2*L*j+1)=2*p*(p+2)+1 by rw [←di,←vj,←hv])
  exact gap.elim (Nat.not_le_of_gt bound) safe

#print axioms prime_of_cyclotomic_factor
/-- This version tests a polynomial residue modulo the candidate itself.
A gcd greater than one suffices, including when it equals the candidate. -/
theorem prime_of_cyclotomic_gcd {p b L : ℕ} (hb : Odd b) (hL : Odd L)
    (hs : p+2=b*L) (bound : b^2+4*b+1 < 10*L) (safe : ¬ exceptional b L) :
    let r := 2*p*(p+2)+1
    ∀ a : ZMod r, 1 < Nat.gcd ((Polynomial.cyclotomic L (ZMod r)).eval a).val r → r.Prime := by
  let r := 2*p*(p+2)+1
  change ∀ a : ZMod r, 1 < Nat.gcd ((Polynomial.cyclotomic L (ZMod r)).eval a).val r → r.Prime
  intro a large
  let x : ZMod r := (Polynomial.cyclotomic L (ZMod r)).eval a
  let g := x.val.gcd r
  have pos : 1<g := large
  let d := g.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega : g≠1)
  have de : d∣g := Nat.minFac_dvd g
  have dx : d ∣ x.val := de.trans (Nat.gcd_dvd_left ..)
  have dr : d ∣ r := de.trans (Nat.gcd_dvd_right ..)
  let f := ZMod.castHom dr (ZMod d)
  apply prime_of_cyclotomic_factor hb hL hs bound safe hd dr (a:=f a)
  change (Polynomial.cyclotomic L (ZMod d)).eval (f a)=0
  rw [← Polynomial.map_cyclotomic L f,Polynomial.eval_map_apply]
  change f x = 0
  have z := (ZMod.natCast_eq_zero_iff ..).mpr dx
  simpa only [←map_natCast f x.val,ZMod.natCast_zmod_val] using z

/-- The possible exception can be discarded by one integer square check. -/
theorem square_of_exceptional {b L : ℕ} (h : exceptional b L) :
    ∃ k : ℤ, (L-2*(b:ℤ))^2 = k^2 + 2*((b:ℤ)^2-1) := by
  obtain ⟨i,j,_,_,he,hb⟩ := h
  have eq : (b:ℤ)^2 = 2*(i:ℤ)*j+1 := by exact_mod_cast hb
  refine ⟨(i:ℤ)-j,?_⟩
  rw [he]; push_cast; linear_combination -2*eq

#print axioms prime_of_cyclotomic_gcd
#print axioms square_of_exceptional
/-- In the quadratic range a successful long Pell test proves the third prime as
soon as the Pell trace at the cofactor fails and the exceptional factorization is excluded. -/
theorem prime_of_pell_cofactor {p b L : ℕ} (hp : p.Prime) (big : 5 ≤ p)
    (hb : Odd b) (hL : Odd L) (hprime : L.Prime) (hs : p+2=b*L)
    (bound : b^2+4*b+1 < 10*L) (safe : ¬exceptional b L) :
    let r := 2*p*(p+2)+1
    r ∣ ThabitPellTest.pellTrace (p*(p+2)) → ¬r ∣ ThabitPellTest.pellTrace b → r.Prime := by
  let r := 2*p*(p+2)+1
  change r ∣ _ → ¬r ∣ _ → r.Prime
  intro long short; by_contra hc
  have mid := ThabitPellTest.composite_exception hp big hc long
  have oddM : Odd (p+2) := hs ▸ hb.mul hL
  let q : ZMod r := ((2*p+1:ℕ):ZMod r)
  let z := q^(2*b)
  have zL : z^L=1 := by
    dsimp [z]; rw [←pow_mul, Nat.mul_assoc,←hs]
    exact (ThabitPellTest.divisor_iff (dvd_refl r) oddM).mp mid
  have non : z≠1 := fun hz => short ((ThabitPellTest.divisor_iff (dvd_refl r) hb).mpr hz)
  let _ : Fact L.Prime := ⟨hprime⟩
  let u := (Polynomial.cyclotomic L (ZMod r)).eval z
  have zero : u*(z-1)=0 := by
    have E := congrArg (Polynomial.eval z) (Polynomial.cyclotomic_prime_mul_X_sub_one (ZMod r) L)
    simpa [u,zL] using E
  have g : 1 < u.val.gcd r := by
    by_contra! h
    have pos := Nat.gcd_pos_of_pos_right u.val (show 0<r by dsimp [r]; omega)
    have cop : u.val.Coprime r := by change u.val.gcd r=1; omega
    have unit := (ZMod.isUnit_iff_coprime ..).mpr cop
    rw [ZMod.natCast_zmod_val] at unit
    exact non (sub_eq_zero.mp (unit.mul_right_eq_zero.mp zero))
  exact hc (prime_of_cyclotomic_gcd hb hL hs bound safe z g)

#print axioms prime_of_pell_cofactor
set_option maxRecDepth 16384 in
/-- Primality of `p` and `r`, even with a square residue `q` of odd order,
does not force the short Pell test to fail. Here `q = 935 = 5*187`. -/
theorem short_pell_example : (467:ℕ).Prime ∧ (438047:ℕ).Prime ∧
    438047 ∣ ThabitPellTest.pellTrace 469 ∧ (935:ZMod 438047)^469=1 := by
  have H : (935:ZMod 438047)^469=1 := by decide +kernel
  refine ⟨by norm_num,by norm_num,?_,H⟩
  apply (ThabitPellTest.divisor_iff (p:=467) (d:=438047) (j:=469) (by decide) (by decide)).mpr
  change (935:ZMod 438047)^(2*469)=1
  rw [show 2*469=469*2 by decide,pow_mul,H,one_pow]

#print axioms short_pell_example
end ThabitPellFactorGap
