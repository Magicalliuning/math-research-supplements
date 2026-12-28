import ThabitPellTest

/-! A gcd sieve for the order of the squared middle term at prime divisors
of the last term. The two components are the coefficients of `(1 + sqrt 2)^j`. -/
namespace ThabitPellRanks

def coeff : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | j+1 => let (a,b) := coeff j; (a+2*b,a+b)

def rankTerm (j : ℕ) : ℕ := if j%2=1 then (coeff j).1 else (coeff j).2

private theorem eval_coeff {F : Type*} [CommRing F] {z : F} (hz : z^2=2) (j : ℕ) :
    (1+z)^j = ((coeff j).1 : F)+(coeff j).2*z ∧
    (1-z)^j = ((coeff j).1 : F)-(coeff j).2*z := by
  induction j with
  | zero => simp [coeff]
  | succ j ih =>
    obtain ⟨u,v⟩ := ih
    simp only [pow_succ,u,v,coeff,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    constructor <;> linear_combination ((coeff j).2:F)*hz

/-- For each individual prime divisor of the third number, the order divides
`j` exactly when that divisor occurs in the indicated positive Pell coefficient. -/
theorem rankTerm_iff {p d j : ℕ} (hd : d.Prime) (hdr : d ∣ 2*p*(p+2)+1) :
    d ∣ rankTerm j ↔ orderOf (((2*p+1:ℕ):ZMod d)^2) ∣ j := by
  let _ : Fact d.Prime := ⟨hd⟩
  let q : ZMod d := ((2*p+1:ℕ):ZMod d)
  let z : ZMod d := q+1
  have h0 := (ZMod.natCast_eq_zero_iff ..).mpr hdr
  push_cast at h0
  have prod : q*(q+2)=1 := by dsimp [q]; push_cast; linear_combination 2*h0
  have sq : z^2=2 := by dsimp [z]; linear_combination prod
  have dt : d≠2 := by rintro rfl; rw [Nat.mul_assoc] at hdr; omega
  have nz : (2:ZMod d)≠0 := by
    have hi : 2<d := by have := hd.two_le; omega
    change ((2:ℕ):ZMod d)≠0
    intro hz; exact (not_le_of_gt hi) (Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff ..).mp hz))
  have z0 : z≠0 := by rintro h; rw [h,zero_pow (by decide),eq_comm] at sq; exact nz sq
  have h := eval_coeff sq j
  rw [show 1+z=q+2 by dsimp [z]; ring, show 1-z= -q by dsimp [z]; ring] at h
  have inv : q^j*(q+2)^j=1 := by rw [←mul_pow,prod,one_pow]
  change d ∣ rankTerm j ↔ orderOf (q^2) ∣ j
  rw [orderOf_dvd_iff_pow_eq_one, pow_right_comm, pow_two]
  have eq : q^j*q^j=1 ↔ (q+2)^j=q^j := by
    constructor
    · intro e; linear_combination q^j*inv-(q+2)^j*e
    · intro e; rwa [e] at inv
  rw [eq,←ZMod.natCast_eq_zero_iff]
  rcases Nat.even_or_odd j with hj|hj
  · have ha := Nat.even_iff.mp hj
    simp only [rankTerm,ha,zero_ne_one,if_false] 
    rw [hj.neg_pow] at h
    rw [h.1,h.2]
    constructor
    · intro h; rw [h,zero_mul,sub_zero,add_zero]
    · intro e
      have v : (2:ZMod d)*((coeff j).2:ZMod d)*z=0 := by linear_combination e
      exact (mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_right z0)).resolve_left nz
  · have ha := Nat.odd_iff.mp hj
    simp only [rankTerm,ha,if_true]
    rw [hj.neg_pow] at h
    have qpow : q^j= -((coeff j).1:ZMod d)+(coeff j).2*z := by linear_combination -h.2
    rw [h.1,qpow]
    constructor
    · intro h; rw [h,neg_zero]
    · intro e
      have v : (2:ZMod d)*((coeff j).1:ZMod d)=0 := by linear_combination e
      exact (mul_eq_zero.mp v).resolve_left nz

#print axioms rankTerm_iff
end ThabitPellRanks
