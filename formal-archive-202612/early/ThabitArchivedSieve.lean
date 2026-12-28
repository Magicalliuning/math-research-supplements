import ThabitIntervalSieve

/-! Certificates for sparse lists of candidate exponents. A factor is checked
using a bounded binary exponentiation, without expanding the three integers. -/
namespace ThabitArchivedSieve
open ThabitIntervalSieve (Triple)

def pow2Mod (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%d
  | b+1, e => let z := pow2Mod d b (e/2); (z*z*(if e%2=1 then 2 else 1))%d

private theorem pow2Mod_spec (d bits e : ℕ) (h : e<2^bits) : pow2Mod d bits e ≡ 2^e [MOD d] := by
  induction bits generalizing e with
  | zero =>
    have he : e=0 := by simpa using h
    subst e; simp [pow2Mod,Nat.ModEq]
  | succ b ih =>
    have he : e/2<2^b := by rw [pow_succ] at h; omega
    have sub := ih (e/2) he
    apply (Nat.mod_modEq ..).trans
    have eq : 2^e = 2^(e/2)*2^(e/2)*(if e%2=1 then 2 else 1) := by
      conv_lhs => rw [show e=e/2+e/2+e%2 by omega,pow_add,pow_add]
      by_cases odd : e%2=1
      · simp [odd]
      · simp [show e%2=0 by omega]
    rw [eq]; exact (sub.mul sub).mul_right _

/-- Verify a proper divisor of any of the three members for a large exponent. -/
def test (n d : ℕ) : Bool :=
  let x := 3*pow2Mod d 26 (n-1)
  decide (64≤n ∧ n<2^26 ∧ 1<d ∧ d<2^63) &&
    (x%d==1 || (2*x)%d==1 || (2*x*x)%d==1)

theorem sound {n d : ℕ} (h : test n d=true) : ¬Triple n := by
  unfold test at h; simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hn,hi,hd,lim⟩,hits⟩ := h
  let t := (2:ℕ)^(n-1)
  have tbig : 2^63≤t := Nat.pow_le_pow_right (by decide) (by omega)
  have p1 : ThabitNumber.thabitNumber (n-1)+1=3*t := by unfold ThabitNumber.thabitNumber; dsimp [t]; have := Nat.two_pow_pos (n-1); omega
  have p2 : ThabitNumber.thabitNumber n+1=2*(3*t) := by
    have v := (ThabitJointCertificate.thabit_values n (by omega)).1
    rw [v]; omega
  have p3 : 9*2^(2*n-1)-1+1 = 2*(3*t)*(3*t) := by
    rw [show 2*n-1=(n-1)*2+1 by omega,pow_succ,pow_mul]; dsimp [t]
    rw [Nat.sub_add_cancel (by exact Nat.succ_le_of_lt (by positivity))]; ring
  have xeq : 3*pow2Mod d 26 (n-1) ≡ 3*t [MOD d] :=
    (pow2Mod_spec d 26 (n-1) (by omega)).mul_left 3
  have block {v y : ℕ} (hy : y%d=1) (hx : y ≡ v+1 [MOD d]) (bound : d<v) : ¬v.Prime := by
    have hm : v+1 ≡ 0+1 [MOD d] := by
      apply hx.symm.trans; change y%d=1%d; rwa [Nat.mod_eq_of_lt hd]
    exact Nat.not_prime_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.mp (hm.add_right_cancel' 1)) (by omega) bound
  intro triple
  rcases hits with (h|h)|h
  · exact block h (p1 ▸ xeq) (by omega) triple.1
  · exact block h (p2 ▸ xeq.mul_left 2) (by omega) triple.2.1
  · have pos := Nat.le_mul_self (3*t)
    exact block h (p3 ▸ (xeq.mul_left 2).mul xeq) (by nlinarith only [pos,p3,tbig,lim]) triple.2.2

#print axioms sound
end ThabitArchivedSieve
