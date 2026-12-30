import ThabitDyadicSigma
import Mathlib.Data.Nat.Factorization.Induction

/-! Multiplicative bounds for numbers with no Mersenne prime factor and no prime below five. -/
namespace ThabitDyadicProducts
open ArithmeticFunction
open ThabitDyadicSigma (part sigmaPart)

def Allowed (m : ℕ) := ∀ p, p.Prime → p∣m → 5≤p ∧ ∀ t : ℕ, p+1≠2^t

theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p=p+1 := by
  simpa [Finset.sum_range_succ,add_comm] using (sigma_one_apply_prime_pow (i:=1) hp)

private theorem prime_bounds {p : ℕ} (hp : p.Prime) (five : 5≤p) (nm : ∀ t : ℕ, p+1≠2^t) :
    5*sigmaPart p≤2*p ∧ (p%3=1 → 9*sigmaPart p≤2*p) := by
  let A := part (p+1)
  let v := padicValNat 2 (p+1)
  have pos : 0<p+1 := by omega
  have dv : A∣p+1 := (padicValNat_dvd_iff_le pos.ne').mpr le_rfl
  obtain ⟨b,eq⟩ := dv
  have op := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have one : 1≤v := (padicValNat_dvd_iff_le pos.ne').mp (show 2^1∣p+1 by simp; omega)
  have large : 2≤A := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) one
  have bo : ¬2∣b := by
    intro even; have dv := Nat.mul_dvd_mul_left A even
    rw [←eq] at dv
    exact pow_succ_padicValNat_not_dvd pos.ne' (by simpa only [A,part,pow_succ] using dv)
  have b1 : b≠1 := by rintro rfl; rw [mul_one] at eq; exact nm v eq
  have lb : 3≤b := by omega
  change 5*part (sigma 1 p)≤2*p ∧ _
  simp only [sigmaPart,sigma_prime hp]
  change 5*A≤2*p ∧ (p%3=1 → 9*A≤2*p)
  have base := Nat.mul_le_mul_left A lb
  refine ⟨by omega, ?_⟩
  intro pr
  have b3 : b≠3 := by rintro rfl; omega
  have upper := Nat.mul_le_mul_left A (show 5≤b by omega)
  omega

/-- A composite number congruent to two modulo three satisfies a stronger inequality. -/
theorem bounds (m : ℕ) (hm : 1<m) (ok : Allowed m) :
    5*sigmaPart m≤2*m ∧ (m%3=1 → 9*sigmaPart m≤2*m) ∧
    (m%3=2 → ¬m.Prime → 72*sigmaPart m<7*m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p k hp hk =>
    obtain ⟨five,nm⟩ := ok p hp (dvd_pow_self p hk.ne')
    by_cases single : k=1
    · subst k; simp only [pow_one] at *
      obtain ⟨a,b⟩ := prime_bounds hp five nm
      exact ⟨a,b,fun _ no => False.elim (no hp)⟩
    · have estimate := ThabitDyadicSigma.repeated hp (hp.odd_of_ne_two (by omega)) five (by omega : 2≤k)
      exact ⟨by omega,fun _ => by omega,fun _ _ => estimate⟩
  | coprime a b ha hb cop ia ib =>
    obtain ⟨a0,a1,_⟩ := ia ha fun p pp dv => ok p pp (dvd_mul_of_dvd_left dv b)
    obtain ⟨b0,b1,_⟩ := ib hb fun p pp dv => ok p pp (dvd_mul_of_dvd_right dv a)
    rw [ThabitDyadicSigma.sigmaPart_mul (by omega) (by omega) cop]
    have both := Nat.mul_le_mul a0 b0
    have sp := Nat.mul_pos (Nat.two_pow_pos (padicValNat 2 (sigma 1 a))) (Nat.two_pow_pos (padicValNat 2 (sigma 1 b)))
    change 0<sigmaPart a*sigmaPart b at sp
    refine ⟨by nlinarith only [both,sp],fun _ => by nlinarith only [both,sp], ?_⟩
    intro rem _
    have split : a%3=1 ∨ b%3=1 := by
      rw [Nat.mul_mod] at rem
      have ha3 := Nat.mod_lt a (by decide : 0<3)
      have hb3 := Nat.mod_lt b (by decide : 0<3)
      generalize a%3=x at ha3 rem ⊢; generalize b%3=y at hb3 rem ⊢
      interval_cases x <;> interval_cases y <;> norm_num at *
    rcases split with ar|br
    · have l := Nat.mul_le_mul (a1 ar) b0; nlinarith only [l,sp]
    · have l := Nat.mul_le_mul a0 (b1 br); nlinarith only [l,sp]

#print axioms bounds
end ThabitDyadicProducts
