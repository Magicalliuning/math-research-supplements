import TernaryWindow
import Mathlib.NumberTheory.Multiplicity

namespace HalfRuns
namespace Tune

def height (r s : ℕ) : ℕ := 10*5^r*11^s

theorem height_ten (r s : ℕ) : 10≤height r s := by
  have h : 0<5^r*11^s := by positivity
  unfold height
  rw [mul_assoc]
  omega

theorem height_a (r s : ℕ) : height r s=2*(5^(r+1)*11^s) := by
  unfold height
  rw [pow_succ]
  ring

theorem height_b (r s : ℕ) : height r s=5*(2*5^r*11^s) := by
  unfold height
  ring

theorem vfive (r s : ℕ) :
    5^(r+2) ∣ 3^(height r s)+1 ∧ ¬ 5^(r+2+1) ∣ 3^(height r s)+1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let m := 5^(r+1)*11^s
  have ho : Odd m := (show Odd 5 from ⟨2,rfl⟩).pow.mul (show Odd 11 from ⟨5,rfl⟩).pow
  have h1 := padicValNat.pow_add_pow (p:=5) (x:=9) (y:=1)
    (show Odd 5 from ⟨2,rfl⟩) (by decide) (by decide) ho
  have hp : padicValNat 5 (9+1)=1 := by
    change padicValNat 5 (5*2)=1
    rw [padicValNat.mul (by decide) (by decide),padicValNat.self (by decide),
        padicValNat.eq_zero_of_not_dvd (by decide : ¬5 ∣ 2)]
  have hm : padicValNat 5 m=r+1 := by
    unfold m
    rw [padicValNat.mul (by positivity) (by positivity),padicValNat.prime_pow,
      padicValNat.pow 11,padicValNat.eq_zero_of_not_dvd (by decide : ¬5 ∣ 11)]
    simp
  rw [one_pow,hp,hm] at h1
  rw [height_a,pow_mul]
  change 5^(r+2) ∣ 9^m+1 ∧ ¬5^(r+2+1) ∣ 9^m+1
  rw [padicValNat_dvd_iff_le (by positivity),padicValNat_dvd_iff_le (by positivity)]
  omega

theorem veleven (r s : ℕ) :
    11^(s+2) ∣ 3^(height r s)-1 ∧ ¬ 11^(s+2+1) ∣ 3^(height r s)-1 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let m := 2*5^r*11^s
  have hm0 : 0<m := by dsimp [m]; positivity
  have h1 := padicValNat.pow_sub_pow (p:=11) (x:=243) (y:=1)
    (show Odd 11 from ⟨5,rfl⟩) (by decide) (by decide) (by decide) hm0.ne'
  have hp : padicValNat 11 (243-1)=2 := by
    change padicValNat 11 (11^2*2)=2
    rw [padicValNat.mul (by decide) (by decide),padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by decide : ¬11 ∣ 2)]
  have hm : padicValNat 11 m=s := by
    unfold m
    rw [padicValNat.mul (by positivity) (by positivity),padicValNat.prime_pow,
      padicValNat.mul (by decide) (by positivity),padicValNat.pow 5,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬11 ∣ 2),
      padicValNat.eq_zero_of_not_dvd (by decide : ¬11 ∣ 5)]
    simp
  rw [one_pow,hp,hm] at h1
  rw [height_b,pow_mul]
  change 11^(s+2) ∣ 243^m-1 ∧ ¬11^(s+2+1) ∣ 243^m-1
  have hh : 1<243^m := Nat.one_lt_pow hm0.ne' (by decide)
  have hp0 : 243^m-1≠0 := by omega
  rw [padicValNat_dvd_iff_le hp0,padicValNat_dvd_iff_le hp0]
  omega

theorem residue_sixteen (r s : ℕ) : (3:ℕ)^(height r s)%16=9 := by
  have ho : Odd (5^(r+1)*11^s) :=
    (show Odd 5 from ⟨2,rfl⟩).pow.mul (show Odd 11 from ⟨5,rfl⟩).pow
  obtain ⟨n,hn⟩ := ho
  rw [height_a,hn,show 2*(2*n+1)=4*n+2 by ring,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
  norm_num

theorem residue_seven (r s : ℕ) : ¬7 ∣ (3:ℕ)^(height r s)-1 := by
  let m := 5^(r+1)*11^s
  have hm : ¬ 3 ∣ m := by
    intro he
    rcases Nat.prime_three.dvd_mul.mp he with h|h
    · exact (by decide : ¬3 ∣ 5) (Nat.prime_three.dvd_of_dvd_pow h)
    · exact (by decide : ¬3 ∣ 11) (Nat.prime_three.dvd_of_dvd_pow h)
  have hh : (3:ℕ)^(height r s)%7≠1 := by
    have he : height r s=6*(m/3)+2*(m%3) := by rw [height_a]; change 2*m=_; omega
    rw [he,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    rcases show m%3=1 ∨ m%3=2 by omega with h|h <;> rw [h] <;> norm_num
  have hp : 0<(3:ℕ)^(height r s) := by positivity
  omega

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.height_ten
#print axioms HalfRuns.Tune.height_a
#print axioms HalfRuns.Tune.height_b
#print axioms HalfRuns.Tune.vfive
#print axioms HalfRuns.Tune.veleven
#print axioms HalfRuns.Tune.residue_sixteen
#print axioms HalfRuns.Tune.residue_seven
