import TuneStep

namespace HalfRuns
namespace Tune

theorem square_unit {a : ℕ} (ha : a^2%3=1) (s : ℕ) : (a^s)^2%3=1 := by
  rw [← pow_mul,mul_comm s 2,pow_mul,Nat.pow_mod,ha,one_pow]
  decide

theorem tune_j {A z : ℕ} (ha : A^2%3=1) (hz : 3 ∣ z) (k : ℕ) :
    ∃ s : ℕ, Target A (11^(s+2)) z (3^(k+1)) := by
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    have h1 : 3 ∣ 8*A*11^(0+2)*z := dvd_mul_of_dvd_right hz _
    unfold Target
    rw [pow_one]
    change (A^2+8*(11^(0+2))^2)%3=8*A*11^(0+2)*z%3
    omega
  | succ k ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨d,hd⟩ := choose_offset (show A^2+8*(11^(s+2))^2 ≡ 8*A*11^(s+2)*z [MOD 3^(k+1)] from hs)
    refine ⟨s+(2*3^k)*d,?_⟩
    rw [show s+2*3^k*d+2=s+2+2*3^k*d by ring,pow_add 11 (s+2),pow_mul 11 (2*3^k),
      pow_succ' 3 (k+1)]
    have hq : 3 ∣ 3^(k+1) := dvd_pow_self 3 (by omega)
    exact target_lift hz (square_unit (by decide : 11^2%3=1) _) hq
      (linear_power (eleven_step k) hq d) hd

theorem pow_stable {a : ℕ} (ha : a^2%3=1) (k n : ℕ) :
    a^(2*3^k*n) ≡ 1 [MOD 3^(k+1)] := by
  rw [pow_mul,pow_mul a, pow_succ' 3]
  simpa only [one_pow] using (Factor.inverse_lift ha k).pow n

theorem retain {A B J K z q : ℕ} (he : Target A J z q) (ha : B ≡ A [MOD q])
    (hj : K ≡ J [MOD q]) : Target B K z q := by
  exact (((ha.pow 2).add ((hj.pow 2).mul_left 8)).trans he).trans
    (((ha.mul_left 8).mul hj).mul_right z).symm

/-- A simultaneous pair of independent infinite exponent progressions. -/
theorem progressions {z : ℕ} (hz : 3 ∣ z) (k : ℕ) :
    ∃ s : ℕ, ∀ m n : ℕ, Target (5^(2*3^k*m+2)) (11^(s+2*3^k*n+2)) z (3^(k+1)) := by
  obtain ⟨s,hs⟩ := tune_j (by decide : (5^2)^2%3=1) hz k
  refine ⟨s,fun m n => retain hs ?_ ?_⟩
  · rw [pow_add 5 (2*3^k*m) 2]
    simpa only [one_mul] using (pow_stable (by decide : 5^2%3=1) k m).mul_right (5^2)
  · rw [show s+2*3^k*n+2=s+2+2*3^k*n by ring,pow_add 11 (s+2)]
    simpa only [mul_one] using (pow_stable (by decide : 11^2%3=1) k n).mul_left (11^(s+2))

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.square_unit
#print axioms HalfRuns.Tune.tune_j
#print axioms HalfRuns.Tune.pow_stable
#print axioms HalfRuns.Tune.retain
#print axioms HalfRuns.Tune.progressions
