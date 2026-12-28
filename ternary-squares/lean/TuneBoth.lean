import TuneDigit
import RatioDensity

namespace HalfRuns
namespace Tune

/-- Prescribe an arbitrary 3-adic target, any open positive interval for A/J,
and any lower bound on the first exponent at the same time. -/
theorem tune {z L U C : ℕ} (hz : 3 ∣ z) (hl : 0<L) (hu : L<U) (hc : 0<C)
    (k N : ℕ) :
    ∃ r s : ℕ, N≤r ∧ Target (5^(r+2)) (11^(s+2)) z (3^(k+1)) ∧
      L*11^(s+2)<C*5^(r+2) ∧ C*5^(r+2)<U*11^(s+2) := by
  obtain ⟨s,hs⟩ := progressions hz k
  let d := 2*3^k
  have hd : 0<d := by positivity
  have ha := Nat.one_lt_pow hd.ne' (by decide : 1<5)
  have hb := Nat.one_lt_pow hd.ne' (by decide : 1<11)
  obtain ⟨m,n,h1,h2⟩ := dense ha hb ((show Nat.Coprime 5 11 by decide).pow d d) hl hu hc
    (show 0<5^2*(5^d)^N by positivity) (show 0<11^(s+2) by positivity)
  refine ⟨d*(N+m),s+d*n,le_trans (by omega : N≤N+m) (Nat.le_mul_of_pos_left _ hd),
    hs (N+m) n,?_⟩
  have h3 : 5^(d*(N+m)+2)=5^2*(5^d)^N*(5^d)^m := by
    rw [pow_add 5 _ 2,pow_mul 5 d,pow_add]
    ring
  have h4 : 11^(s+d*n+2)=11^(s+2)*(11^d)^n := by
    rw [show s+d*n+2=s+2+d*n by ring,pow_add 11 (s+2),pow_mul 11 d]
  rw [h3,h4]
  exact ⟨h1,h2⟩

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.tune
