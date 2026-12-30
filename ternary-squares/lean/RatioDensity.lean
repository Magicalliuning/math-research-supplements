import RatioNear

namespace HalfRuns
namespace Tune

/-- Ratios of powers hit every positive rational interval, with arbitrary
positive starting factors. The proof only uses finite boxes and integer inequalities. -/
theorem dense {a b L U C X Y : ℕ} (ha : 1<a) (hb : 1<b)
    (hc : a.Coprime b) (hl : 0<L) (hu : L<U) (hC : 0<C) (hx : 0<X) (hy : 0<Y) :
    ∃ m n : ℕ, L*(Y*b^n)<C*(X*a^m) ∧ C*(X*a^m)<U*(Y*b^n) := by
  obtain ⟨i,j,hne,hi,hj⟩ := near_pair ha hb hl hc
  rcases lt_or_gt_of_ne hne with ht|ht
  · let N := U*Y
    have hup : 0<U := by omega
    have h1 : U*Y≤C*X*a^N := by
      have hn := Nat.lt_pow_self (n:=N) ha
      exact le_trans hn.le (Nat.le_mul_of_pos_left _ (by positivity))
    have h2 : L*b^j<U*a^i :=
      hj.trans_le (Nat.mul_le_mul_right _ (show L+1≤U from hu))
    obtain ⟨k,h3,h4⟩ := crossing (by positivity) ht (by positivity) h1 h2
    refine ⟨N+i*k,j*k,?_,?_⟩
    · rw [pow_add,pow_mul a i k,pow_mul b j k]
      apply Nat.lt_of_mul_lt_mul_left (a:=U)
      nlinarith only [h4]
    · rw [pow_add,pow_mul a i k,pow_mul b j k]
      nlinarith only [h3]
  · let N := C*X
    have h1 : C*X≤L*Y*b^N := by
      have hn := Nat.lt_pow_self (n:=N) hb
      exact le_trans hn.le (Nat.le_mul_of_pos_left _ (by positivity))
    have h2 : L*a^i<U*b^j :=
      hi.trans_le (Nat.mul_le_mul_right _ (show L+1≤U from hu))
    obtain ⟨k,h3,h4⟩ := crossing (by positivity) ht (by positivity) h1 h2
    refine ⟨i*k,N+j*k,?_,?_⟩
    · rw [pow_add,pow_mul a i k,pow_mul b j k]
      nlinarith only [h3]
    · rw [pow_add,pow_mul a i k,pow_mul b j k]
      apply Nat.lt_of_mul_lt_mul_left (a:=L)
      nlinarith only [h4]

end Tune
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Tune.dense
