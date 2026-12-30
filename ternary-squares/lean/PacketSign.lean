import Repunit105

namespace HalfRuns
namespace Grow

def alt (s : ℤ) : List ℤ → List ℤ
  | [] => []
  | a::l => (s*a)::alt (-s) l

def even_powers : List ℤ → List ℤ
  | [] => []
  | a::l => if l.isEmpty then [a] else a::0::even_powers l

theorem eval_alt (t s : ℤ) (l : List ℤ) : eval t (alt s l)=s*eval (-t) l := by
  induction l generalizing s with
  | nil => simp [alt,eval]
  | cons a l ih =>
    rw [alt,eval,eval,ih]
    ring

theorem eval_even_powers (t : ℤ) (l : List ℤ) :
    eval t (even_powers l)=eval (t^2) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [even_powers,eval]
    split
    · have he : l=[] := by cases l <;> simp_all
      simp [he,eval]
    · rw [eval,eval,ih]
      ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem p_doubling : pmul p (alt 1 p) = even_powers p := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem q_doubling : pmul q (alt 1 q) = even_powers q := by decide

theorem double_p (t : ℤ) : P (t^2)=P t*P (-t) := by
  unfold P
  rw [← eval_even_powers,← p_doubling,eval_mul,eval_alt,one_mul]

theorem double_q (t : ℤ) : Q (t^2)=Q t*Q (-t) := by
  unfold Q
  rw [← eval_even_powers,← q_doubling,eval_mul,eval_alt,one_mul]

theorem half_dvd {H a b A B : ℕ} (sp : Split H a b) (sq : Split (H^2) A B) :
    a ∣ A ∧ b ∣ B := by
  constructor
  · apply Int.natCast_dvd_natCast.mp
    rw [sp.pval,sq.pval,Nat.cast_pow,double_p]
    exact dvd_mul_right _ _
  · apply Int.natCast_dvd_natCast.mp
    rw [sp.qval,sq.qval,Nat.cast_pow,double_q]
    exact dvd_mul_right _ _

end Grow
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Grow.eval_alt
#print axioms HalfRuns.Grow.eval_even_powers
#print axioms HalfRuns.Grow.p_doubling
#print axioms HalfRuns.Grow.q_doubling
#print axioms HalfRuns.Grow.double_p
#print axioms HalfRuns.Grow.double_q
#print axioms HalfRuns.Grow.half_dvd
