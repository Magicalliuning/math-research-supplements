import CrossLaw
import InverseParam

namespace HalfRuns
namespace Inverse
open Cross

theorem Param.levels {t u a q : ℕ} (p : Param t u a q) :
    level u a 0=1 ∧ level u a 1=1 ∧ level u a 2=2 := by
  have h1 := p.lo
  have h2 := p.hi
  unfold level arg
  exact ⟨Nat.div_eq_of_lt_le (by omega) (by omega),
    Nat.div_eq_of_lt_le (by omega) (by omega),Nat.div_eq_of_lt_le (by omega) (by omega)⟩

theorem Param.bottom {t u a q : ℕ} (p : Param t u a q) :
    code u a 0=0 ∧ code u a 1=0 ∧ code u a 2=1 := by
  obtain ⟨h0,h1,h2⟩ := p.levels
  have h3 := p.hi
  have h4 := p.lo
  unfold code
  rw [h0,h1,h2,one,if_neg (by omega),one,if_neg (by omega),one,if_neg (by omega)]
  decide

theorem Param.level_t {t u a q i : ℕ} (p : Param t u a q) (hi : i≤2*t) :
    level u a (i+t)=level u a i+one (t+1) i+q := by
  have h0 : 0<u := by have := p.hi;omega
  unfold level
  rw [p.inc.1,Nat.add_mul_div_left _ _ h0,div_step h0]
  simp only [p.carry hi,one]

theorem Param.level_u {t u a q i : ℕ} (p : Param t u a q) :
    level u a (i+u)=level u a i+a := by
  have h0 : 0<u := by have := p.hi;omega
  unfold level
  rw [p.inc.2,Nat.add_mul_div_left _ _ h0]

theorem to_law {x y s b c : ℕ} (h : y=x+c+s) (hl : b+c≤1) :
    ((x+b)%2+y%2+s%2)%2=b+c := by
  rw [Nat.add_mod _ (s%2),← Nat.add_mod (x+b) y,Nat.mod_mod,← Nat.add_mod]
  omega

theorem Param.code_t {t u a q i : ℕ} (p : Param t u a q) (hi : i≤2*t) :
    (code u a i+code u a (i+t)+q%2)%2=head 1 i+one (t+1) i := by
  have ht := p.three
  have hg := p.gap
  have h1 : head 1 (i+t)=0 := by rw [head,if_neg (by omega),if_neg (by omega)]
  have h2 : one (2*u+1) (i+t)=0 := by rw [one,if_neg (by omega)]
  have h3 : one (2*u+1) i=0 := by rw [one,if_neg (by omega)]
  unfold code
  rw [h1,h2,h3,add_zero,add_zero,add_zero]
  apply to_law (p.level_t hi)
  unfold head one
  split_ifs <;> omega

theorem Param.code_u {t u a q i : ℕ} (p : Param t u a q) (hi : i≤2*u) :
    (code u a i+code u a (i+u)+a%2)%2=head 1 i+one (u+1) i := by
  have ht := p.three
  have hg := p.gap
  have h1 : head 1 (i+u)=0 := by rw [head,if_neg (by omega),if_neg (by omega)]
  have h2 : one (2*u+1) (i+u)=one (u+1) i := by unfold one;split_ifs<;>omega
  have h3 : one (2*u+1) i=0 := by rw [one,if_neg (by omega)]
  unfold code
  rw [h1,h2,h3,add_zero,add_zero,p.level_u]
  apply to_law (by omega)
  unfold head one
  split_ifs <;> omega

end Inverse
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Inverse.Param.levels
#print axioms HalfRuns.Inverse.Param.bottom
#print axioms HalfRuns.Inverse.Param.level_t
#print axioms HalfRuns.Inverse.Param.level_u
#print axioms HalfRuns.Inverse.to_law
#print axioms HalfRuns.Inverse.Param.code_t
#print axioms HalfRuns.Inverse.Param.code_u
