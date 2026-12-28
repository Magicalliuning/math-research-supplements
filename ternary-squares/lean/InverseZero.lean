import CrossOnly
import InverseWord

namespace HalfRuns
namespace Inverse
open Cross

def repr (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => repr f i+3^i*f i

theorem representation {f : ℕ → ℕ} (hf : ∀ i, f i≤1) (k : ℕ) :
    repr f k<3^k ∧ ∀ i<k, bit (repr f k) i=f i := by
  induction k with
  | zero => exact ⟨by simp [repr],fun i hi => by omega⟩
  | succ k ih =>
    rw [repr]
    have hp : 0<3^k := by positivity
    have ht := ih.1
    refine ⟨?_,?_⟩
    · have h1 := Nat.mul_le_mul_left (3^k) (hf k)
      rw [pow_succ]
      omega
    intro i hi
    rcases lt_or_eq_of_le (show i≤k by omega) with h|h
    · rw [← low_bit h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht,ih.2 i h]
    · subst i
      rw [bit,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt ht,zero_add,Nat.mod_eq_of_lt (by have := hf k;omega)]

def word (u a : ℕ) := repr (code u a) (3*u+1)

theorem get {u a i : ℕ} (hi : i≤3*u) : bit (word u a) i=code u a i :=
  (representation (f:=code u a) (fun j => by unfold code;omega) (3*u+1)).2 i (by omega)

theorem legal (u a : ℕ) : MirrorDigits (3*u+1) (word u a) := by
  apply mirror_iff.mpr
  intro i hi
  change bit (word u a) i≤1
  rw [get (by omega : i≤3*u)]
  unfold code
  omega

theorem Param.laws {t u a q : ℕ} (p : Param t u a q) :
    word u a%27=9 ∧ Law t (word u a) (q%2) 1 ∧ Law u (word u a) (a%2) 1 := by
  have ht := p.three
  have hg := p.gap
  refine ⟨?_,?_,?_⟩
  · have he : ∀ i<3, bit (word u a) i=bit 9 i := by
      intro i hi
      rw [get (by omega : i≤3*u)]
      obtain ⟨h0,h1,h2⟩ := p.bottom
      interval_cases i
      · exact h0
      · exact h1
      · exact h2
    exact equal_mod he
  · intro i hi
    rw [get (by omega : i≤3*u),get (by omega : i+t≤3*u)]
    exact p.code_t hi
  · intro i hi
    rw [get (by omega : i≤3*u),get (by omega : i+u≤3*u)]
    exact p.code_u hi

theorem Param.omitted {t u a q : ℕ} (p : Param t u a q) :
    ∃ i : ℕ, 3≤i ∧ i≤5 ∧ code u a i=0 := by
  have ht := p.three
  have hg := p.gap
  have ha := p.lo
  have hb := p.hi
  by_cases he : 2*a<u+2
  · refine ⟨3,by decide,by decide,?_⟩
    have h1 : level u a 3=2 := Nat.div_eq_of_lt_le (by unfold arg;omega) (by unfold arg;omega)
    rw [code,h1,one,if_neg (by omega)]
    decide
  by_cases h : 3*a≥2*u+2
  · refine ⟨4,by decide,by decide,?_⟩
    have h1 : level u a 4=4 := Nat.div_eq_of_lt_le (by unfold arg;omega) (by unfold arg;omega)
    rw [code,h1,one,if_neg (by omega)]
    decide
  · refine ⟨5,by decide,by decide,?_⟩
    have h1 : level u a 5=4 := Nat.div_eq_of_lt_le (by unfold arg;omega) (by unfold arg;omega)
    rw [code,h1,one,if_neg (by omega)]
    decide

end Inverse
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Inverse.representation
#print axioms HalfRuns.Inverse.get
#print axioms HalfRuns.Inverse.legal
#print axioms HalfRuns.Inverse.Param.laws
#print axioms HalfRuns.Inverse.Param.omitted
