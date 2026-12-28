import SharpBounds
import SharpLaw

namespace HalfRuns
namespace Sharp

def km (t X : ℕ) : ℕ := (3^t-1)^2*X%3^(3*t+1)
def kp (t X : ℕ) : ℕ := (3^t+1)^2*X%3^(3*t+1)

theorem km_mod (t X : ℕ) : (3^t-1)^2*X ≡ km t X [MOD 3^(3*t+1)] :=
  (Nat.mod_mod _ _).symm
theorem kp_mod (t X : ℕ) : (3^t+1)^2*X ≡ kp t X [MOD 3^(3*t+1)] :=
  (Nat.mod_mod _ _).symm

/-- Sharp lower bound for the ordinary three-block return.
The equality case fixes the complete low block. -/
theorem minimum_minus {t e X : ℕ} (he : 2≤e) (ht : e<t)
    (hx : 3^e ∣ X) (hn : ¬3^(e+1) ∣ X) (hm : MirrorDigits (3*t+1) X) :
    3*(3^t)^2≤2*km t X+3^e ∧
    (3*(3^t)^2=2*km t X+3^e → 2*(X%3^t)+3^e=3^t) := by
  have h1 : 9≤3^e := Nat.pow_le_pow_right (by decide : 0<3) he
  have h2 : 3*3^e≤3^t := by rw [← pow_succ'];exact Nat.pow_le_pow_right (by decide : 0<3) ht
  by_cases h : 2*(3^t)^2≤km t X
  · have ho := (outside (T:=(3:ℤ)^t) (R:=(3:ℤ)^e) (K:=(km t X:ℤ))
      (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h)).1
    have hv : 3*(3^t)^2<2*km t X+3^e := by exact_mod_cast ho
    exact ⟨hv.le,by omega⟩
  obtain ⟨B,b,hk⟩ := minus_branch he ht hx hn hm (km_mod t X) (lt_of_not_ge h)
  have hw : X%3^t≤B ∨ 2*B+3^e+1=2*(X%3^t) := by have := b.which;omega
  obtain ⟨hl,heq⟩ := minus_lower (T:=(3:ℤ)^t) (R:=(3:ℤ)^e)
    (A:=((X%3^t:ℕ):ℤ)) (B:=(B:ℤ)) (by exact_mod_cast b.v)
    (by exact_mod_cast b.lo) (by exact_mod_cast b.hi) (by exact_mod_cast hw) hk
  refine ⟨by exact_mod_cast hl,fun hv => ?_⟩
  exact_mod_cast (heq (by exact_mod_cast hv)).1

/-- Sharp lower bound for the sign-reversing three-block return. -/
theorem minimum_plus {t e X : ℕ} (he : 2≤e) (ht : e<t)
    (hx : 3^e ∣ X) (hn : ¬3^(e+1) ∣ X) (hm : MirrorDigits (3*t+1) X) :
    9*(3^t)^2+5*3^e*3^t+6*3^e≤6*kp t X ∧
    (9*(3^t)^2+5*3^e*3^t+6*3^e=6*kp t X → X%3^t=3^e) := by
  have h1 : 9≤3^e := Nat.pow_le_pow_right (by decide : 0<3) he
  have h2 : 3*3^e≤3^t := by rw [← pow_succ'];exact Nat.pow_le_pow_right (by decide : 0<3) ht
  by_cases h : 2*(3^t)^2≤kp t X
  · have ho := (outside (T:=(3:ℤ)^t) (R:=(3:ℤ)^e) (K:=(kp t X:ℤ))
      (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h)).2
    have hv : 9*(3^t)^2+5*3^e*3^t+6*3^e<6*kp t X := by exact_mod_cast ho
    exact ⟨hv.le,by omega⟩
  obtain ⟨B,J,hj,b,hk⟩ := plus_branch he ht hx hn hm (kp_mod t X) (lt_of_not_ge h)
  obtain ⟨hl,heq⟩ := plus_lower (T:=(3:ℤ)^t) (R:=(3:ℤ)^e)
    (A:=((X%3^t:ℕ):ℤ)) (B:=(B:ℤ)) (J:=(J:ℤ)) (by exact_mod_cast b.v)
    (by exact_mod_cast b.lo) (by exact_mod_cast b.hi) (by exact_mod_cast hj) (by exact_mod_cast b.which) hk
  refine ⟨by exact_mod_cast hl,fun hv => ?_⟩
  exact_mod_cast (heq (by exact_mod_cast hv)).1

theorem gap_first {t e L x y : ℕ} (hw : SFAWindow L x y) (he : 2≤e) (ht : e<t)
    (hl : 3*t+1≤L) (hx : 3^e ∣ x^2) (hn : ¬3^(e+1) ∣ x^2)
    (hg : 2*km t (x^2)+3^e<3*(3^t)^2 ∨ 6*kp t (x^2)<9*(3^t)^2+5*3^e*3^t+6*3^e) :
    SFAFirst L (x^2) ∧ ¬MirrorDigits (3*t+1) (x^2) := by
  have h : ¬MirrorDigits (3*t+1) (x^2) := by
    intro hm
    rcases hg with h|h
    · exact (not_lt_of_ge (minimum_minus he ht hx hn hm).1) h
    · exact (not_lt_of_ge (minimum_plus he ht hx hn hm).1) h
  exact ⟨window_first hw (fun h' => h (fun i hi => h' i (by omega))),h⟩

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.km_mod
#print axioms HalfRuns.Sharp.kp_mod
#print axioms HalfRuns.Sharp.minimum_minus
#print axioms HalfRuns.Sharp.minimum_plus
#print axioms HalfRuns.Sharp.gap_first
