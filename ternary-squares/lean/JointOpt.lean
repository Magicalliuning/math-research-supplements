import JointUpper

namespace HalfRuns
namespace Joint
open Sharp

theorem target_upper {t A : ℕ} (ht : 2≤t) (hA : Legal t A) :
    score t (target t A)≤limit t A := by
  obtain ⟨h1,h2,h3⟩ := scale ht
  rcases le_or_gt A (lead t) with ha|ha
  · unfold score minus plus target limit
    rw [if_pos ha,if_pos ha]
    apply max_le
    · apply le_trans (Nat.mod_le _ _)
      rw [mul_comm A]
      exact Nat.mul_le_mul_right A (Nat.pow_le_pow_left (by omega) 2)
    · rw [mul_comm A]
      exact Nat.mod_le _ _
  have h0 : 1≤3^t := by omega
  have hh := limit_hi ha
  have ht' : (target t A:ℤ)=A+(3:ℤ)^t*half t+((3:ℤ)^t)^2*lead t := by
    rw [target,if_neg (not_le_of_gt ha)]
    push_cast
    rfl
  have hw : ((3^(3*t):ℕ):ℤ)=((3:ℤ)^t)^3 := by exact_mod_cast three_mod t
  unfold score minus plus
  apply max_le
  · apply reduced_le (Y:=(limit t A:ℤ)) (r:=(half t:ℤ)-2*lead t+3^t*lead t)
      (by omega) le_rfl
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h0,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,ht',hw,hh]
    exact upper_m (by omega)
  · obtain ⟨Y,r,hy,hk,he⟩ := upper_p (T:=(3:ℤ)^t) (S:=(lead t:ℤ)) (m:=(half t:ℤ))
      (A:=(A:ℤ)) (by exact_mod_cast h1) (by omega) (by omega) (by omega)
      (by exact_mod_cast hA.small)
    apply reduced_le (Y:=Y) (r:=r) hy (by rwa [hh])
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,ht',hw]
    exact he

theorem target_exact {t A : ℕ} (ht : 2≤t) (hA : Legal t A) :
    Legal (3*t) (target t A) ∧ target t A%3^t=A ∧ score t (target t A)=limit t A := by
  have h := legal_target ht hA
  have ha := target_low hA.fit
  have hl := (bound ht h.mirror).1
  rw [ha] at hl
  exact ⟨h,ha,le_antisymm (target_upper ht hA) hl⟩

/-- Fixed-low-block minimum and unique attaining word, valid with no
assumption about the digits above the three blocks. -/
theorem optimum {t X : ℕ} (ht : 2≤t) (hm : MirrorDigits (3*t) X) :
    limit t (X%3^t)≤score t X ∧
    (score t X=limit t (X%3^t) ↔ X%3^(3*t)=target t (X%3^t)) := by
  have h := bound ht hm
  refine ⟨h.1,h.2,?_⟩
  intro he
  obtain ⟨A,B,C,hA,ha,_⟩ := three_split hm
  subst A
  obtain ⟨hh,_,hh'⟩ := target_exact ht ha
  exact (score_equal (he.trans (Nat.mod_eq_of_lt hh.fit).symm)).trans hh'

/-- Apply the joint test at any interior cut, with no divisibility of L by t. -/
theorem interior {L x y s t : ℕ} (hw : SFAWindow L x y) (ht : 2≤t)
    (hl : s+3*t≤L)
    (h : let Z := x^2/3^s
         score t Z<limit t (Z%3^t) ∨
         (score t Z=limit t (Z%3^t) ∧ Z%3^(3*t)≠target t (Z%3^t))) :
    SFAFirst L (x^2) ∧ ¬MirrorDigits (3*t) (x^2/3^s) := by
  have hb : ¬MirrorDigits (3*t) (x^2/3^s) := by
    intro hm
    obtain ⟨h1,h2⟩ := optimum ht hm
    rcases h with h|h
    · exact (not_lt_of_ge h1) h
    · exact h.2 (h2.mp h.1)
  refine ⟨window_first hw ?_,hb⟩
  intro hm
  exact hb (Coupled.suffix (s:=s) (fun i hi => hm i (by omega)))

end Joint
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Joint.target_upper
#print axioms HalfRuns.Joint.target_exact
#print axioms HalfRuns.Joint.optimum
#print axioms HalfRuns.Joint.interior
