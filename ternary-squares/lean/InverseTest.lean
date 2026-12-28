import InverseFormula

namespace HalfRuns
namespace Inverse
open Cross

def Okay (t u : ℕ) : Prop := (t≠3 ∨ u≠5) ∧ (t≠5 ∨ u≠8)

def Return (t u : ℕ) : Prop := ∃ X s r : ℕ, X%27=9 ∧ MirrorDigits (3*u+1) X ∧
  Small t X s ∧ Small u X r

theorem impossible {t u a q : ℕ} (p : Param t u a q) (hc : Nat.Coprime t u)
    (h : ¬Small t (word u a) (q%2)) : ¬Return t u := by
  rintro ⟨X,s,r,hx,hm,hs,hr⟩
  obtain ⟨h1,_,h2⟩ := p.unique hc hx hm hs hr
  have hh : X ≡ word u a [MOD 3^(3*u+1)] :=
    h2.trans (Nat.mod_eq_of_lt (representation (f:=code u a) (fun i => by unfold code;omega) _).1).symm
  have ht := p.gap
  rw [h1] at hs
  exact h ((small_congr (hh.of_dvd (pow_dvd_pow 3 (by omega : 3*t+1≤3*u+1)))).mp hs)

theorem exceptional (h : Return 3 5 ∨ Return 5 8) : False := by
  rcases h with h|h
  · have p : Param 3 5 2 1 := by constructor <;> decide
    have hn : ¬Small 3 (word 5 2) (1%2) := by unfold Cross.Small;decide
    exact impossible p (by decide) hn h
  · have p : Param 5 8 5 3 := by constructor <;> decide
    have hn : ¬Small 5 (word 8 5) (3%2) := by unfold Cross.Small;decide
    exact impossible p (by decide) hn h

theorem viable {t u : ℕ} (ht : 3≤t) (hu : t<u) (hr : u<2*t) (h : Return t u) :
    3*t<2*u ∧ Nat.Coprime t u ∧ Okay t u := by
  obtain ⟨X,s,r,hx,hm,hs,hw⟩ := h
  obtain ⟨_,_,h1,h2,_⟩ := overlapping ht hu hr hx hm hs hw
  refine ⟨h2,h1,?_⟩
  unfold Okay
  by_contra hn
  apply exceptional
  have hv : (t=3 ∧ u=5) ∨ (t=5 ∧ u=8) := by omega
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨X,s,r,hx,hm,hs,hw⟩
  · exact Or.inr ⟨X,s,r,hx,hm,hs,hw⟩

theorem Param.limit_pair {t u a q : ℕ} (p : Param t u a q) (ho : Okay t u) :
    (q%2=0 ∨ 2*(word u a%3^t)+9<3^t) ∧ (a%2=0 ∨ 2*(word u a%3^u)+9<3^u) := by
  have ht := p.three
  have hg := p.gap
  have hr := p.upper
  have ha := p.lo
  have hb := p.hi
  have he := p.eq
  unfold Okay at ho
  by_cases h : 6≤t
  · exact ⟨Or.inr (p.nonmax h (by omega)),Or.inr (p.nonmax (by omega) le_rfl)⟩
  have h1 : t=4 ∧ u=7 ∨ t=5 ∧ u=9 := by omega
  rcases h1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show a=2 by omega,show q=1 by omega]
    decide
  · rw [show a=2 by omega,show q=1 by omega]
    decide

end Inverse
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Inverse.impossible
#print axioms HalfRuns.Inverse.exceptional
#print axioms HalfRuns.Inverse.viable
#print axioms HalfRuns.Inverse.Param.limit_pair
