import CrossCore

namespace HalfRuns
namespace Cross
open Sharp

def bit (X i : ℕ) := X/3^i%3
def head (b i : ℕ) := if i=0 then 1 else if i≤2 then b else 0
def one (j i : ℕ) := if i=j then 1 else 0

theorem block_bit {X s t i : ℕ} (hi : i<t) :
    bit (block X s t) i=bit X (s+i) := by
  unfold bit block
  rw [pow_add,← Nat.div_div_eq_div_mul]
  exact Grow.same_trit (Nat.mod_mod _ _) hi

theorem low_bit {X t i : ℕ} (hi : i<t) : bit (X%3^t) i=bit X i :=
  Grow.same_trit (Nat.mod_mod _ _) hi

theorem complement_bit {J B t i : ℕ} (h : 2*J+2*B+1=3^t)
    (hb : MirrorDigits t B) (hi : i<t) : bit J i+bit B i=1 := by
  induction t generalizing J B i with
  | zero => omega
  | succ t ih =>
    have h1 := hb 1 (by omega)
    rw [pow_succ] at h
    have hv : B%3+J%3=1 := by omega
    cases i with
    | zero => simp only [bit,pow_zero,Nat.div_one];omega
    | succ i =>
      have hh : MirrorDigits t (B/3) :=
        Coupled.suffix (s:=1) (r:=t) (by rw [add_comm];exact hb)
      unfold bit
      rw [pow_succ',← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
      exact ih (by omega) hh (by omega)

theorem beyond {U V i : ℕ} (h : U/27=V/27) (hi : 3≤i) : bit U i=bit V i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold bit
  rw [pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,show (3:ℕ)^3=27 by decide,h]

theorem model {A J C : ℕ} (ha : A%27=9) (he : A+C=2*J+2) (hj : J=A+1 ∨ J+5=A) :
    ∃ b : ℕ, b≤1 ∧ (b=1 → J+5=A) ∧ (b=0 → J=A+1) ∧
      ∀ i : ℕ, (bit A i+bit J i)%2=head b i ∧ (bit J i+bit C i)%2=one 1 i := by
  rcases hj with h|h
  · refine ⟨0,by decide,by omega,fun _ => h,?_⟩
    intro i
    by_cases hi : 3≤i
    · rw [beyond (U:=J) (V:=A) (by omega) hi,beyond (U:=C) (V:=A) (by omega) hi]
      unfold head one
      split_ifs <;> omega
    · interval_cases i <;> norm_num [bit,head,one] <;> omega
  · refine ⟨1,by decide,fun _ => h,by omega,?_⟩
    intro i
    by_cases hi : 3≤i
    · rw [beyond (U:=J) (V:=A) (by omega) hi,beyond (U:=C) (V:=A) (by omega) hi]
      unfold head one
      split_ifs <;> omega
    · interval_cases i <;> norm_num [bit,head,one] <;> omega

end Cross
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Cross.block_bit
#print axioms HalfRuns.Cross.low_bit
#print axioms HalfRuns.Cross.complement_bit
#print axioms HalfRuns.Cross.beyond
#print axioms HalfRuns.Cross.model
