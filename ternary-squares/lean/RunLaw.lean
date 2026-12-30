import RunShape
import RunBits

namespace HalfRuns
namespace Span
open Sharp Cross

def changeAt (X t s i : ℕ) := (bit X i+bit X (i+t)+s)%2

structure Wire (X t e s a l : ℕ) : Prop where
  range : e<t
  e2 : 2≤e
  size : 1≤a ∧ a≤e+1 ∧ 1≤l ∧ l<e
  side : a=l ∨ (a=e+1 ∧ l=e-1)
  front : ∀ i<t, changeAt X t s i=start a i
  back : ∀ i≤t, changeAt X t s (i+t)=after l i

theorem wire {X t e s : ℕ} (he : 2≤e) (ht : e<t)
    (hx : 3^e ∣ X) (hn : ¬3^(e+1) ∣ X)
    (hm : MirrorDigits (3*t+1) X) (hs : Small t X s) :
    ∃ a l : ℕ, Wire X t e s a l := by
  obtain ⟨J,hj,f,heq,hd⟩ := general_shape he ht hx hn hm hs
  obtain ⟨j,d,Z,p⟩ := classify f heq
  have hv := edges he p
  have hp := p.pos
  have hw := p.which
  have hmid : ∀ i : ℕ, i<t → (bit X (i+t)+bit J i+s)%2=0 := by
    intro i hi
    rw [add_comm i t,← block_bit (t:=t) hi]
    rcases hj with ⟨rfl,rfl⟩|⟨rfl,hj⟩
    · omega
    · have h := complement_bit hj (Coupled.mirror_block hm (by omega)) hi
      omega
  have hh : ∀ i : ℕ, i<t → changeAt X t s i=start (j+d) i ∧
      changeAt X t s (i+t)=after (j-d) i := by
    intro i hi
    have h1 := hv i
    rw [low_bit hi,block_bit hi,show t+t+i=i+t+t by omega] at h1
    have h2 := hmid i hi
    unfold changeAt
    omega
  refine ⟨j+d,j-d,ht,he,by omega,by omega,fun i hi => (hh i hi).1,?_⟩
  intro i hi
  rcases lt_or_eq_of_le hi with h|h
  · exact (hh i h).2
  subst i
  have hw0 := hh 0 (by omega)
  have h3 : 3 ∣ X := (dvd_pow_self 3 (by omega : e≠0)).trans hx
  have h0 : bit X 0=0 := by simp [bit,Nat.mod_eq_zero_of_dvd h3]
  have ht' : bit X (t+t+t)+s=1 := by simpa [bit,block] using hd
  have h2 : bit X (t+t)≤1 := mirror_iff.mp hm _ (by omega)
  have h1 : bit X t≤1 := mirror_iff.mp hm _ (by omega)
  have h4 : start (j+d) 0=1 := by rw [start,if_pos (by omega)]
  have h5 : after (j-d) 0=0 := by simp [after]
  have h6 : s≤1 := by omega
  have h7 : bit X (t+t)=1 := by
    simp only [changeAt,zero_add,h0,h4,h5] at hw0
    interval_cases s <;> omega
  rw [changeAt,h7,add_assoc,ht',after,if_neg (by omega)]
  rfl

end Span
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Span.wire
