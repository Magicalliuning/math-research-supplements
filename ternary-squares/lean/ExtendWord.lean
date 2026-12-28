import InverseExact

namespace HalfRuns
namespace Inverse
open Cross

/-- Continue a given low block by the signed digit rule. -/
def nextBit (X v s i : ℕ) : ℕ :=
  if v≤i ∧ 0<v then
    (nextBit X v s (i-v)+s+head 1 (i-v)+one (v+1) (i-v))%2
  else bit X i%2
termination_by i
decreasing_by omega

theorem bounded (X v s i : ℕ) : nextBit X v s i≤1 := by
  rw [nextBit]
  split <;> omega

def continued (X v s : ℕ) := Inverse.repr (nextBit X v s) (3*v+1)

theorem next_read {X v s i : ℕ} (hi : i≤3*v) :
    bit (continued X v s) i=nextBit X v s i :=
  (representation (bounded X v s) _).2 i (by omega)

theorem next_law {X v s : ℕ} (hv : 3≤v) :
    MirrorDigits (3*v+1) (continued X v s) ∧ Law v (continued X v s) s 1 := by
  constructor
  · apply mirror_iff.mpr
    intro i hi
    change bit (continued X v s) i≤1
    rw [next_read (by omega : i≤3*v)]
    exact bounded _ _ _ _
  intro i hi
  rw [next_read (by omega : i≤3*v),next_read (by omega : i+v≤3*v)]
  have he : nextBit X v s (i+v)=(nextBit X v s i+s+head 1 i+one (v+1) i)%2 := by
    rw [nextBit,if_pos (by omega),Nat.add_sub_cancel]
  have h0 : head 1 i+one (v+1) i≤1 := by unfold head one;split_ifs <;> omega
  rw [he]
  omega

theorem agrees {X v s n : ℕ} (hv : 3≤v) (hn : v≤n) (hl : n≤2*v)
    (hm : MirrorDigits n X)
    (h : ∀ i, i+v<n → (bit X i+bit X (i+v)+s)%2=head 1 i) :
    continued X v s ≡ X [MOD 3^n] := by
  have he (j : ℕ) (hj : j<v) : nextBit X v s j=bit X j := by
    have h0 : bit X j≤1 := mirror_iff.mp hm j (by omega)
    rw [nextBit,if_neg (by omega)]
    omega
  apply equal_mod
  intro j hj
  rw [next_read (by omega : j≤3*v)]
  by_cases ha : j<v
  · exact he j ha
  have h0 : bit X j≤1 := mirror_iff.mp hm j hj
  have h1 := h (j-v) (by omega)
  rw [show j-v+v=j by omega] at h1
  rw [nextBit,if_pos (by omega),he (j-v) (by omega),one,if_neg (by omega)]
  omega

theorem not_top {X v i : ℕ} (hv : 3≤v) (hx : X%27=9) (hm : MirrorDigits (3*v+1) X)
    (hi : 3≤i) (hl : i<v) (hz : bit X i=0) : 2*(X%3^v)+9<3^v := by
  have f := fixed_face hv hx hm
  have hb := f.size.2.2.1
  by_contra! hn
  have h1 := complement_bit (J:=4) (B:=X%3^v) (by omega : 2*4+2*(X%3^v)+1=3^v)
    f.ma hl
  have h2 : bit 4 i=0 := by
    have h3 := Nat.pow_le_pow_right (by decide : 0<3) hi
    rw [bit,Nat.div_eq_of_lt (by omega : 4<3^i),Nat.zero_mod]
  rw [h2,low_bit hl,hz] at h1
  omega

end Inverse
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Inverse.bounded
#print axioms HalfRuns.Inverse.next_read
#print axioms HalfRuns.Inverse.next_law
#print axioms HalfRuns.Inverse.agrees
#print axioms HalfRuns.Inverse.not_top
