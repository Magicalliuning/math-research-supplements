import ThreeBlock

namespace HalfRuns
namespace Sharp
open Tail

/-- Legal blocks have a rigid offset-one midpoint when the first block
is a unit at 3. -/
theorem one_offset {k a b c : ℕ} (hk : 0<k)
    (ha : MirrorDigits k a) (hb : MirrorDigits k b) (hc : MirrorDigits k c)
    (ha' : a<3^k) (hb' : b<3^k) (ha3 : ¬3 ∣ a) (he : a+c=2*b+1) :
    a=b+1 := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  subst k
  have hd {u : ℕ} (hu : MirrorDigits (m+1) u) : u%3≤1 := by
    have := hu 1 (by omega)
    omega
  have h1 := hd ha
  have h2 := hd hb
  have h3 := hd hc
  have h4 : a%3=1 ∧ b%3=0 ∧ c%3=0 := by omega
  have hs {u : ℕ} (hu : MirrorDigits (m+1) u) : MirrorDigits m (u/3) :=
    Coupled.suffix (s:=1) (r:=m) (by rw [add_comm]; exact hu)
  rw [pow_succ] at ha' hb'
  have := binary_line (hs ha) (hs hb) (hs hc) (by omega) (by omega) (by omega)
  omega

theorem split_offset {a b c u v R : ℕ} (hR : 1<R) (hodd : R%2=1) (hu : 2*u<R) (hv : 2*v<R)
    (he : R*a+(v+R*c)=2*(u+R*b)+2) :
    (a+c=2*b ∧ v=2*u+2) ∨ (a+c=2*b+1 ∧ 2*u+2=R+1) := by
  have hl : 2*b≤a+c := by
    by_contra! hh
    have hh' := Nat.mul_le_mul_left R (show a+c+1≤2*b by omega)
    nlinarith only [he,hh',hv,Nat.zero_le v,Nat.zero_le u]
  have hh : a+c≤2*b+1 := by
    by_contra! hh
    have hh' := Nat.mul_le_mul_left R (show 2*b+2≤a+c by omega)
    nlinarith only [he,hh',hu,hR,Nat.zero_le v]
  rcases show a+c=2*b ∨ a+c=2*b+1 by omega with h|h
  · exact Or.inl ⟨h,by nlinarith only [he,congrArg (fun z => R*z) h]⟩
  · have h1 : R+v=2*u+2 := by nlinarith only [he,congrArg (fun z => R*z) h]
    exact Or.inr ⟨h,by omega⟩

theorem two_offset {k a b c u v R : ℕ} (hk : 0<k) (hR : 1<R) (hodd : R%2=1)
    (ha : MirrorDigits k a) (hb : MirrorDigits k b) (hc : MirrorDigits k c)
    (ha' : a<3^k) (hb' : b<3^k) (ha3 : ¬3 ∣ a)
    (hu : 2*u<R) (hv : 2*v<R) (hu' : 3*u<R → 6*u+3≤R)
    (he : R*a+(v+R*c)=2*(u+R*b)+2) :
    (a=b ∧ 6*u+3≤R) ∨ (a=b+1 ∧ 2*u+1=R) := by
  rcases split_offset hR hodd hu hv he with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inl ⟨binary_line ha hb hc ha' hb' h1,hu' (by omega)⟩
  · exact Or.inr ⟨one_offset hk ha hb hc ha' hb' ha3 h1,by omega⟩

end Sharp
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Sharp.one_offset
#print axioms HalfRuns.Sharp.split_offset
#print axioms HalfRuns.Sharp.two_offset
