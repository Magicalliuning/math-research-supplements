import JointCarry

namespace HalfRuns
namespace Joint

theorem Frame.low_carry {T S m A B C J c X q : ℤ} (f : Frame T S m A B C J)
    (hlo : X≤lo T A) (hh : S<A → X≤hi T m A)
    (hp : 0<X) (hx : X=A+T*(B-2*A)+T^2*c) (hc : c=A+C-2*B+T*q) :
    0<c ∧ c=A+C-2*B ∧ c≤A+1 := by
  have he := f.scale
  have hs := f.large
  have hm := f.half
  have hj := f.j0
  have hf := f.pair
  have ht : 1<T := by omega
  have hb : 2*B<T := by omega
  obtain ⟨h1,h2,h3⟩ := down ht f.low f.a f.b0 hb hp hlo hx
  rcases normalize ht f.a f.b0 hb f.c0 f.c hc h1 h2 h3 f.same with h|h
  · exact ⟨h.1,h.2,h2⟩
  · rw [h.1] at hx
    rcases le_or_gt A S with ha|ha
    · have ht' := mul_pos (by omega : 0<T) (by omega : 0<T+B-4*A)
      unfold lo at hlo
      nlinarith only [hx,hlo,ht']
    · have hh' := hh ha
      have ht' := mul_pos (by omega : 0<T) (by omega : 0<B-m)
      unfold hi at hh'
      nlinarith only [hx,hh',ht']

theorem Frame.high_carry {T S m A B C J d Y q : ℤ} (f : Frame T S m A B C J)
    (hlo : Y≤lo T A) (hh : S<A → Y≤hi T m A)
    (hp : 0<Y) (hy : Y=A+T*(B+2*A)+T^2*(d-1)) (hd : d=A+C-2*J+T*q) :
    (0<d ∧ d=A+C-2*J ∧ d<A+1) ∨ (A≤S ∧ B=0 ∧ C=0 ∧ Y=lo T A) := by
  have he := f.scale
  have hs := f.large
  have hm := f.half
  have hj := f.j0
  have hb := f.b0
  have hf := f.pair
  have ht : 1<T := by omega
  obtain ⟨h1,h2,h3,h4⟩ := up (J:=J) ht f.a hb (by omega) (by omega) hp hlo hy
  rcases normalize ht f.a hj (by omega) f.c0 f.c hd h1 h2 h3 f.flip with h|h
  · have hne : d≠A+1 := by
      intro had
      have hB := (h4 had).1
      have hC := f.c
      omega
    exact Or.inl ⟨h.1,h.2,by omega⟩
  · obtain ⟨hB,hY⟩ := h4 h.1
    right
    refine ⟨?_,hB,h.2.1,hY⟩
    by_contra! hn
    exact (not_lt_of_ge (hh hn)) ((high_less he hs hm hn).trans_eq hY.symm)

theorem Frame.shape {T S m A B C J c d X Y p q : ℤ} (f : Frame T S m A B C J)
    (hlo : X≤lo T A) (hhi : Y≤lo T A)
    (hh : S<A → X≤hi T m A) (hh' : S<A → Y≤hi T m A)
    (hp : 0<X) (hp' : 0<Y)
    (hx : X=A+T*(B-2*A)+T^2*c) (hy : Y=A+T*(B+2*A)+T^2*(d-1))
    (hc : c=A+C-2*B+T*p) (hd : d=A+C-2*J+T*q) :
    (A≤S ∧ B=0 ∧ C=0 ∧ Y=lo T A) ∨ (S<A ∧ B=m ∧ C=S ∧ X=hi T m A) := by
  obtain ⟨h1,h2,h3⟩ := f.low_carry hlo hh hp hx hc
  rcases f.high_carry hhi hh' hp' hy hd with ⟨h4,h5,h6⟩|h
  · have ht := f.scale
    have hm := f.half
    have hj := f.pair
    have ha := f.a
    have hbc := f.sides
    have hC := f.top
    have hh0 : S≤C := by omega
    have hB : B=m := by omega
    have hC' : C=S := by omega
    have ha' : S<A := by omega
    have hc' : c=A+1 := by omega
    right
    refine ⟨ha',hB,hC',?_⟩
    rw [hx,hB,hc']
    unfold hi
    ring
  · exact Or.inl h

end Joint
end HalfRuns

/- Axiom inventory of every theorem in this file. -/
#print axioms HalfRuns.Joint.Frame.low_carry
#print axioms HalfRuns.Joint.Frame.high_carry
#print axioms HalfRuns.Joint.Frame.shape
