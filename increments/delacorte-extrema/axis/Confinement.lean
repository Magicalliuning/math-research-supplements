import SixSeats
import SideGroup
import LeftDone
import Right23
namespace DelacorteRadialBound.Eight
open Finset

def inherited (q : Layout) := q 59=0 ∧ q 29=63 ∧ q 47=7 ∧ q 35=56 ∧
    q 23=57 ∧ (q 11=23 ∨ q 11=47)

def residual (q : Layout) := q 59=0 ∧ q 29=63 ∧ q 47=7 ∧ q 35=56 ∧
    q 23=57 ∧ q 41=62 ∧ q 11=23 ∧ q 53=1 ∧ q 17=47 ∧ q 62=6 ∧ (q 19=58 ∨ q 19=61)

theorem force (q : Layout) (h : inherited q) (ex : 550468 < objective q) :
    residual q := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have s := region q a b c d e f ex
  have h1 := edge q a b c d e f
  have h2 := left q a b c d e f
  simp only [mem_insert,mem_singleton] at s
  rcases s with g|g|g|g|g|g
  · exact False.elim (ex.not_ge (h1 (.inl g)))
  · exact False.elim (ex.not_ge (h1 (.inr (.inl g))))
  · exact False.elim (ex.not_ge (h2 (.inl g)))
  · exact False.elim (ex.not_ge (h2 (.inr g)))
  · exact False.elim (ex.not_ge (h1 (.inr (.inr g))))
  · exact ⟨a,b,c,d,e,g,right_restrict q a b c d e f g ex⟩

theorem exact_residual :
    (∀ q, inherited q → objective q ≤ 550468) ↔
    (∀ q, residual q → objective q ≤ 550468) := by
  constructor
  · rintro h q ⟨a,b,c,d,e,_,f,_⟩
    exact h q ⟨a,b,c,d,e,.inl f⟩
  intro h q i
  exact le_of_not_gt (fun big => big.not_ge (h q (force q i big)))

end DelacorteRadialBound.Eight
#check DelacorteRadialBound.Eight.exact_residual
#print axioms DelacorteRadialBound.Eight.force
#print axioms DelacorteRadialBound.Eight.exact_residual
