import FilterCore
/- Two tests can each allow every edge yet exclude every permutation together.
   Fin 4 models four labels and four positions. These are tests of
   assignment support, independent of any numerical grid bound. -/
namespace DelacorteFilter.Four
open Finset
abbrev J := Fin 4
def hit (i j : J) : ℤ := if i = j then 1 else 0
def many : Test J J := ⟨hit,2⟩
def few : Test J J := ⟨fun i j => -hit i j,-1⟩
def family (x : Bool) := if x then many else few

/-- A transposition fixes at least two positions. -/
theorem high : ∀ i j : J, ∃ q : Equiv.Perm J, q i = j ∧ many.accepts q := by
  intro i j
  exact ⟨Equiv.swap i j,Equiv.swap_apply_left i j,
    (by unfold Test.accepts; decide +kernel : ∀ a b : J, many.accepts (Equiv.swap a b)) i j⟩

/-- Move every other point cyclically, or use a nonzero translation. -/
theorem low : ∀ i j : J, ∃ q : Equiv.Perm J, q i = j ∧ few.accepts q := by
  let f (i j : J) : Equiv.Perm J :=
    if i=j then (Equiv.swap (i+1) (i+2)).trans (Equiv.swap (i+2) (i+3))
    else Equiv.addRight (j-i)
  have test : ∀ a b, f a b a = b ∧ few.accepts (f a b) := by
    unfold f Test.accepts
    decide +kernel
  exact fun i j => ⟨f i j,test i j⟩

theorem unchanged : step family univ = univ := by
  refine eq_univ_of_forall fun x => (mem_step _).mpr ⟨mem_univ _,fun k => ?_⟩
  cases k
  · obtain ⟨q,e,t⟩ := low x.1 x.2
    exact ⟨q,fun _ => mem_univ _,e,t⟩
  obtain ⟨q,e,t⟩ := high x.1 x.2
  exact ⟨q,fun _ => mem_univ _,e,t⟩

theorem full_core : core family univ = univ := stationary family _ unchanged

theorem impossible (q : Equiv.Perm J) : ¬(many.add few).accepts q := by
  simp [Test.accepts,Test.add,many,few]

theorem incompatible : ¬∃ q : Equiv.Perm J, ∀ k, (family k).accepts q := by
  rintro ⟨q,h⟩
  exact impossible q (Test.both (h true) (h false))

theorem zero : step (fun _ : Unit => many.add few) univ = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x h
  obtain ⟨q,_,_,p⟩ := ((mem_step _).mp h).2 ()
  exact impossible q p

end DelacorteFilter.Four
#print axioms DelacorteFilter.Four.full_core
#print axioms DelacorteFilter.Four.incompatible
#print axioms DelacorteFilter.Four.zero
