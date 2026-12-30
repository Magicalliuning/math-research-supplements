import PrefixesPoly

/-! The projection rank enters only the trace direction. This checks the
trace cancellation for every diagonal and polarized basis pair in sections
0..3 and proves that all four coefficient tables are independent of K.
The result allows arbitrary integer M, B and L. -/
namespace Qutrit.PrefixRankInvariant
open Qutrit.BernsteinCore Qutrit.BernsteinPoly Qutrit.PrefixesPoly

abbrev Item := Nat × Nat × Nat

def trPoly (sg par : Int) (xs : List Item) : Poly2 :=
  pSum ((listRange 9).map fun i =>
    matGet (parityPoly par (prefixExpandC xs sg)) i i)

def independent (g : Nat) : Bool :=
  let (sg, par, xs) := prefixBasisGroup g
  (xs.all fun x => (trPoly sg par [x]).isEmpty) &&
    (listRange xs.length).all fun i =>
      (listRange (xs.length - i)).all fun off =>
        (trPoly sg par [xs.getD i (0,0,0), xs.getD (i+off) (0,0,0)]).isEmpty

private theorem flat_congr {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x (by simp),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem expand_irrel (k k' : Nat) {sg par : Int} {xs : List Item}
    (h : (trPoly sg par xs).isEmpty = true) :
    prefixExpand k xs sg par = prefixExpand k' xs sg par := by
  have ht := List.isEmpty_iff.mp h
  have hz (u : Int) : pScale u (trPoly sg par xs) = [] := by
    rw [ht, pScale]
    split <;> rfl
  unfold trPoly at hz
  simp only [prefixExpand, hz]

theorem values_irrel (k k' : Nat) (M B L : Int) {sg par : Int} {xs : List Item}
    (h : (trPoly sg par xs).isEmpty = true) :
    prefixValuesPure k M B L xs sg par = prefixValuesPure k' M B L xs sg par := by
  unfold prefixValuesPure
  rw [expand_irrel k k' h]

theorem group_irrel (k k' : Nat) (M B L : Int) {g : Nat} (hg : independent g = true) :
    prefixGroupEntriesPure k M B L g = prefixGroupEntriesPure k' M B L g := by
  obtain ⟨sg,par,xs,he⟩ : ∃ sg par xs, prefixBasisGroup g = (sg,par,xs) :=
    ⟨_,_,_,rfl⟩
  simp only [independent,he,Bool.and_eq_true,List.all_eq_true] at hg
  have hd : (xs.map fun x => prefixValuesPure k M B L [x] sg par) =
      xs.map fun x => prefixValuesPure k' M B L [x] sg par :=
    List.map_congr_left (fun x hx => values_irrel k k' M B L (hg.1 x hx))
  unfold prefixGroupEntriesPure
  apply congrArg (List.map polysToEntry)
  simp only [prefixGroupPolysPure,he,hd]
  apply flat_congr
  intro i hi
  apply List.map_congr_left
  intro off hoff
  simp only [values_irrel k k' M B L (hg.2 i hi off hoff)]

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def check (s : Nat) : Bool := (prefixSectionGroups s).all independent

theorem check0 : check 0 = true := Eq.refl _
theorem check1 : check 1 = true := Eq.refl _
theorem check2 : check 2 = true := Eq.refl _
theorem check3 : check 3 = true := Eq.refl _

theorem section_irrel (k k' : Nat) (M B L : Int) (s : Nat) (hs : s < 4) :
    prefixSectionEntriesPure k M B L s = prefixSectionEntriesPure k' M B L s := by
  have h : check s = true := by
    have he : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases he with rfl|rfl|rfl|rfl
    · exact check0
    · exact check1
    · exact check2
    · exact check3
  unfold prefixSectionEntriesPure
  exact flat_congr fun g hg => group_irrel k k' M B L (List.all_eq_true.mp h g hg)

#print axioms expand_irrel
#print axioms group_irrel
#print axioms check0
#print axioms check1
#print axioms check2
#print axioms check3
#print axioms section_irrel
end Qutrit.PrefixRankInvariant
