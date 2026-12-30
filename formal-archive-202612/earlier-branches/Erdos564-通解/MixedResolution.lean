import Mathlib.Tactic

/-! An alternative deletion proof uses a deterministic blue rule for
triples containing both a cross-pool compatible pair and an incompatible
pair. These consequences are independent of the path encoding. -/

namespace MixedResolution

theorem red_dichotomy {V I : Type*} (slot : V → I) (ok : V → V → Prop)
    (same : ∀ x y, slot x = slot y → ok x y)
    (sym : ∀ x y, ok x y → ok y x)
    (red : ∀ x y z, slot x ≠ slot y → ok x y → ok x z ∧ ok y z) :
    (∀ x y, ok x y) ∨ ∀ x y, ok x y → slot x = slot y := by
  by_cases any : ∃ x y, ok x y ∧ slot x ≠ slot y
  · obtain ⟨x,y,h,ne⟩ := any
    left
    intro a b
    have u := (red x y a ne h).1
    have v := (red x y b ne h).1
    by_cases e : slot x = slot a
    · by_cases f : slot x = slot b
      · exact same _ _ (e.symm.trans f)
      · exact sym b a (red x b a f v).2
    · exact (red x a b e u).2
  · right
    intro x y h
    by_contra ne
    exact any ⟨x,y,h,ne⟩

/-- In a blue candidate, each pair of neighbours within a single pool
(or among the ancestors) would have to give the *same* deleted face. -/
theorem blue_cap {V : Type*} [DecidableEq V] (x : V) (A E : Finset V)
    (out : x ∉ A)
    (blue : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ({x,a,b} : Finset V) = E) :
    A.card ≤ 2 := by
  by_contra! bad
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (A.erase a).card by
    rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < ((A.erase a).erase b).card by
    rw [Finset.card_erase_of_mem hb,Finset.card_erase_of_mem ha]; omega)
  obtain ⟨ba,bA⟩ := Finset.mem_erase.mp hb
  obtain ⟨cb,ca'⟩ := Finset.mem_erase.mp hc
  obtain ⟨ca,cA⟩ := Finset.mem_erase.mp ca'
  have eq := (blue a ha c cA ca.symm).trans (blue a ha b bA ba.symm).symm
  have mem : c ∈ ({x,a,b} : Finset V) := by rw [← eq]; simp
  have cx : c ≠ x := by intro e; subst c; contradiction
  simp [cx,ca,cb] at mem

#print axioms red_dichotomy
#print axioms blue_cap
end MixedResolution
