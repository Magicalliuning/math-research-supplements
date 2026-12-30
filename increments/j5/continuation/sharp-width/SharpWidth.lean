import ListWidth
import FiveProfiles
import ThreeData

/-! Exact worst-case local test sizes for real price lists. These
statements do not transfer necessity of five tests to the smaller
class of lists which arise from block-positive matrices. -/
noncomputable section
namespace Qutrit.CommonList

def Suffices (S : Mask) (k : ℕ) : Prop :=
  ∀ b : Fees, (∀ T : Finset (Fin 8), (↑T : Mask) ⊆ S → T.card ≤ k → ValidOn (↑T) b) →
    ValidOn S b

def noSix : Mask := {i | i ≠ 5}

theorem full_width (k : ℕ) : Suffices Set.univ k ↔ 5 ≤ k := by
  constructor
  · intro h
    by_contra! hn
    have hv := h (Five.fees true) (fun T _ ht => Five.all_four T (by omega))
    exact Five.minimum_width.2.2.2.2 ((valid_univ _).mp hv)
  · intro h b ht
    apply (valid_univ _).mpr
    exact (width_five _).mpr fun T hT => ht T (Set.subset_univ _) (hT.trans h)

theorem no_six_width (k : ℕ) : Suffices noSix k ↔ 3 ≤ k := by
  constructor
  · intro h
    by_contra! hn
    have hv := h ThreeTest.b (fun T _ ht => ThreeTest.two_pass T (by omega))
    apply ThreeTest.failure
    intro x hx hs
    apply hv x hx
    intro i hi
    have he : i = 5 := by
      by_contra he'
      exact hi he'
    subst i
    exact hs 5 ThreeTest.no_six
  · intro h b ht
    exact (width_three (S := noSix) (by simp [noSix]) b).mpr
      (fun T hs hT => ht T hs (hT.trans h))

theorem sharp_both :
    (∀ k, Suffices Set.univ k ↔ 5 ≤ k) ∧ (∀ k, Suffices noSix k ↔ 3 ≤ k) :=
  ⟨full_width,no_six_width⟩

#print axioms full_width
#print axioms no_six_width
#print axioms sharp_both
end Qutrit.CommonList
