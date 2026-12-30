import ListBoxes
import ListMargin

/-! Spectral form of the original problem with witness-dependent
five-position tests. A failed mask gives a strict violation with
exactly its five gaps, in the same nine-column complex frame. -/
noncomputable section
open Set
namespace Qutrit.CommonList

def Hit (w : Spec) (T : FaceSet) : Prop :=
  ∃ v r : ℝ, Sector v r ∧ r ≤ v^2 ∧ Slice (↑T) (prefixFee w) v r

theorem hit_iff (w : Spec) (T : FaceSet) :
    Hit w T ↔ prefixFee w ∈ Envelope (↑T) := by
  rw [← exact_dual,two_variable]
  rfl

theorem orbit_list :
    Problem ↔ ∀ V w, Actual V w → Valid (prefixFee w) := by
  simp_rw [full_iff,all_gaps]

theorem orbit_hits :
    Problem ↔ ∀ V w, Actual V w → ∀ T ∈ selected (prefixFee w), Hit w T := by
  simp_rw [orbit_list,selected_iff,two_variable,Hit]

theorem hit_failure {V : Frame} {w : Spec} (ha : Actual V w) {T : FaceSet}
    (ht : T ∈ selected (prefixFee w)) (hn : ¬ Hit w T) :
    T.card = 5 ∧ 5 ∈ T ∧ ∃ y ε, Reserve (↑T) (prefixFee w) y ε ∧
      (∑ i, y i * w i) = -ε ∧ ¬ Sep (orbit V y) := by
  obtain ⟨h1,h2⟩ := box_shape _ _ T ht
  exact ⟨h1,h2,actual_reserve ha (mt (hit_iff w T).mpr hn)⟩

theorem bad_mask_iff :
    (¬ Problem) ↔ ∃ (V : Frame) (w : Spec) (T : FaceSet), Actual V w ∧
      T ∈ selected (prefixFee w) ∧ T.card = 5 ∧ 5 ∈ T ∧
      ∃ y ε, Reserve (↑T) (prefixFee w) y ε ∧
        (∑ i, y i * w i) = -ε ∧ ¬ Sep (orbit V y) := by
  constructor
  · intro h
    rw [orbit_hits] at h
    push Not at h
    obtain ⟨V,w,ha,T,ht,hn⟩ := h
    exact ⟨V,w,T,ha,ht,hit_failure ha ht hn⟩
  · rintro ⟨V,w,T,ha,_,_,_,y,ε,hr,_,hn⟩ hh
    exact hn (hh y hr.2.1 hr.2.2.1 V ha.1)

#check Qutrit.Problem
#check orbit_hits
#print axioms hit_iff
#print axioms orbit_hits
#print axioms hit_failure
#print axioms bad_mask_iff
end Qutrit.CommonList
