import ActiveRoots
import ListPhysical

/-! Both quantifier orders for the tests on genuine block-positive
witnesses. One may solve the full system or use the smaller masks.
Failure always returns the same witness frame. -/
noncomputable section
namespace Qutrit.CommonList

def ShortTest (T : FaceSet) (b : Fees) (n : ℕ) : Prop :=
  ∃ v w : ℝ, Sector v w ∧ w ≤ v^2 ∧
    (activeChoices T (marginAt 5 6 b (dir v w))).card ≤ n ∧ ShortSlice T b v w

theorem full_short (b : Fees) :
    Valid b ↔ ShortTest Finset.univ b 22 := by
  have h : Valid b ↔ ValidOn (↑(Finset.univ : FaceSet)) b := by
    rw [Finset.coe_univ,valid_univ]
  rw [h,short_test]
  exact ⟨fun ⟨v,w,hv,hw,hr⟩ => ⟨v,w,hv,hw,(active_bound _ _).1,hr⟩,
    fun ⟨v,w,hv,hw,_,hr⟩ => ⟨v,w,hv,hw,hr⟩⟩

theorem mask_short (b : Fees) (T : FaceSet) (ht : T ∈ selected b) :
    ValidOn (↑T) b ↔ ShortTest T b 11 := by
  have hc := (box_shape _ _ T ht).1
  rw [short_test]
  exact ⟨fun ⟨v,w,hv,hw,hr⟩ => ⟨v,w,hv,hw,(active_bound _ _).2.1 hc.le,hr⟩,
    fun ⟨v,w,hv,hw,_,hr⟩ => ⟨v,w,hv,hw,hr⟩⟩

theorem orbit_short :
    Problem ↔ ∀ V w, Actual V w → ShortTest Finset.univ (prefixFee w) 22 := by
  simp_rw [orbit_list,full_short]

theorem orbit_short_masks :
    Problem ↔ ∀ V w, Actual V w →
      ∀ T ∈ selected (prefixFee w), ShortTest T (prefixFee w) 11 := by
  rw [orbit_list]
  constructor
  · intro h V w ha T ht
    exact (mask_short _ _ ht).mp ((selected_iff _).mp (h V w ha) T ht)
  · intro h V w ha
    exact (selected_iff _).mpr fun T ht => (mask_short _ _ ht).mpr (h V w ha T ht)

theorem short_return {V : Frame} {w : Spec} (ha : Actual V w)
    (hn : ¬ ShortTest Finset.univ (prefixFee w) 22) :
    ∃ T ∈ selected (prefixFee w), ¬ ShortTest T (prefixFee w) 11 ∧
      T.card = 5 ∧ 5 ∈ T ∧ ∃ y ε, Reserve (↑T) (prefixFee w) y ε ∧
        (∑ i, y i * w i) = -ε ∧ ¬ Sep (orbit V y) := by
  rw [← full_short,selected_iff] at hn
  push Not at hn
  obtain ⟨T,ht,hh⟩ := hn
  refine ⟨T,ht,mt (mask_short _ _ ht).mpr hh,hit_failure ha ht ?_⟩
  rw [hit_iff,← exact_dual]
  exact hh

#print axioms orbit_short
#print axioms orbit_short_masks
#print axioms short_return
end Qutrit.CommonList
