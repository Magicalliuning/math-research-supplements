import TwoWeights

/-! Replace the tests depending on both signs by weak inequalities
whose indices depend only on the first column. This keeps the admissible
second-column section closed when the first column is fixed. -/
noncomputable section
open Set
namespace Qutrit.CommonList
variable {ι : Type*}

def Oriented (S : Set ι) (f g : ι → ℝ) : Prop :=
  (∀ i ∈ S, f i < 0 → 0 ≤ g i) ∧
  ∀ i ∈ S, ∀ j ∈ S, f i < 0 → 0 ≤ f j → 0 ≤ g i * f j - f i * g j

theorem oriented_iff (S : Set ι) (f g : ι → ℝ) :
    Pairs S f g ↔ Oriented S f g := by
  constructor
  · intro h
    have hh (i : ι) (hi : i ∈ S) (hf : f i < 0) := (h.1 i hi).resolve_left (not_le.mpr hf)
    refine ⟨hh,?_⟩
    intro i hi j hj hf hf'
    apply sub_nonneg.mpr
    rcases lt_or_ge (g j) 0 with hg|hg
    · exact h.2 i hi j hj hf hg
    exact (mul_nonpos_of_nonpos_of_nonneg hf.le hg).trans (mul_nonneg (hh i hi hf) hf')
  · intro h
    refine ⟨fun i hi => or_iff_not_imp_left.mpr (fun hn => h.1 i hi (lt_of_not_ge hn)),?_⟩
    intro i hi j hj hf hg
    have hj' : 0 ≤ f j := le_of_not_gt fun hf' => hg.not_ge (h.1 j hj hf')
    exact sub_nonneg.mp (h.2 i hi j hj hf hj')

#print axioms oriented_iff
end Qutrit.CommonList
