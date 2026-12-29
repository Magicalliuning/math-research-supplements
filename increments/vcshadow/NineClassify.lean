import NineGap
import QuadraticDeficit

/-!
# Gap-one classification of VC-2 antichains on at most nine points

Combining `QuadraticDeficit.gap_one_classify_step` with
`EightClassify.eight_gap_one_classify` and `NineGap.nine_complete` immediately
classifies every nonempty VC-2 antichain `F` with `Large 2 F`,
`(shadow 2 F).card ≤ F.card + 1`, and `(usedPoints F).card ≤ 9` as either a
complete layer `Layer 2 F` or a single-omission layer
`(usedPoints F).powersetCard r \ {X}` with `3 ≤ r` and `(usedPoints F).card = r + 2`.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α]

theorem nine_gap_one_classify [Fintype α]
    {F : Finset (Finset α)} (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hsize : (usedPoints F).card ≤ 9) :
    Layer 2 F ∨
      ∃ r X, 3 ≤ r ∧ (usedPoints F).card = r + 2 ∧
        X ∈ (usedPoints F).powersetCard r ∧ F = (usedPoints F).powersetCard r \ {X} :=
  gap_one_classify_step (m := 9) (by decide)
    (fun _ => eight_gap_one_classify) (fun _ => nine_complete)
    hne hac hv hl hgap hsize

end VCShadow.Sections
#print axioms VCShadow.Sections.nine_gap_one_classify
