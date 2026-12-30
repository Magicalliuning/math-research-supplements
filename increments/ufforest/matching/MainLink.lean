import ProjectedMatching
import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import OldIncident
namespace ForestStability
open SimpleGraph

/-- The actual H2 leaf under the merged reduction #403510. -/
theorem latest (h : ShieldSign) : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ G P B e f w sep _
  dsimp only
  intro hu _ _ _
  exact pinned_disjoint h V G P B e f w sep hu

/-- Even the small-cardinality sibling follows from this stronger weighted hypothesis. -/
theorem small (h : ShieldSign) : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G P B e f w sep _
  dsimp only
  intro hu _ _ _
  exact pinned_disjoint h V G P B e f w sep hu

theorem joined : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro V _ G P B e f w touch
  obtain ⟨_,_,hd,he,hf,hne,hep,hfp,heb,hfb⟩ := w
  dsimp only
  intro _ _
  exact ForestRoots.pinned G P B e f hd he hf hne
    (fun t => t.elim hep heb) (fun t => t.elim hfp hfb) touch

/-- Back through #403510, #400119 and #287233 to the original blocked comparison. -/
theorem sameCycle (h : ShieldSign) : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.H2 :=
  OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1.main OMA.solution
    (OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1.main joined (OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.main (small h) (latest h)))

theorem sameCycle_of_matching (h : H2_matching) : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.H2 :=
  sameCycle (shield_of_matching h)

end ForestStability
