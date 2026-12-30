import JoinGrid
import RealWeights
namespace ForestStability
open ForestWords.Four
theorem original_iff_grids : AllForests ↔ AllGrids := by
  refine ⟨?_,fun h => forward (shield_of_grid h)⟩
  intro h W _ _ _
  apply segments_iff_grid.mp
  intro w hw a b c d ab ac ad _ _ cd _ _ _ _ _ _
  exact SeriesWords.universal h w hw a b c d ab cd (by simp [ac,ad])

theorem original_iff_second : AllForests ↔
    OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  original_iff_grids.trans grids_iff_matching
end ForestStability
