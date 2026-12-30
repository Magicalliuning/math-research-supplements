import Entry
import MarkGrid

/-! Exact scope of the matching step in the submitted reduction.
Liuning Peng with OpenAI Codex (GPT-6). -/
namespace ForestStability
open SimpleGraph

def AllGrids : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W], 6 ≤ Fintype.card W → MatchedGrid W

theorem grids_iff_matching : AllGrids ↔
    OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  constructor
  · intro grids W _ _ card _ w hw a b c d ab ac ad bc bd cd we wf za zb zc zd
    have sign : Segments W := segments_iff_grid.mpr (grids W card)
    exact sub_nonneg.mp (sign w hw a b c d ab ac ad bc bd cd we wf za zb zc zd)
  intro h W _ _ card
  apply segments_iff_grid.mp
  intro w hw a b c d ab ac ad bc bd cd we wf za zb zc zd
  exact sub_nonneg.mpr (h W card w hw a b c d ab ac ad bc bd cd we wf za zb zc zd)

theorem shield_of_grid (h : AllGrids) : ShieldSign := by
  intro W _ _ card w nw a b c d ab ac ad bc bd cd we wf _ wad wbc _
  have sign : Segments W := segments_iff_grid.mpr (h W (by omega))
  exact sign w nw.nonneg a b c d ab ac ad bc bd cd we wf
    (by rw [wad,mul_zero]) (by rw [wbc,zero_mul])
    (by rw [wbc,mul_zero]) (by rw [wad,zero_mul])
end ForestStability
