import weighted.Apply
import sos_l2.Theorem

noncomputable section
namespace Clone2.SOS.WordBound
open Clone2.SOS.Fast Clone2.SOS.L2 Clone2.Physical

theorem exact_charges :
    ledger 218261 241816 certD tagVT finalT = (9716488646640249624995702149275136,9716488646640249612082459557124096) := by
  decide +kernel

theorem omega2_le_weighted :
    omega2 ≤ (575305062316 : ℝ) / 1000000000000 := by
  refine omega2_le_charged certD certScale (by decide)
    tagVT certs keys hkeys hcerts ht0 ht1 objT hobj certBlocks ?_ finalT hmerge_final
    ((575305062316 : ℝ) / 1000000000000) (by norm_num) 218261 241816 (by decide) (by decide) ?_
  · intro p hp
    simp only [certBlocks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact ⟨hblk0_valid, hblk0_eval⟩
    rcases hp with rfl | hp
    · exact ⟨hblk1_valid, hblk1_eval⟩
    rcases hp with rfl | hp
    · exact ⟨hblk2_valid, hblk2_eval⟩
    rcases hp with rfl | hp
    · exact ⟨hblk3_valid, hblk3_eval⟩
    · subst hp; exact ⟨hblk4_valid, hblk4_eval⟩
  · rw [exact_charges]
    norm_num [certScale,scale,max_def]

theorem omega2_bracket_weighted {s : ℝ} (hs : 2 < s)
    (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) :
    (4+s)/16 ≤ omega2 ∧ omega2 ≤ (575305062316 : ℝ) / 1000000000000 :=
  ⟨cycle_lower_bound hs hc, omega2_le_weighted⟩

end Clone2.SOS.WordBound
