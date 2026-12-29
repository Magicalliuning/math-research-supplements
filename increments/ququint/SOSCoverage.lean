import SOSGrid

/-! Verification of the rows, their supports and the disjoint energy orbits.
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6). -/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit
namespace QuquintSOS

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
theorem rows_ok : ∀ r ∈ rows, rowOK r := by
  unfold rowOK atomOK
  decide +kernel

end QuquintSOS
