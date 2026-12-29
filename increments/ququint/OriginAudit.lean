import FreeOrigin

/-! Exact integer evaluation of the variable-modulus certificate.
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6). -/
namespace QuquintSOS
def table := collect (allTerms rows)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12288 in
theorem totals :
    (table.all (fun z => decide (degree z ≤ 2)) = true) ∧
      bucket 0 table = 10808269022398 ∧ bucket 1 table = -26863002 ∧
      bucket 2 table = -354889587224 := by decide +kernel
end QuquintSOS
