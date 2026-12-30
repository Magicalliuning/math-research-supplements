import SOSCoverage
import SOSCost
import SOSOrbit
import SOSBound

/-!
# A strict bound for arbitrary phases on a seventeen-site magnitude array
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintSOS
open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintCoarse QuquintAlignment

theorem all_phases (ψ : F2 → ℂ) (h : ∀ x, ‖ψ x‖ = ‖plus x‖) :
    IsNormalized ψ ∧ 140631233393043/1792717940250000 ≤ purity ψ := by
  obtain ⟨hn,hp⟩ := split ψ h
  refine ⟨hn,?_⟩
  obtain ⟨ξ,hξ,e⟩ := represent ψ h
  have he := certified ξ hξ rows rows_ok nodup inside
  rw [audited,← e] at he
  push_cast at he
  linarith only [hp,he]

theorem strict (ψ : F2 → ℂ) (h : ∀ x, ‖ψ x‖ = ‖plus x‖) :
    49/625 + 1/25000 < purity ψ := by
  linarith only [(all_phases ψ h).2]

theorem compensation (ψ : F2 → ℂ) (h : ∀ x, ‖ψ x‖ = ‖plus x‖) :
    let c := QuquintDeficit.C ψ 0
    13/12 * (c - 1/25) * (37/325 - c) + 1/25000 < V ψ + off ψ := by
  intro c
  unfold c
  linarith only [strict ψ h,formula ψ (all_phases ψ h).1]
end QuquintSOS
