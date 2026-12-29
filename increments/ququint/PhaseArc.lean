import Alignment

/-!
# Independent sector tests for the 24 shifts
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintAlignment
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit
noncomputable section

def InSectors (ψ : F2 → ℂ) (κ : ℝ) : Prop :=
  ∀ u ∈ S, ∃ (v : F2) (γ : ℂ), ‖γ‖ = 1 ∧ ∀ x,
    κ * (‖ψ (x+u)‖ * ‖ψ x‖) ≤
      (γ * (star (ψ (x+u)) * ω ^ (dot v x).val * ψ x)).re

lemma pickRow (ψ : F2 → ℂ) (κ : ℝ) (hk : 0 ≤ κ) (h : InSectors ψ κ) :
    ∃ f, κ^2 * overlap ψ ≤ chosen ψ f := by
  have select (u : F2) : ∃ v : F2, u ∈ S → κ^2 * (B ψ u)^2 ≤ power ψ u v := by
    by_cases hu : u ∈ S
    · obtain ⟨v,γ,hγ,g⟩ := h u hu
      refine ⟨v,fun _ => ?_⟩
      let t := fun x => star (ψ (x+u)) * ω ^ (dot v x).val * ψ x
      have hg : κ * B ψ u ≤ (γ * ∑ x, t x).re := by
        unfold B
        rw [mul_sum,mul_sum,Complex.re_sum]
        exact sum_le_sum fun x _ => g x
      have hh := hg.trans (Complex.re_le_norm _)
      rw [norm_mul,hγ,one_mul] at hh
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hk (by unfold B; positivity)) hh 2
    · exact ⟨0,fun e => False.elim (hu e)⟩
  choose f hf using select
  refine ⟨f,?_⟩
  unfold overlap chosen
  rw [mul_sum]
  exact sum_le_sum hf

theorem sectors (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : InSectors ψ (Real.sqrt (1/2))) :
    49/625 + 1519439/39936000000 ≤ purity ψ := by
  obtain ⟨f,hf⟩ := pickRow ψ _ (Real.sqrt_nonneg _) h
  rw [Real.sq_sqrt (by norm_num)] at hf
  exact halfAligned ψ hn ⟨f, by linarith⟩

theorem coarseSectors (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hc : C ψ 0 ≤ 137/1625) (h : InSectors ψ (Real.sqrt (3/8))) :
    49/625 + 913/12500000 ≤ purity ψ := by
  obtain ⟨f,hf⟩ := pickRow ψ _ (Real.sqrt_nonneg _) h
  rw [Real.sq_sqrt (by norm_num)] at hf
  have h0 : 0 ≤ V ψ := by unfold V; positivity
  linarith only [reduced ψ hn hc f,hf,h0]

theorem minimumLoss {ψ} (hs : QuquintMinimum.Selected ψ) (f : F2 → F2) :
    chosen ψ f + 913/40000 + (625/2)*V ψ < (3/8)*overlap ψ := by
  have v0 : 0 ≤ V ψ := by unfold V; positivity
  have hc : C ψ 0 < 137/1625 := by
    apply (QuquintBridge.interval (C ψ 0) (V ψ) v0 ?_).2.1
    unfold V
    rw [mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
    exact hs.small
  linarith only [hs.below,reduced ψ hs.unit hc.le f]
end
end QuquintAlignment
