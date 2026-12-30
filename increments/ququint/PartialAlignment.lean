import Lines

/-!
# Sufficient alignment restricted to eight or twelve shifts
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintAlignment
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit QuquintHalf
noncomputable section

def sectorOn (ψ : F2 → ℂ) (A : Finset F2) (k : ℝ) : Prop :=
  ∀ u ∈ A, ∃ (v : F2) (γ : ℂ), ‖γ‖ = 1 ∧ ∀ x,
    Real.sqrt k * (‖ψ (x+u)‖ * ‖ψ x‖) ≤
      (γ * (star (ψ (x+u)) * ω ^ (dot v x).val * ψ x)).re

lemma fromSector {ψ : F2 → ℂ} {A : Finset F2} {k : ℝ} (hk : 0 ≤ k)
    (hh : sectorOn ψ A k) : On ψ A k := by
  have h (u) : ∃ v : F2, u ∈ A → k * B ψ u ^ 2 ≤ power ψ u v := by
    by_cases hu : u ∈ A
    · obtain ⟨v,γ,hγ,g⟩ := hh u hu
      refine ⟨v,fun _ => ?_⟩
      let t := fun x => star (ψ (x+u)) * ω ^ (dot v x).val * ψ x
      have hg : Real.sqrt k * B ψ u ≤ (γ * ∑ x, t x).re := by
        unfold B
        rw [mul_sum,mul_sum,Complex.re_sum]
        exact sum_le_sum fun x _ => g x
      have e := hg.trans (Complex.re_le_norm _)
      rw [norm_mul,hγ,one_mul] at e
      have m := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _)
        (show 0 ≤ B ψ u by unfold B; positivity)) e 2
      rw [mul_pow,Real.sq_sqrt hk] at m
      exact m
    · exact ⟨0,fun e => False.elim (hu e)⟩
  choose f hf using h
  refine ⟨f,?_⟩
  rw [mul_sum]
  exact sum_le_sum hf

lemma sumSmall (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hc : C ψ 0 ≤ 137/1625) :
    22294/8125 ≤ ∑ u ∈ pair, B ψ u ∧ 33441/8125 ≤ ∑ u ∈ selected, B ψ u := by
  have h := interpolation ψ hn 12 (by norm_num)
  constructor <;> linarith only [h,hc,pair_sum ψ hn,triple_sum ψ hn]

lemma liftRows (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (A : Finset F2) (ha : A ⊆ S) :
    (∑ u ∈ A, row ψ u) ≤ 25*(purity ψ - 49/625) + 24/625 := by
  rw [← decomposition ψ hn,add_assoc,halves]
  apply le_trans _ (le_add_of_nonneg_left (by unfold zeroCost; positivity))
  exact sum_le_sum_of_subset_of_nonneg ha (fun u _ _ => by unfold row; positivity)

theorem eight (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hc : C ψ 0 ≤ 137/1625) (he : On ψ pair (15/16)) :
    49/625 + 1/25000 ≤ purity ψ := by
  have ht := (sumSmall ψ hn hc).1
  have g := lowerRows ψ pair (15/16) (by norm_num) he (7/100) (by norm_num)
  rw [show pair.card = 8 by decide] at g
  push_cast at g
  have hs := pow_le_pow_left₀ (by norm_num) ht 2
  have h := liftRows ψ hn pair (filter_subset _ _)
  linarith only [g,hs,h]

theorem twelve (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hc : C ψ 0 ≤ 137/1625) (he : On ψ selected (5/6)) :
    49/625 + 1/15625 ≤ purity ψ := by
  have ht := (sumSmall ψ hn hc).2
  have g := lowerRows ψ selected (5/6) (by norm_num) he (3/50) (by norm_num)
  rw [sizeSelected] at g
  push_cast at g
  have hs := pow_le_pow_left₀ (by norm_num) ht 2
  have h := liftRows ψ hn selected (filter_subset _ _)
  linarith only [g,hs,h]

theorem threeDirections (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hw : QuquintFrame.window ψ) (he : On ψ selected (11/16)) :
    1/50 ≤ halfSum ψ := by
  have v0 : 0 ≤ V ψ := by unfold V; positivity
  have hc : C ψ 0 < 137/1625 := by
    apply (QuquintBridge.interval (C ψ 0) (V ψ) v0 ?_).2.1
    unfold V
    rw [mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
    exact hw
  have ht := (sumSmall ψ hn hc.le).2
  have g := lowerRows ψ selected (11/16) (by norm_num) he (1/25) (by norm_num)
  rw [sizeSelected] at g
  push_cast at g
  have hs := pow_le_pow_left₀ (by norm_num) ht 2
  unfold halfSum
  linarith only [g,hs]

theorem restricted :
    ThreeLines ↔
      ∀ ψ, IsNormalized ψ → QuquintFrame.window ψ →
      (∀ f : F2 → F2, (∑ u ∈ selected, power ψ u (f u)) <
        11/16 * ∑ u ∈ selected, (B ψ u)^2) → 12/625 ≤ halfSum ψ := by
  constructor
  · exact fun h ψ hn hw _ => h ψ hn hw
  · intro h ψ hn hw
    by_cases he : On ψ selected (11/16)
    · exact le_trans (by norm_num : (12:ℝ)/625 ≤ 1/50) (threeDirections ψ hn hw he)
    exact h ψ hn hw (fun f => lt_of_not_ge (fun hf => he ⟨f,hf⟩))

end
end QuquintAlignment
