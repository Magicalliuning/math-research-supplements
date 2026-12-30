import Balance

/-!
# A joint necessary profile for the global ququint bound
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/
namespace QuquintBalance
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintMinimum
open QuquintHalf QuquintDeficit QuquintAlignment
noncomputable section

def localCost (ψ : F2 → ℂ) (u : F2) :=
  (C ψ u - 24/625)^2 + ∑ w ∈ S, (‖G ψ u w‖ - 1/625)^2

lemma localRow (ψ : F2 → ℂ) (u : F2) :
    row ψ u = 1/625 + 25*localCost ψ u - 2/25 * d ψ u := by
  have he (w : F2) : (‖G ψ u w‖-1/625)^2 =
      ‖G ψ u w‖^2 - (2/625)*‖G ψ u w‖ + (1/625)^2 := by ring
  rw [rowFormula]
  unfold localCost d
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,sizeS,nsmul_eq_mul]
  ring

lemma evenRow (ψ : F2 → ℂ) (u : F2) : row ψ (-u) = row ψ u := by
  rw [rowFormula,rowFormula]
  simp [even_C,even_G]

lemma doubleSelected (u : F2) : u + u ∈ selected ↔ u ∈ selected := by
  revert u
  decide

lemma doubleSum (f : F2 → ℝ) :
    (∑ u ∈ selected, f (u+u)) = ∑ u ∈ selected, f u := by
  let g := fun u => if u ∈ selected then f u else 0
  have hs : selected ⊆ S := filter_subset _ _
  have e : (∑ u ∈ S, g u) = ∑ u ∈ selected, f u := by
    unfold g
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  rw [← e,← twiceSum g]
  unfold g
  simp_rw [doubleSelected]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]

theorem lowPair {ψ} (h : halfSum ψ < 12/625) :
    ∃ u ∈ selected, row ψ u < 1/625 ∧ row ψ u + row ψ (u+u) < 2/625 := by
  obtain ⟨x,hx,hmin⟩ := selected.exists_min_image (fun u => row ψ u + row ψ (u+u))
    (card_pos.mp (by rw [sizeSelected]; norm_num))
  have m : (∑ _ ∈ selected, (row ψ x + row ψ (x+x))) ≤
      ∑ u ∈ selected, (row ψ u + row ψ (u+u)) := sum_le_sum fun u hu => hmin u hu
  rw [sum_const,sizeSelected,nsmul_eq_mul,sum_add_distrib,doubleSum] at m
  push_cast at m
  unfold halfSum at h
  have hh : row ψ x + row ψ (x+x) < 2/625 := by linarith
  by_cases b : row ψ x < 1/625
  · exact ⟨_,hx,b,hh⟩
  have h4 : x+x+(x+x) = -x := by
    funext i
    have e : ∀ a : ZMod 5, a+a+(a+a) = -a := by decide
    exact e (x i)
  refine ⟨x+x,(doubleSelected x).mpr hx,by linarith,?_⟩
  rw [h4,evenRow]
  linarith

structure Profile (ψ : F2 → ℂ) : Prop where
  physical : Test ψ
  firstHalf : halfSum ψ < 12/625
  weakAll : ∀ f, chosen ψ f + 913/40000 + (625/2)*V ψ < (3/8)*overlap ψ
  weakHalf : ∀ f : F2 → F2, (∑ u ∈ selected, power ψ u (f u)) <
        11/16 * ∑ u ∈ selected, (B ψ u)^2
  regular : Function.Bijective (QuquintFrame.kernel ψ)
  direction : ∃ u ∈ selected, row ψ u < 1/625 ∧ row ψ u + row ψ (u+u) < 2/625 ∧
    625/2 * localCost ψ u < d ψ u ∧
    625/2 * (localCost ψ u + localCost ψ (u+u)) < d ψ u + d ψ (u+u) ∧
    ∀ v, 0 < power ψ u v ∧ power ψ u v < 2/25

theorem profile {ψ} (hs : Selected ψ) (h : halfSum ψ < 12/625) : Profile ψ := by
  refine ⟨passes hs,h,minimumLoss hs,?_,QuquintFrame.invertible _ hs.unit hs.small,?_⟩
  · intro f
    by_contra! he
    have hx := threeDirections ψ hs.unit hs.small ⟨f,he⟩
    linarith
  obtain ⟨u,hu,ha,hb⟩ := lowPair h
  have e := localRow ψ u
  have e₂ := localRow ψ (u+u)
  refine ⟨u,hu,ha,hb,by linarith,by linarith,?_⟩
  intro v
  have he : (power ψ u v - 1/25)^2 ≤ row ψ u :=
    single_le_sum (f := fun w => (power ψ u w - 1/25)^2) (fun w _ => sq_nonneg _) (mem_univ _)
  constructor
  · nlinarith only [ha,he,sq_nonneg (power ψ u v)]
  · nlinarith only [ha,he,sq_nonneg (power ψ u v - 2/25)]

theorem joint_iff :
    (∀ ψ, IsNormalized ψ → (49/625 : ℝ) ≤ purity ψ) ↔
    ∀ ψ, Profile ψ →
      24/625 - halfSum ψ ≤ zeroCost ψ + halfSum (ψ ∘ changeX) := by
  constructor
  · intro h ψ hp
    linarith only [decomposition ψ hp.physical.unit,h ψ hp.physical.unit]
  · intro h z hn
    by_contra! hb
    obtain ⟨ψ,hs,hf⟩ := chooseChart z hn hb
    have hp := profile hs hf
    linarith only [decomposition ψ hs.unit,h ψ hp,hs.below]
end
end QuquintBalance
