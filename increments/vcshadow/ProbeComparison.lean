import CoverCost

/-!
# Identical thresholds and sunflower patterns, different shadows and swaps

A test of the data retained by these summaries, with both original families
satisfying the hypotheses of the actual-shadow conjecture at d=3.
-/
namespace VCShadow.Probe
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}

theorem half_feasible (hN : F.card = 8) (hr : ∀ A ∈ F, A.card = 4) :
    (1/2 : ℝ) ∈ intSet (upward F) := by
  refine ⟨by norm_num,by norm_num,F,fun B hb => (mem_filter.mp hb).2,?_⟩
  have he : (∑ A ∈ F, (1/2 : ℝ)^A.card) = ∑ _A ∈ F, (1/2 : ℝ)^4 :=
    sum_congr rfl fun A ha => by rw [hr _ ha]
  rw [he,sum_const,hN]
  norm_num

theorem half_upper (hN : F.card = 8) (hr : ∀ A ∈ F, A.card = 4)
    (hl : ∀ i, (F.filter (fun A => i ∈ A)).card ≤ 2) :
    ∀ p ∈ fracSet (upward F), p ≤ 1/2 := by
  rintro p ⟨_,_,g,⟨hg,hcover⟩,hc⟩
  by_contra! hp
  have hcov (A : Finset α) (ha : A ∈ F) : 1 ≤ ∑ S ∈ A.powerset, g S :=
    hcover A (mem_filter.mpr ⟨mem_univ _,A,ha,Subset.rfl⟩)
  have hle : (8 : ℝ) ≤ ∑ S : Finset α, (multiplicity F S : ℝ) * g S := by
    rw [← total_load]
    have := sum_le_sum hcov
    simpa [hN] using this
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < F.card by omega)
  have hpos : ∃ S : Finset α, 0 < g S := by
    by_contra! hn
    have hneg : (∑ S ∈ A.powerset, g S) ≤ 0 := sum_nonpos fun S _ => hn S
    exact (not_le_of_gt (by norm_num : (0 : ℝ) < 1)) ((hcov _ ha).trans hneg)
  obtain ⟨T,hT⟩ := hpos
  have hlt : (∑ S : Finset α, (multiplicity F S : ℝ) * g S) <
      16 * ∑ S : Finset α, g S * p ^ S.card := by
    rw [mul_sum]
    refine sum_lt_sum ?_ ⟨T,mem_univ _,?_⟩
    · intro S _
      rw [mul_comm (g S),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (pointwise_load hN hr hl hp S).le (hg S).1
    · rw [mul_comm (g T),← mul_assoc]
      exact mul_lt_mul_of_pos_right (pointwise_load hN hr hl hp T) hT
  linarith

theorem half_thresholds (hN : F.card = 8) (hr : ∀ A ∈ F, A.card = 4)
    (hl : ∀ i, (F.filter (fun A => i ∈ A)).card ≤ 2) :
    sSup (intSet (upward F)) = (1/2 : ℝ) ∧ sSup (fracSet (upward F)) = (1/2 : ℝ) := by
  have hi := half_feasible hN hr
  have hf := int_subset _ hi
  have h2 := half_upper hN hr hl
  have h1 := fun p h => h2 p (int_subset _ h)
  exact ⟨le_antisymm (csSup_le ⟨_,hi⟩ h1) (le_csSup ⟨_,h1⟩ hi),
    le_antisymm (csSup_le ⟨_,hf⟩ h2) (le_csSup ⟨_,h2⟩ hf)⟩

theorem proper_upward (hN : F.card = 8) (hr : ∀ A ∈ F, A.card = 4) :
    (upward F).Nonempty ∧ upward F ≠ univ ∧
      ∀ H ∈ upward F, ∀ K, H ⊆ K → K ∈ upward F := by
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < F.card by omega)
  refine ⟨⟨A,mem_filter.mpr ⟨mem_univ _,A,ha,Subset.rfl⟩⟩,?_,?_⟩
  · intro he
    obtain ⟨B,hb,hbe⟩ := (mem_filter.mp (show (∅ : Finset α) ∈ upward F by rw [he];simp)).2
    have := card_le_card hbe
    rw [hr _ hb,card_empty] at this
    omega
  · intro H hh K hhk
    obtain ⟨B,hb,hbh⟩ := (mem_filter.mp hh).2
    exact mem_filter.mpr ⟨mem_univ _,B,hb,hbh.trans hhk⟩

theorem comparison :
    (∀ I : Finset (Fin 8), 3 ≤ I.card → (flower leftRows I ↔ flower rightRows I)) ∧
    sSup (intSet (upward (rows leftRows))) = (1/2 : ℝ) ∧
    sSup (fracSet (upward (rows leftRows))) = (1/2 : ℝ) ∧
    sSup (intSet (upward (rows rightRows))) = (1/2 : ℝ) ∧
    sSup (fracSet (upward (rows rightRows))) = (1/2 : ℝ) ∧
    (shadow 3 (rows leftRows)).card = 31 ∧ (shadow 3 (rows rightRows)).card = 32 ∧
    (neighbors leftRows).card = 1 ∧ (neighbors rightRows).card = 0 := by
  have l := half_thresholds sizes.1 (four_uniform raw_left) loads.1
  have r := half_thresholds sizes.2 (four_uniform raw_right) loads.2
  exact ⟨same_flowers,l.1,l.2,r.1,r.2,counts.1,counts.2,exchanges⟩

end
end VCShadow.Probe
#print axioms VCShadow.Probe.half_thresholds
#print axioms VCShadow.Probe.proper_upward
#print axioms VCShadow.Probe.comparison
