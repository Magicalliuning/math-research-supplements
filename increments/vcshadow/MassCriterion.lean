import LocalMass

/-!
# A sufficient local weight condition and a necessary obstruction
-/
namespace VCShadow.Lubell
open Finset
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {T A : Finset α} {d : ℕ}

theorem mass_formula (d : ℕ) (ha : A ∈ F) :
    mass d F A = ∑ T ∈ A.powersetCard d, weight (width F T) (A \ T) := by
  have he : (shadow d F).filter (· ⊆ A) = A.powersetCard d := by
    ext T
    rw [mem_filter,mem_shadow,mem_powersetCard]
    exact ⟨fun hh => ⟨hh.2,hh.1.1⟩,fun hh => ⟨⟨hh.2,A,ha,hh.1⟩,hh.1⟩⟩
  unfold mass ticket
  rw [← sum_filter,he]

theorem width_mono (hg : G ⊆ F) (T : Finset α) : width G T ≤ width F T := by
  refine card_le_card ?_
  intro i hi
  obtain ⟨R,hr,hiR⟩ := Sections.mem_used.mp hi
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hr
  obtain ⟨hx',htx⟩ := mem_filter.mp hx
  exact Sections.mem_used.mpr ⟨_,in_link (hg hx') htx,hiR⟩

omit [DecidableEq α] in
theorem weight_mono {m n : ℕ} (hm : A.card ≤ m) (hn : m ≤ n) :
    weight n A ≤ weight m A := by
  unfold weight
  have hp : (0 : ℚ) < (m.choose A.card : ℚ) := by exact_mod_cast Nat.choose_pos hm
  have hc : (m.choose A.card : ℚ) ≤ (n.choose A.card : ℚ) :=
    by exact_mod_cast Nat.choose_le_choose A.card hn
  simpa only [one_div] using one_div_le_one_div_of_le hp hc

theorem mass_mono (d : ℕ) (hg : G ⊆ F) (ha : A ∈ G) :
    mass d F A ≤ mass d G A := by
  rw [mass_formula d (hg ha),mass_formula d ha]
  exact sum_le_sum fun T ht => weight_mono
    (card_le_card (in_used (in_link ha (mem_powersetCard.mp ht).1))) (width_mono hg T)

theorem width_failure (ha : A ∈ F) (hl : d ≤ A.card) (hm : mass d F A < 1) :
    ∃ T ∈ A.powersetCard d, A.card < width F T := by
  by_contra! hn
  rw [mass_formula d ha] at hm
  apply hm.not_ge
  calc
    (1 : ℚ) = ∑ _T ∈ A.powersetCard d, (A.card.choose d : ℚ)⁻¹ := by
      rw [sum_const,card_powersetCard,nsmul_eq_mul,mul_inv_cancel₀
        (Nat.cast_ne_zero.mpr (Nat.choose_pos hl).ne')]
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro T ht
      obtain ⟨hta,htc⟩ := mem_powersetCard.mp ht
      have he := weight_mono (A := A \ T)
        (card_le_card (in_used (in_link ha hta))) (hn T ht)
      have hcard : (A \ T).card = A.card - d := by rw [card_sdiff_of_subset hta,htc]
      unfold weight at he
      rw [hcard,Nat.choose_symm hl] at he
      unfold weight
      rw [hcard]
      exact he

theorem mass_obstruction [Fintype α] (hd : 1 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hbad : (shadow d F).card ≤ F.card) (hn : ¬ Layer d F) :
    ∃ A ∈ F, mass d F A < 1 ∧ ∃ T ∈ A.powersetCard d, A.card < width F T := by
  obtain ⟨G,hg,ht⟩ := exists_tight hd hne hl hbad
  have ha := hac.subfamily hg
  have hv' := subfamily_vc hv hg
  have hl' := hl.subfamily hg
  have hnot : ¬ Layer d G := by
    rintro ⟨r,Q,hr,hq,he⟩
    exact hn ⟨r,Q,hr,hq,eq_of_layer_subset hac hv hr hq (he ▸ hg)⟩
  obtain ⟨A,hA,B,hB,_,hAB,_⟩ := counter_two_middle
    (Q := usedPoints G) (fun _ h => in_used h) hd ht.nonempty ha hv' hl' ht.equal.ge hnot
  obtain ⟨C,hC,hm⟩ := tight_short ht ha hl' ⟨A,hA,B,hB,hAB⟩
  have hlt := (mass_mono d hg hC).trans_lt hm
  exact ⟨C,hg hC,hlt,width_failure (hg hC) (Nat.le_of_succ_le (hl _ (hg hC))) hlt⟩

theorem mass_shadow [Fintype α] (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hm : ∀ A ∈ F, 1 ≤ mass d F A) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases hlt : F.card < (shadow d F).card
  · exact ⟨hlt.le,fun h => (hlt.ne h).elim,layer_eq_card⟩
  have hL : Layer d F := by
    by_contra hn
    obtain ⟨A,ha,hh,_⟩ := mass_obstruction hd hne hac hv hl (le_of_not_gt hlt) hn
    exact hh.not_ge (hm _ ha)
  exact ⟨(layer_eq_card hL).le,fun _ => hL,layer_eq_card⟩

end VCShadow.Lubell
#print axioms VCShadow.Lubell.mass_obstruction
#print axioms VCShadow.Lubell.mass_shadow
