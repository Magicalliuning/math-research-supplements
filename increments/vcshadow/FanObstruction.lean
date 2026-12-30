import LinkCapacity

/-!
# An alternative local certificate

With at most d+2 extension points over every d-face, a failure forces
all d+2 singleton extensions at some face.
-/
namespace VCShadow.Lubell
open Finset
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {d : ℕ} {T A : Finset α}

theorem uniform_share (hd : T.card = d) (hs : T ⊆ A) :
    share d (A \ T) = (A.card.choose d : ℚ)⁻¹ := by
  have hle := card_le_card hs
  rw [hd] at hle
  unfold share
  rw [card_sdiff_of_subset hs,hd,Nat.add_sub_of_le hle,Nat.choose_symm hle]

theorem share_total (hac : IsAC F) (hl : Large d F) :
    (∑ T ∈ shadow d F, ∑ R ∈ link F T, share d R) = F.card := by
  have hlocal (T : Finset α) (ht : T ∈ shadow d F) :
      (∑ R ∈ link F T, share d R) =
      ∑ A ∈ F, if T ⊆ A then (A.card.choose d : ℚ)⁻¹ else 0 := by
    have hi : Set.InjOn (fun A : Finset α => A \ T)
        (↑(F.filter (fun A => T ⊆ A)) : Set (Finset α)) := by
      intro A ha B hb he
      obtain ⟨ha',hta⟩ := mem_filter.mp ha
      obtain ⟨hb',htb⟩ := mem_filter.mp hb
      exact hac _ ha' _ hb' (restore hta (le_of_eq he) htb)
    unfold link
    rw [sum_image hi,← sum_filter]
    exact sum_congr rfl fun _ ha => uniform_share (mem_shadow.mp ht).1 (mem_filter.mp ha).2
  rw [sum_congr rfl hlocal,sum_comm]
  have hall (A : Finset α) (ha : A ∈ F) :
      (∑ T ∈ shadow d F, if T ⊆ A then (A.card.choose d : ℚ)⁻¹ else 0) = 1 := by
    have he : (shadow d F).filter (· ⊆ A) = A.powersetCard d := by
      ext T
      rw [mem_filter,mem_shadow,mem_powersetCard]
      exact ⟨fun hh => ⟨hh.2,hh.1.1⟩,fun hh => ⟨⟨hh.2,A,ha,hh.1⟩,hh.1⟩⟩
    rw [← sum_filter,he,sum_const,card_powersetCard,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_succ_le (hl _ ha))).ne')
  rw [sum_congr rfl hall]
  simp

theorem tight_fan (ht : Tight d F) (hac : IsAC F) (hl : Large d F) (hm : Mixed F)
    (hw : ∀ T ∈ shadow d F, width F T ≤ d+2) :
    ∃ T ∈ shadow d F, Fan d (link F T) := by
  by_contra! hn
  have hlocal (T : Finset α) (hT : T ∈ shadow d F) :=
    capacity (link_ac hac T) (by
      intro h
      obtain ⟨A,ha,he⟩ := mem_image.mp h
      have := (hl A (mem_filter.mp ha).1).trans (card_le_card (sdiff_eq_empty_iff_subset.mp he))
      rw [(mem_shadow.mp hT).1] at this
      omega) (hw T hT) (hn T hT)
  obtain ⟨T,hT,hmt⟩ := mixed_link ht hm
  have hlt : (∑ U ∈ shadow d F, ∑ R ∈ link F U, share d R) < ∑ _U ∈ shadow d F, (1 : ℚ) :=
    sum_lt_sum (fun U hu => (hlocal U hu).1) ⟨T,hT,(hlocal T hT).2 hmt⟩
  rw [share_total hac hl,ht.equal] at hlt
  simpa using hlt

theorem fan_uses_all (hfan : Fan d F) :
    (usedPoints F).card = d+2 ∧ ∀ i ∈ usedPoints F, ({i} : Finset α) ∈ F := by
  have hfull : shadow 1 F = F := by
    ext R
    constructor
    · intro hr
      obtain ⟨hc,A,ha,hra⟩ := mem_shadow.mp hr
      rwa [eq_of_subset_of_card_le hra ((hfan.2 _ ha).trans hc.symm).le]
    exact fun h => mem_shadow.mpr ⟨hfan.2 _ h,R,h,Subset.rfl⟩
  refine ⟨by rw [← Sections.singletons,hfull,hfan.1],?_⟩
  intro i hi
  obtain ⟨A,ha,hia⟩ := Sections.mem_used.mp hi
  exact hfull ▸ mem_shadow.mpr ⟨card_singleton _,A,ha,singleton_subset_iff.mpr hia⟩

theorem fan_obstruction [Fintype α] (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hbad : (shadow d F).card ≤ F.card)
    (hn : ¬ Layer d F) (hw : ∀ T ∈ shadow d F, width F T ≤ d+2) :
    ∃ T ∈ shadow d F, width F T = d+2 ∧
      ∀ i ∈ usedPoints (link F T), insert i T ∈ F := by
  obtain ⟨G,hg,ht⟩ := exists_tight hd hne hl hbad
  have ha := hac.subfamily hg
  have hv' := subfamily_vc hv hg
  have hl' := hl.subfamily hg
  have hnot : ¬ Layer d G := by
    rintro ⟨r,Q,hr,hq,he⟩
    exact hn ⟨r,Q,hr,hq,eq_of_layer_subset hac hv hr hq (he ▸ hg)⟩
  obtain ⟨A,hA,B,hB,_,hAB,_⟩ := counter_two_middle
    (Q := usedPoints G) (fun _ h => in_used h) hd ht.nonempty ha hv' hl' ht.equal.ge hnot
  obtain ⟨T,hT,hfan⟩ := tight_fan ht ha hl' ⟨A,hA,B,hB,hAB⟩
    (fun T hT => (width_mono hg T).trans (hw _ (shadow_mono hg hT)))
  obtain ⟨hcnt,hall⟩ := fan_uses_all hfan
  have hs : usedPoints (link G T) ⊆ usedPoints (link F T) := by
    intro i hi
    obtain ⟨hn',A,ha',htA,hiA⟩ := extension_iff.mp hi
    exact extension_iff.mpr ⟨hn',A,hg ha',htA,hiA⟩
  have he := eq_of_subset_of_card_le hs ((hw T (shadow_mono hg hT)).trans hcnt.ge)
  refine ⟨T,shadow_mono hg hT,by unfold width;rw [← he,hcnt],?_⟩
  intro i hi
  rw [← he] at hi
  obtain ⟨A,ha',he'⟩ := mem_image.mp (hall i hi)
  obtain ⟨hf,hsA⟩ := mem_filter.mp ha'
  change A \ T = {i} at he'
  have heq := union_sdiff_of_subset hsA
  rw [he',union_singleton] at heq
  exact heq.symm ▸ hg hf

end VCShadow.Lubell
#print axioms VCShadow.Lubell.fan_obstruction
