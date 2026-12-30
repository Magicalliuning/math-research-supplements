import TwoHoleExchange

/-!
# A pair-shadow bound from local degrees

If no edge joins two vertices of degree at least five, the pair
shadow dominates any antichain of minimum size two, without a VC bound.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)} {z w : α}

theorem link_pairs_bound (hac : IsAC F) (hl : Large 1 F)
    (hdeg : ∀ i j, j ∈ nbr i F → (nbr i F).card ≤ 4 ∨ (nbr j F).card ≤ 4) :
    F.card ≤ (shadow 2 F).card := by
  let G := F.filter fun A => 2 < A.card
  have hs : G ⊆ F := filter_subset _ _
  have hg : Large 2 G := fun _ ha => (mem_filter.mp ha).2
  have hw (T : Finset α) (ht : T ∈ shadow 2 G) : Lubell.width G T ≤ 3 := by
    obtain ⟨h2,A,ha,hta⟩ := mem_shadow.mp ht
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h2
    have hji := pair_iff.mpr (shadow_mono hs ht)
    have helper (a b : α) (hba : b ∈ nbr a F) (hab : a ∈ ({i,j} : Finset α))
        (hb : b ∈ ({i,j} : Finset α)) (hh : (nbr a F).card ≤ 4) :
        Lubell.width G {i,j} ≤ 3 := by
      have hsub : usedPoints (Lubell.link G {i,j}) ⊆ (nbr a F).erase b := by
        intro k hk
        obtain ⟨hkn,B,hB,hTB,hkB⟩ := Lubell.extension_iff.mp hk
        exact mem_erase.mpr ⟨fun e => hkn (e.symm ▸ hb),
          mem_nbr.mpr ⟨fun e => hkn (e.symm ▸ hab),B,hs hB,hTB hab,hkB⟩⟩
      have := card_erase_add_one hba
      exact (card_le_card hsub).trans (by omega)
    rcases hdeg i j hji with h | h
    · exact helper i j hji (by simp) (by simp) h
    exact helper j i (nbr_symm.mp hji) (by simp) (by simp) h
  have hsmall : G.card ≤ (shadow 2 G).card := by
    have hm (A : Finset α) (ha : A ∈ G) : 1 ≤ Lubell.mass 2 G A := by
      by_contra! hlt
      obtain ⟨T,ht,hbig⟩ := Lubell.width_failure ha (Nat.le_of_succ_le (hg A ha)) hlt
      obtain ⟨htA,hc⟩ := mem_powersetCard.mp ht
      exact hbig.not_ge ((hw _ (mem_shadow.mpr ⟨hc,A,ha,htA⟩)).trans (hg A ha))
    have h1 := (sum_le_sum hm).trans (Lubell.mass_sum (hac.subfamily hs) hg).1
    rw [sum_const,nsmul_eq_mul,mul_one] at h1
    exact_mod_cast h1
  have hsub : F \ G ⊆ shadow 2 F \ shadow 2 G := by
    intro A ha
    obtain ⟨hf,hn⟩ := mem_sdiff.mp ha
    have hc : A.card = 2 := le_antisymm
      (le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hf,h⟩))) (hl A hf)
    refine mem_sdiff.mpr ⟨mem_shadow.mpr ⟨hc,A,hf,Subset.rfl⟩,?_⟩
    intro hh
    obtain ⟨_,B,hB,hab⟩ := mem_shadow.mp hh
    exact hn ((hac A hf B (hs hB) hab).symm ▸ hB)
  have := card_le_card hsub
  have := card_sdiff_add_card_eq_card hs
  have := card_sdiff_add_card_eq_card (shadow_mono (d := 2) hs)
  omega

theorem five_pairs (hac : IsAC F) (hl : Large 1 F) (hs : (usedPoints F).card ≤ 5) :
    F.card ≤ (shadow 2 F).card := by
  apply link_pairs_bound hac hl
  intro i j hj
  have hi := (mem_filter.mp (nbr_symm.mp hj)).1
  have hsub : nbr i F ⊆ (usedPoints F).erase i := fun _ h =>
    mem_erase.mpr ⟨(mem_nbr.mp h).1,(mem_filter.mp h).1⟩
  have := card_erase_add_one hi
  exact Or.inl ((card_le_card hsub).trans (by omega))

theorem point_loss {d : ℕ} (ht : Tight (d+1) F) (hn : (F.nonMemberSubfamily z).Nonempty)
    (hz : z ∈ usedPoints F) :
    (shadow d (F.memberSubfamily z)).card < (F.memberSubfamily z).card := by
  have hproper : F.nonMemberSubfamily z ⊂ F := by
    refine ⟨omit_sub _ _,?_⟩
    obtain ⟨A,ha,hza⟩ := mem_used.mp hz
    exact fun hh => (mem_nonMemberSubfamily.mp (hh ha)).2 hza
  have := (ht.strict _ hproper hn).trans_le (card_le_card (shadow_mono (omit_project F z)))
  have := split_shadow F d z
  have := card_memberSubfamily_add_card_nonMemberSubfamily z F
  have := ht.equal
  omega

theorem two_point_loss (ht : Tight 3 F) (hn : ∃ B ∈ F, z ∉ B ∨ w ∉ B)
    (hz : w ∈ nbr z F) :
    (usedPoints ((F.memberSubfamily z).memberSubfamily w)).card <
      ((F.memberSubfamily z).memberSubfamily w).card := by
  let E := (F.memberSubfamily z).memberSubfamily w
  let G := F.filter (fun A => z ∉ A ∨ w ∉ A)
  have hzw := (mem_nbr.mp hz).1
  have he (A : Finset α) :
      A ∈ E ↔ insert z (insert w A) ∈ F ∧ z ∉ A ∧ w ∉ A := by
    simp [E,mem_memberSubfamily,hzw.symm,and_assoc]
  have hproper : G ⊂ F := by
    refine ⟨filter_subset _ _,?_⟩
    obtain ⟨_,A,ha,hza,hwa⟩ := mem_nbr.mp hz
    exact fun hh => (mem_filter.mp (hh ha)).2.elim (fun h => h hza) (fun h => h hwa)
  have hne : G.Nonempty := by
    obtain ⟨B,hb,hh⟩ := hn
    exact ⟨B,mem_filter.mpr ⟨hb,hh⟩⟩
  have h1 : (F \ G).card ≤ E.card := by
    refine card_le_card_of_injOn (fun A => (A.erase z).erase w) ?_ ?_
    · intro A ha
      obtain ⟨ha',hn'⟩ := mem_sdiff.mp ha
      have hzA : z ∈ A := by_contradiction fun h => hn' (mem_filter.mpr ⟨ha',Or.inl h⟩)
      have hwA : w ∈ A := by_contradiction fun h => hn' (mem_filter.mpr ⟨ha',Or.inr h⟩)
      exact mem_memberSubfamily.mpr ⟨by
        rw [insert_erase (mem_erase.mpr ⟨hzw,hwA⟩)]
        exact mem_memberSubfamily.mpr ⟨by rwa [insert_erase hzA],notMem_erase _ _⟩,notMem_erase _ _⟩
    · have restore (A : Finset α) (hA : A ∈ F \ G) :
          insert z (insert w ((A.erase z).erase w)) = A := by
        obtain ⟨ha,hn'⟩ := mem_sdiff.mp hA
        have hzA : z ∈ A := by_contradiction fun h => hn' (mem_filter.mpr ⟨ha,Or.inl h⟩)
        have hwA : w ∈ A := by_contradiction fun h => hn' (mem_filter.mpr ⟨ha,Or.inr h⟩)
        rw [insert_erase (mem_erase.mpr ⟨hzw,hwA⟩),insert_erase hzA]
      intro A ha B hb hh
      exact (restore A ha).symm.trans ((congrArg (fun S => insert z (insert w S)) hh).trans (restore B hb))
  have h2 : (usedPoints E).card ≤ (shadow 3 F \ shadow 3 G).card := by
    refine card_le_card_of_injOn (fun i => ({z,w,i} : Finset α)) ?_ ?_
    · intro i hi
      obtain ⟨A,ha,hiA⟩ := mem_used.mp hi
      obtain ⟨haf,hza,hwa⟩ := (he _).mp ha
      have hiz : i ≠ z := fun e => hza (e ▸ hiA)
      have hiw : i ≠ w := fun e => hwa (e ▸ hiA)
      refine mem_sdiff.mpr ⟨mem_shadow.mpr ⟨?_,_,haf,insert_subset_insert _
        (insert_subset_insert _ (singleton_subset_iff.mpr hiA))⟩,?_⟩
      · rw [card_insert_of_notMem (by simp [hzw.symm,hiz.symm]),card_pair hiw.symm]
      rintro hh
      obtain ⟨_,B,hb,hs⟩ := mem_shadow.mp hh
      exact (mem_filter.mp hb).2.elim (fun h => h (hs (mem_insert_self _ _)))
        (fun h => h (hs (mem_insert_of_mem (mem_insert_self _ _))))
    · intro i hi j _ heq
      obtain ⟨A,ha,hiA⟩ := mem_used.mp hi
      obtain ⟨_,hza,hwa⟩ := (he _).mp ha
      change ({z,w,i} : Finset α) = {z,w,j} at heq
      have hh : i ∈ ({z,w,j} : Finset α) := heq ▸ (show i ∈ ({z,w,i} : Finset α) by simp)
      simp only [mem_insert,mem_singleton] at hh
      exact (hh.resolve_left (fun e => hza (e ▸ hiA))).resolve_left (fun e => hwa (e ▸ hiA))
  have := ht.strict _ hproper hne
  have := card_sdiff_add_card_eq_card hproper.1
  have := card_sdiff_add_card_eq_card (shadow_mono (d := 3) hproper.1)
  have := ht.equal
  change (usedPoints E).card < E.card
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.link_pairs_bound
#print axioms VCShadow.Sections.point_loss
#print axioms VCShadow.Sections.two_point_loss
