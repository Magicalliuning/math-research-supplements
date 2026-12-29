import NearDegreeLaw

/-!
# Shattered-pair deficit for graphs satisfying the near-degree law

For a graph `A ⊆ Q.powersetCard 2` on `m = Q.card` used vertices with
`m + 1 ≤ A.card` and maximum degree `2 * d(x) ≤ A.card + 1`, the number of
shattered edges satisfies `A.card ≤ (shatteredPairs A).card + (m - 3)`, and
`A.card ≤ (shatteredPairs A).card + (m - 4)` whenever `m` is odd (in fact,
unless `m` is even and `A` is a balanced double star with exactly two common
neighbors on its covering edge).
-/
namespace VCShadow.Sections
open Finset

private theorem pair_eq_of_mem_mem {α : Type*} [DecidableEq α] {e : Finset α} {a b : α}
    (hc : e.card = 2) (hab : a ≠ b) (ha : a ∈ e) (hb : b ∈ e) : e = ({a, b} : Finset α) :=
  (eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩)
    (by rw [card_pair hab, hc])).symm

private theorem pair_mem_of_mem_nbr {α : Type*} [DecidableEq α]
    {A : Finset (Finset α)} {Q : Finset α} (hA : A ⊆ Q.powersetCard 2)
    {a b : α} (hb : b ∈ nbr a A) : ({a, b} : Finset α) ∈ A := by
  obtain ⟨hba, e, he, hae, hbe⟩ := mem_nbr.mp hb
  exact pair_eq_of_mem_mem (mem_powersetCard.mp (hA he)).2 hba.symm hae hbe ▸ he

private theorem mem_nbr_of_pair_mem {α : Type*} [DecidableEq α]
    {A : Finset (Finset α)} {a b : α} (hab : a ≠ b) (he : ({a, b} : Finset α) ∈ A) :
    b ∈ nbr a A :=
  mem_nbr.mpr ⟨hab.symm, {a, b}, he, mem_insert_self _ _,
    mem_insert_of_mem (mem_singleton_self _)⟩

private theorem nbr_subset_of_graph {α : Type*} [DecidableEq α]
    {A : Finset (Finset α)} {Q : Finset α} (hA : A ⊆ Q.powersetCard 2) (a : α) :
    nbr a A ⊆ Q := by
  intro b hb
  obtain ⟨_, e, he, _, hbe⟩ := mem_nbr.mp hb
  exact (mem_powersetCard.mp (hA he)).1 hbe

private theorem card_filter_mem_eq_card_nbr {α : Type*} [DecidableEq α]
    {A : Finset (Finset α)} {Q : Finset α} (hA : A ⊆ Q.powersetCard 2) (a : α) :
    (A.filter fun e => a ∈ e).card = (nbr a A).card := by
  have hinj : Set.InjOn (fun b => ({a, b} : Finset α)) (nbr a A : Finset α) := by
    intro b hb c _ he
    have hba : b ≠ a := (mem_nbr.mp hb).1
    change ({a, b} : Finset α) = {a, c} at he
    have hm : b ∈ ({a, c} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hba)
  rw [← card_image_of_injOn hinj]
  congr 1
  ext e
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨he, hae⟩
    have hc : e.card = 2 := (mem_powersetCard.mp (hA he)).2
    obtain ⟨b, hb⟩ := card_eq_one.mp (show (e.erase a).card = 1 by
      have := card_erase_add_one hae; omega)
    have hbm : b ∈ e.erase a := hb ▸ mem_singleton_self b
    have hEq : ({a, b} : Finset α) = e := by rw [← insert_erase hae, hb]
    exact ⟨b, mem_nbr.mpr ⟨(mem_erase.mp hbm).1, e, he, hae, mem_of_mem_erase hbm⟩, hEq⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨pair_mem_of_mem_nbr hA hb, mem_insert_self _ _⟩

private theorem card_memberSubfamily_eq_card_nbr {α : Type*} [DecidableEq α]
    {A : Finset (Finset α)} {Q : Finset α} (hA : A ⊆ Q.powersetCard 2) (a : α) :
    (A.memberSubfamily a).card = (nbr a A).card := by
  rw [← card_filter_mem_eq_card_nbr hA a]
  refine card_bij (fun B _ => insert a B) ?_ ?_ ?_
  · intro B hB
    obtain ⟨hmem, _⟩ := mem_memberSubfamily.mp hB
    exact mem_filter.mpr ⟨hmem, mem_insert_self _ _⟩
  · intro B1 h1 B2 h2 he
    have hn1 := (mem_memberSubfamily.mp h1).2
    have hn2 := (mem_memberSubfamily.mp h2).2
    have := congrArg (·.erase a) he
    simpa [erase_insert hn1, erase_insert hn2] using this
  · intro e he
    obtain ⟨heA, hae⟩ := mem_filter.mp he
    refine ⟨e.erase a, mem_memberSubfamily.mpr
      ⟨by rwa [insert_erase hae], notMem_erase _ _⟩, insert_erase hae⟩

private theorem edge_shattered_of_graph {α : Type*} [DecidableEq α]
    {A : Finset (Finset α)} {Q : Finset α} (hA : A ⊆ Q.powersetCard 2)
    {a b : α} (hab : a ≠ b) (he : ({a, b} : Finset α) ∈ A)
    (ha2 : 2 ≤ (nbr a A).card) (hb2 : 2 ≤ (nbr b A).card)
    (hdisj : ∃ f ∈ A, Disjoint f ({a, b} : Finset α)) :
    ({a, b} : Finset α) ∈ shatteredPairs A := by
  refine mem_filter.mpr ⟨mem_shatterer.mpr ?_, card_pair hab⟩
  intro S hS
  have hSc : S.card ≤ 2 := (card_le_card hS).trans (card_pair hab).le
  rcases S.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨f, hfA, hfd⟩ := hdisj
    refine ⟨f, hfA, ?_⟩
    exact disjoint_iff_inter_eq_empty.mp hfd.symm
  · by_cases hS2 : S.card = 2
    · exact ⟨{a, b}, he, (inter_self _).trans (eq_of_subset_of_card_le hS (by
        rw [card_pair hab, hS2])).symm⟩
    · have hS1 : S.card = 1 := by have := card_pos.mpr hne; omega
      obtain ⟨x, rfl⟩ := card_eq_one.mp hS1
      have hx := singleton_subset_iff.mp hS
      rcases mem_insert.mp hx with hxa | hx'
      · have hba : b ∈ nbr a A := mem_nbr_of_pair_mem hab he
        obtain ⟨c, hc⟩ := card_pos.mp (show 0 < ((nbr a A).erase b).card by
          have := card_erase_add_one hba; omega)
        have hcb : c ≠ b := (mem_erase.mp hc).1
        have hca : c ≠ a := (mem_nbr.mp (mem_erase.mp hc).2).1
        refine ⟨{a, c}, pair_mem_of_mem_nbr hA (mem_erase.mp hc).2, ?_⟩
        rw [hxa]
        ext j
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h1 | h1, h2 | h2⟩
          · exact h1
          · exact (hca (h2.symm.trans h1)).elim
          · exact (hab (h2.symm.trans h1)).elim
          · exact (hcb (h2.symm.trans h1)).elim
        · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
      · have hxb : x = b := mem_singleton.mp hx'
        have hab' : a ∈ nbr b A := mem_nbr_of_pair_mem hab.symm (by rwa [Finset.pair_comm])
        obtain ⟨c, hc⟩ := card_pos.mp (show 0 < ((nbr b A).erase a).card by
          have := card_erase_add_one hab'; omega)
        have hca : c ≠ a := (mem_erase.mp hc).1
        have hcb : c ≠ b := (mem_nbr.mp (mem_erase.mp hc).2).1
        refine ⟨{b, c}, pair_mem_of_mem_nbr hA (mem_erase.mp hc).2, ?_⟩
        rw [hxb]
        ext j
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h1 | h1, h2 | h2⟩
          · exact (hab (h1.symm.trans h2)).elim
          · exact (hca (h2.symm.trans h1)).elim
          · exact h1
          · exact (hcb (h2.symm.trans h1)).elim
        · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩

private theorem graph_shattered_deficit_aux {α : Type*} [DecidableEq α]
    {A : Finset (Finset α)} {Q : Finset α}
    (hA : A ⊆ Q.powersetCard 2) (hused : usedPoints A = Q)
    (hbig : Q.card + 1 ≤ A.card)
    (hdeg : ∀ x ∈ Q, 2 * (nbr x A).card ≤ A.card + 1) :
    (Even Q.card ∧ A.card ≤ (shatteredPairs A).card + (Q.card - 3)) ∨
    A.card ≤ (shatteredPairs A).card + (Q.card - 4) := by
  by_cases hcov : ∃ e ∈ A, ∀ f ∈ A, ¬ Disjoint f e
  · -- Case 1: Some edge `e = {a, b}` covers all edges of `A`.
    obtain ⟨e, heA, hecov⟩ := hcov
    have heQ := mem_powersetCard.mp (hA heA)
    obtain ⟨a, hae, b, hbe, hab⟩ := one_lt_card.mp (by rw [heQ.2]; decide : 1 < e.card)
    have haQ : a ∈ Q := heQ.1 hae
    have hbQ : b ∈ Q := heQ.1 hbe
    have he_eq : e = {a, b} := pair_eq_of_mem_mem heQ.2 hab hae hbe
    have hcov_ab : ∀ f ∈ A, a ∈ f ∨ b ∈ f := fun f hf => by
      by_contra hno
      push Not at hno
      refine hecov f hf (disjoint_left.mpr fun x hxf hxe => ?_)
      rw [he_eq] at hxe
      rcases mem_insert.mp hxe with rfl | hxb
      · exact hno.1 hxf
      · exact hno.2 (mem_singleton.mp hxb ▸ hxf)
    let Fa := A.filter fun f => a ∈ f
    let Fb := A.filter fun f => b ∈ f
    have hFa_union : Fa ∪ Fb = A := by
      ext f; simp only [mem_union, Fa, Fb, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hf => (hcov_ab f hf).imp (⟨hf, ·⟩) (⟨hf, ·⟩)⟩
    have hFa_inter : Fa ∩ Fb = {e} := by
      ext f; simp only [mem_inter, Fa, Fb, mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨hf, haf⟩, ⟨_, hbf⟩⟩
        exact (pair_eq_of_mem_mem (mem_powersetCard.mp (hA hf)).2 hab haf hbf).trans he_eq.symm
      · rintro rfl; exact ⟨⟨heA, hae⟩, ⟨heA, hbe⟩⟩
    have hsum_ab : A.card + 1 = (nbr a A).card + (nbr b A).card := by
      have hui := card_union_add_card_inter Fa Fb
      rw [hFa_union, hFa_inter, card_singleton] at hui
      rw [← card_filter_mem_eq_card_nbr hA a, ← card_filter_mem_eq_card_nbr hA b]
      exact hui
    have hda := hdeg a haQ
    have hdb := hdeg b hbQ
    have hdag_eq : (nbr a A).card = (nbr b A).card := by omega
    let K := nbr a A ∩ nbr b A
    let Pa := (nbr a A).erase b \ K
    let Pb := (nbr b A).erase a \ K
    have hb_na : b ∈ nbr a A := mem_nbr_of_pair_mem hab (he_eq ▸ heA)
    have ha_nb : a ∈ nbr b A := mem_nbr_of_pair_mem hab.symm (by rwa [Finset.pair_comm, ← he_eq])
    have ha_not_na : a ∉ nbr a A := fun h => (mem_nbr.mp h).1 rfl
    have hb_not_nb : b ∉ nbr b A := fun h => (mem_nbr.mp h).1 rfl
    have ha_not_K : a ∉ K := fun h => ha_not_na (mem_inter.mp h).1
    have hb_not_K : b ∉ K := fun h => hb_not_nb (mem_inter.mp h).2
    have hK_sub_a : K ⊆ (nbr a A).erase b := subset_erase.mpr ⟨inter_subset_left, hb_not_K⟩
    have hK_sub_b : K ⊆ (nbr b A).erase a := subset_erase.mpr ⟨inter_subset_right, ha_not_K⟩
    have hna_card : (nbr a A).card = 1 + K.card + Pa.card := by
      have h1 := card_sdiff_add_card_eq_card hK_sub_a
      have h2 := card_erase_add_one hb_na
      change Pa.card + K.card = ((nbr a A).erase b).card at h1; omega
    have hnb_card : (nbr b A).card = 1 + K.card + Pb.card := by
      have h1 := card_sdiff_add_card_eq_card hK_sub_b
      have h2 := card_erase_add_one ha_nb
      change Pb.card + K.card = ((nbr b A).erase a).card at h1; omega
    have hPa_eq : Pa.card = Pb.card := by omega
    have hA_eq : A.card = 1 + 2 * K.card + 2 * Pa.card := by omega
    have hQ_eq : Q = ({a, b} : Finset α) ∪ K ∪ Pa ∪ Pb := by
      ext x
      simp only [mem_union, mem_insert, mem_singleton]
      constructor
      · intro hxQ
        rw [← hused] at hxQ
        obtain ⟨f, hfA, hxf⟩ := mem_used.mp hxQ
        by_cases hxa : x = a
        · exact Or.inl (Or.inl (Or.inl (Or.inl hxa)))
        by_cases hxb : x = b
        · exact Or.inl (Or.inl (Or.inl (Or.inr hxb)))
        rcases hcov_ab f hfA with haf | hbf
        · have hxna : x ∈ nbr a A := mem_nbr.mpr ⟨hxa, f, hfA, haf, hxf⟩
          by_cases hxK : x ∈ K
          · exact Or.inl (Or.inl (Or.inr hxK))
          · exact Or.inl (Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxb, hxna⟩, hxK⟩))
        · have hxnb : x ∈ nbr b A := mem_nbr.mpr ⟨hxb, f, hfA, hbf, hxf⟩
          by_cases hxK : x ∈ K
          · exact Or.inl (Or.inl (Or.inr hxK))
          · exact Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxa, hxnb⟩, hxK⟩)
      · rintro ((((rfl | rfl) | hxK) | hxPa) | hxPb)
        · exact haQ
        · exact hbQ
        · exact nbr_subset_of_graph hA a (mem_inter.mp hxK).1
        · exact nbr_subset_of_graph hA a (mem_of_mem_erase (mem_sdiff.mp hxPa).1)
        · exact nbr_subset_of_graph hA b (mem_of_mem_erase (mem_sdiff.mp hxPb).1)
    have hQ_card : Q.card = 2 + K.card + 2 * Pa.card := by
      have hd1 : Disjoint ({a, b} : Finset α) K := disjoint_left.mpr fun x h1 h2 => by
        rcases mem_insert.mp h1 with rfl | hxb
        · exact ha_not_K h2
        · exact hb_not_K (mem_singleton.mp hxb ▸ h2)
      have hd2 : Disjoint (({a, b} : Finset α) ∪ K) Pa := disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨hx1, hx2⟩ := mem_sdiff.mp h2
        rcases mem_union.mp h1 with hab' | hxK
        · rcases mem_insert.mp hab' with rfl | hxb
          · exact ha_not_na (mem_of_mem_erase hx1)
          · exact (mem_erase.mp hx1).1 (mem_singleton.mp hxb)
        · exact hx2 hxK
      have hd3 : Disjoint (({a, b} : Finset α) ∪ K ∪ Pa) Pb := disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨hx1, hx2⟩ := mem_sdiff.mp h2
        rcases mem_union.mp h1 with h1' | hxPa
        · rcases mem_union.mp h1' with hab' | hxK
          · rcases mem_insert.mp hab' with rfl | hxb
            · exact (mem_erase.mp hx1).1 rfl
            · have := mem_singleton.mp hxb; subst this; exact hb_not_nb (mem_of_mem_erase hx1)
          · exact hx2 hxK
        · exact hx2 (mem_inter.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hxPa).1, mem_of_mem_erase hx1⟩)
      rw [hQ_eq, card_union_of_disjoint hd3, card_union_of_disjoint hd2,
        card_union_of_disjoint hd1, card_pair hab]
      omega
    have hK2 : 2 ≤ K.card := by omega
    let Sa := K.image fun c => ({a, c} : Finset α)
    let Sb := K.image fun c => ({b, c} : Finset α)
    have hSa_c : Sa.card = K.card := card_image_of_injOn fun c1 hc1 c2 _ he => by
      have hne : c1 ≠ a := fun e => ha_not_K (e ▸ hc1)
      have hm : c1 ∈ ({a, c2} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
    have hSb_c : Sb.card = K.card := card_image_of_injOn fun c1 hc1 c2 _ he => by
      have hne : c1 ≠ b := fun e => hb_not_K (e ▸ hc1)
      have hm : c1 ∈ ({b, c2} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
    have hdisj_S : Disjoint Sa Sb := disjoint_left.mpr fun s hs1 hs2 => by
      obtain ⟨c1, _, rfl⟩ := mem_image.mp hs1
      obtain ⟨c2, hc2, he⟩ := mem_image.mp hs2
      have hm : a ∈ ({b, c2} : Finset α) := he ▸ mem_insert_self _ _
      exact (mem_insert.mp hm).elim hab (fun e => ha_not_K (mem_singleton.mp e ▸ hc2))
    have hSa_sub : Sa ⊆ shatteredPairs A := fun s hs => by
      obtain ⟨c, hcK, rfl⟩ := mem_image.mp hs
      have hca : c ≠ a := fun e => ha_not_K (e ▸ hcK)
      have hcb : c ≠ b := fun e => hb_not_K (e ▸ hcK)
      obtain ⟨c', hc'⟩ := card_pos.mp (show 0 < (K.erase c).card by
        have := card_erase_add_one hcK; omega)
      have hc'c : c' ≠ c := (mem_erase.mp hc').1
      have hc'K : c' ∈ K := (mem_erase.mp hc').2
      have hc'a : c' ≠ a := fun e => ha_not_K (e ▸ hc'K)
      have hna2 : 2 ≤ (nbr a A).card := by omega
      have hnc2 : 2 ≤ (nbr c A).card := by
        have h1 : a ∈ nbr c A := nbr_symm.mp (mem_inter.mp hcK).1
        have h2 : b ∈ nbr c A := nbr_symm.mp (mem_inter.mp hcK).2
        have := card_le_card (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
        rwa [card_pair hab] at this
      refine edge_shattered_of_graph hA hca.symm (pair_mem_of_mem_nbr hA (mem_inter.mp hcK).1)
        hna2 hnc2 ⟨{b, c'}, pair_mem_of_mem_nbr hA (mem_inter.mp hc'K).2,
          disjoint_left.mpr fun x h1 h2 => ?_⟩
      rcases mem_insert.mp h1 with rfl | hxc'
      · rcases mem_insert.mp h2 with rfl | hxc
        · exact hab rfl
        · exact hcb (mem_singleton.mp hxc).symm
      · have := mem_singleton.mp hxc'; subst this
        rcases mem_insert.mp h2 with hxa | hxc
        · exact hc'a hxa
        · exact hc'c (mem_singleton.mp hxc)
    have hSb_sub : Sb ⊆ shatteredPairs A := fun s hs => by
      obtain ⟨c, hcK, rfl⟩ := mem_image.mp hs
      have hca : c ≠ a := fun e => ha_not_K (e ▸ hcK)
      have hcb : c ≠ b := fun e => hb_not_K (e ▸ hcK)
      obtain ⟨c', hc'⟩ := card_pos.mp (show 0 < (K.erase c).card by
        have := card_erase_add_one hcK; omega)
      have hc'c : c' ≠ c := (mem_erase.mp hc').1
      have hc'K : c' ∈ K := (mem_erase.mp hc').2
      have hc'b : c' ≠ b := fun e => hb_not_K (e ▸ hc'K)
      have hnb2 : 2 ≤ (nbr b A).card := by omega
      have hnc2 : 2 ≤ (nbr c A).card := by
        have h1 : a ∈ nbr c A := nbr_symm.mp (mem_inter.mp hcK).1
        have h2 : b ∈ nbr c A := nbr_symm.mp (mem_inter.mp hcK).2
        have := card_le_card (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
        rwa [card_pair hab] at this
      refine edge_shattered_of_graph hA hcb.symm (pair_mem_of_mem_nbr hA (mem_inter.mp hcK).2)
        hnb2 hnc2 ⟨{a, c'}, pair_mem_of_mem_nbr hA (mem_inter.mp hc'K).1,
          disjoint_left.mpr fun x h1 h2 => ?_⟩
      rcases mem_insert.mp h1 with rfl | hxc'
      · rcases mem_insert.mp h2 with rfl | hxc
        · exact hab rfl
        · exact hca (mem_singleton.mp hxc).symm
      · have := mem_singleton.mp hxc'; subst this
        rcases mem_insert.mp h2 with hxb | hxc
        · exact hc'b hxb
        · exact hc'c (mem_singleton.mp hxc)
    have hsh_ge : 2 * K.card ≤ (shatteredPairs A).card := by
      have hle := card_le_card (union_subset hSa_sub hSb_sub)
      rw [card_union_of_disjoint hdisj_S, hSa_c, hSb_c] at hle
      omega
    by_cases hK3 : 3 ≤ K.card
    · exact Or.inr (by omega)
    · have hK2e : K.card = 2 := by omega
      refine Or.inl ⟨⟨1 + 1 + Pa.card, by omega⟩, by omega⟩
  · -- Case 2: No edge of `A` covers all edges of `A`.
    push Not at hcov
    let P := Q.filter fun x => (nbr x A).card = 1
    let I := A.filter fun e => (e ∩ P).Nonempty
    have hI_le : I.card ≤ P.card := by
      have hsub : I ⊆ P.biUnion (fun x => A.filter fun e => x ∈ e) := by
        intro e he
        obtain ⟨heA, x, hx⟩ := mem_filter.mp he
        exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).2, mem_filter.mpr ⟨heA, (mem_inter.mp hx).1⟩⟩
      calc I.card ≤ (P.biUnion (fun x => A.filter fun e => x ∈ e)).card := card_le_card hsub
        _ ≤ ∑ x ∈ P, (A.filter fun e => x ∈ e).card := card_biUnion_le
        _ = ∑ x ∈ P, (nbr x A).card := sum_congr rfl fun x _ => card_filter_mem_eq_card_nbr hA x
        _ = ∑ _x ∈ P, 1 := sum_congr rfl fun x hx => (mem_filter.mp hx).2
        _ = P.card := by simp
    have hrem_sub : A \ I ⊆ (Q \ P).powersetCard 2 := fun e he => by
      obtain ⟨heA, heI⟩ := mem_sdiff.mp he
      obtain ⟨heQ, hec⟩ := mem_powersetCard.mp (hA heA)
      refine mem_powersetCard.mpr ⟨fun x hxe => mem_sdiff.mpr ⟨heQ hxe, fun hxP => ?_⟩, hec⟩
      exact heI (mem_filter.mpr ⟨heA, ⟨x, mem_inter.mpr ⟨hxe, hxP⟩⟩⟩)
    have hP_le : P.card + 4 ≤ Q.card := by
      have hIA : (A \ I).card + I.card = A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
      have hQP : (Q \ P).card + P.card = Q.card := card_sdiff_add_card_eq_card (filter_subset _ _)
      have hle : (A \ I).card ≤ (Q \ P).card.choose 2 :=
        (card_le_card hrem_sub).trans_eq (card_powersetCard _ _)
      have hch : (Q \ P).card + 1 ≤ (Q \ P).card.choose 2 := by omega
      have h4 : 4 ≤ (Q \ P).card := by
        have hno : ∀ r, r ≤ 3 → ¬ r + 1 ≤ r.choose 2 := by intro r hr; interval_cases r <;> decide
        by_contra! hlt
        exact hno _ (by omega) hch
      omega
    have hbad_sub : A \ shatteredPairs A ⊆ I := fun e he => by
      obtain ⟨heA, heS⟩ := mem_sdiff.mp he
      obtain ⟨heQ, hec⟩ := mem_powersetCard.mp (hA heA)
      obtain ⟨a, hae, b, hbe, hab⟩ := one_lt_card.mp (by rw [hec]; decide : 1 < e.card)
      have he_eq : e = {a, b} := pair_eq_of_mem_mem hec hab hae hbe
      have hba : b ∈ nbr a A := mem_nbr_of_pair_mem hab (he_eq ▸ heA)
      have hab' : a ∈ nbr b A := mem_nbr_of_pair_mem hab.symm (by rwa [Finset.pair_comm, ← he_eq])
      have hda1 : 1 ≤ (nbr a A).card := card_pos.mpr ⟨b, hba⟩
      have hdb1 : 1 ≤ (nbr b A).card := card_pos.mpr ⟨a, hab'⟩
      have hone : (nbr a A).card = 1 ∨ (nbr b A).card = 1 := by
        by_contra! hboth
        exact heS (he_eq.symm ▸ edge_shattered_of_graph hA hab (he_eq ▸ heA)
          (by omega) (by omega) (he_eq ▸ hcov e heA))
      refine mem_filter.mpr ⟨heA, ?_⟩
      rcases hone with ha1 | hb1
      · exact ⟨a, mem_inter.mpr ⟨hae, mem_filter.mpr ⟨heQ hae, ha1⟩⟩⟩
      · exact ⟨b, mem_inter.mpr ⟨hbe, mem_filter.mpr ⟨heQ hbe, hb1⟩⟩⟩
    have hsplit : (A \ shatteredPairs A).card + (A ∩ shatteredPairs A).card = A.card :=
      card_sdiff_add_card_inter A (shatteredPairs A)
    have hgood_le : (A ∩ shatteredPairs A).card ≤ (shatteredPairs A).card :=
      card_le_card inter_subset_right
    have hbad_le : (A \ shatteredPairs A).card ≤ P.card :=
      (card_le_card hbad_sub).trans hI_le
    exact Or.inr (by omega)

theorem graph_shattered_deficit_le {α : Type*} [DecidableEq α]
    {A : Finset (Finset α)} {Q : Finset α}
    (hA : A ⊆ Q.powersetCard 2) (hused : usedPoints A = Q)
    (hbig : Q.card + 1 ≤ A.card)
    (hdeg : ∀ x ∈ Q, 2 * (nbr x A).card ≤ A.card + 1) :
    A.card ≤ (shatteredPairs A).card + (Q.card - 3) := by
  rcases graph_shattered_deficit_aux hA hused hbig hdeg with ⟨_, h⟩ | h
  · exact h
  · omega

theorem graph_shattered_deficit_le_odd {α : Type*} [DecidableEq α]
    {A : Finset (Finset α)} {Q : Finset α}
    (hA : A ⊆ Q.powersetCard 2) (hused : usedPoints A = Q)
    (hbig : Q.card + 1 ≤ A.card)
    (hdeg : ∀ x ∈ Q, 2 * (nbr x A).card ≤ A.card + 1)
    (hodd : Odd Q.card) :
    A.card ≤ (shatteredPairs A).card + (Q.card - 4) := by
  rcases graph_shattered_deficit_aux hA hused hbig hdeg with ⟨heven, _⟩ | h
  · exact (Nat.not_even_iff_odd.mpr hodd heven).elim
  · exact h

theorem near_graph_link_deficit {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {u : α}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1)
    (hgraph : ∀ e ∈ F.memberSubfamily u, e.card = 2)
    (hbig : (nbr u F).card + 1 ≤ (F.memberSubfamily u).card) :
    (F.memberSubfamily u).card ≤
      (shatteredPairs (F.memberSubfamily u)).card + ((nbr u F).card - 3) := by
  let A := F.memberSubfamily u
  let Q := nbr u F
  have hused : usedPoints A = Q := link_support F u
  have hA : A ⊆ Q.powersetCard 2 := fun e he =>
    mem_powersetCard.mpr ⟨(in_used he).trans hused.subset, hgraph e he⟩
  have hdeg : ∀ x ∈ Q, 2 * (nbr x A).card ≤ A.card + 1 := fun x hx => by
    have h1 := near_link_degree_le_omit hac hv hl hgap hx
    have h2 := card_memberSubfamily_add_card_nonMemberSubfamily x A
    have h3 := card_memberSubfamily_eq_card_nbr hA x
    change (nbr x A).card ≤ (A.nonMemberSubfamily x).card + 1 at h1
    omega
  exact graph_shattered_deficit_le hA hused hbig hdeg

theorem near_graph_link_deficit_odd {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {u : α}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1)
    (hgraph : ∀ e ∈ F.memberSubfamily u, e.card = 2)
    (hbig : (nbr u F).card + 1 ≤ (F.memberSubfamily u).card)
    (hodd : Odd (nbr u F).card) :
    (F.memberSubfamily u).card ≤
      (shatteredPairs (F.memberSubfamily u)).card + ((nbr u F).card - 4) := by
  let A := F.memberSubfamily u
  let Q := nbr u F
  have hused : usedPoints A = Q := link_support F u
  have hA : A ⊆ Q.powersetCard 2 := fun e he =>
    mem_powersetCard.mpr ⟨(in_used he).trans hused.subset, hgraph e he⟩
  have hdeg : ∀ x ∈ Q, 2 * (nbr x A).card ≤ A.card + 1 := fun x hx => by
    have h1 := near_link_degree_le_omit hac hv hl hgap hx
    have h2 := card_memberSubfamily_add_card_nonMemberSubfamily x A
    have h3 := card_memberSubfamily_eq_card_nbr hA x
    change (nbr x A).card ≤ (A.nonMemberSubfamily x).card + 1 at h1
    omega
  exact graph_shattered_deficit_le_odd hA hused hbig hdeg hodd

end VCShadow.Sections
#print axioms VCShadow.Sections.graph_shattered_deficit_le
#print axioms VCShadow.Sections.graph_shattered_deficit_le_odd
#print axioms VCShadow.Sections.near_graph_link_deficit
#print axioms VCShadow.Sections.near_graph_link_deficit_odd
