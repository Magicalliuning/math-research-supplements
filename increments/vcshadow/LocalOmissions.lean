import MassCriterion

/-!
# Private omissions around a deficient shadow face

The exceptional member is chosen with its actual rational mass below
one. In the boundary case all codimension-one subfaces see exactly
the same set of missing extension points.
-/
namespace VCShadow.Lubell
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {A S T : Finset α} {d m : ℕ}

def gaps (d : ℕ) (F : Finset (Finset α)) (S : Finset α) :=
  (usedPoints F).filter fun i => i ∉ S ∧ insert i S ∉ shadow d F

def blocked (F : Finset (Finset α)) (T : Finset α) :=
  usedPoints F \ (T ∪ usedPoints (link F T))

theorem extension_iff {i : α} :
    i ∈ usedPoints (link F T) ↔ i ∉ T ∧ ∃ A ∈ F, T ⊆ A ∧ i ∈ A := by
  rw [Sections.mem_used]
  constructor
  · rintro ⟨X,hX,hix⟩
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hX
    obtain ⟨hf,hs⟩ := mem_filter.mp ha
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hix
    exact ⟨hn,A,hf,hs,hi⟩
  · rintro ⟨hn,A,ha,hs,hi⟩
    exact ⟨_,in_link ha hs,mem_sdiff.mpr ⟨hi,hn⟩⟩

theorem width_count (ht : T ∈ shadow d F) :
    (usedPoints F).card = d + width F T + (blocked F T).card := by
  obtain ⟨hc,A,ha,hta⟩ := mem_shadow.mp ht
  have hsub : T ∪ usedPoints (link F T) ⊆ usedPoints F := by
    refine union_subset (hta.trans (in_used ha)) ?_
    intro i hi
    obtain ⟨_,B,hb,_,hib⟩ := extension_iff.mp hi
    exact in_used hb hib
  have hd : Disjoint T (usedPoints (link F T)) :=
    disjoint_left.mpr fun _ hi hj => (extension_iff.mp hj).1 hi
  have := card_sdiff_add_card_eq_card hsub
  rw [card_union_of_disjoint hd,hc] at this
  unfold width blocked
  omega

theorem gaps_subset (ht : T ∈ shadow d F) (hs : S ⊆ T) (hc : S.card+1 = d) :
    gaps d F S ⊆ blocked F T := by
  intro i hi
  obtain ⟨hu,hn,hg⟩ := mem_filter.mp hi
  refine mem_sdiff.mpr ⟨hu,?_⟩
  intro him
  apply hg
  have hh : (insert i S).card = d := (card_insert_of_notMem hn).trans hc
  rcases mem_union.mp him with hit | he
  · obtain ⟨_,A,ha,hA⟩ := mem_shadow.mp ht
    exact mem_shadow.mpr ⟨hh,A,ha,(insert_subset_iff.mpr ⟨hit,hs⟩).trans hA⟩
  · obtain ⟨_,A,ha,hTA,hia⟩ := extension_iff.mp he
    exact mem_shadow.mpr ⟨hh,A,ha,insert_subset_iff.mpr ⟨hia,hs.trans hTA⟩⟩

theorem common_gap_bound [Fintype α] (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hbad : (shadow d F).card ≤ F.card)
    (hn : ¬ Layer d F) :
    ∃ A ∈ F, mass d F A < 1 ∧ ∃ T ∈ A.powersetCard d,
      A.card < width F T ∧ A.card + d + (blocked F T).card < (usedPoints F).card ∧
      ∀ S ⊆ T, S.card+1 = d → gaps d F S ⊆ blocked F T := by
  obtain ⟨A,ha,hm,T,ht,hw⟩ := mass_obstruction hd hne hac hv hl hbad hn
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  have ht' := mem_shadow.mpr ⟨hc,A,ha,hs⟩
  have := width_count ht'
  exact ⟨A,ha,hm,T,ht,hw,by omega,fun S hS => gaps_subset ht' hS⟩

theorem common_gap_boundary [Fintype α] (hd : 1 ≤ d)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hbad : (shadow d F).card ≤ F.card) (hn : ¬ Layer d F)
    (hm : ∀ S ⊆ usedPoints F, S.card+1 = d → m ≤ (gaps d F S).card)
    (hq : (usedPoints F).card ≤ 2*d+2+m) :
    (usedPoints F).card = 2*d+2+m ∧
    ∃ A ∈ F, A.card = d+1 ∧ mass d F A < 1 ∧ ∃ T ∈ A.powersetCard d,
      width F T = d+2 ∧ (blocked F T).card = m ∧
      ∀ S ⊆ T, S.card+1 = d → gaps d F S = blocked F T := by
  obtain ⟨A,ha,hma,T,ht,hw,hc,hsub⟩ := common_gap_bound hd hne hac hv hl hbad hn
  obtain ⟨hta,htc⟩ := mem_powersetCard.mp ht
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  have htc' : (T.erase i).card+1 = d := (card_erase_add_one hi).trans htc
  have hle := (hm (T.erase i) ((erase_subset _ _).trans (hta.trans (in_used ha))) htc').trans
    (card_le_card (hsub _ (erase_subset _ _) htc'))
  have hlA := hl _ ha
  have := width_count (mem_shadow.mpr ⟨htc,A,ha,hta⟩)
  refine ⟨by omega,A,ha,by omega,hma,T,ht,by omega,by omega,?_⟩
  intro S hs hsc
  exact eq_of_subset_of_card_le (hsub S hs hsc)
    ((show (blocked F T).card ≤ m by omega).trans (hm S (hs.trans (hta.trans (in_used ha))) hsc))

end VCShadow.Lubell
#print axioms VCShadow.Lubell.common_gap_bound
#print axioms VCShadow.Lubell.common_gap_boundary
