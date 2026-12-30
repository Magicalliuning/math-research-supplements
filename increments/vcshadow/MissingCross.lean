import TwoGapLayer

/-! A complete triple shadow cannot leave only two support points outside it. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {x y : α} {U S X : Finset α} {r : ℕ}

theorem almost_layer_covers (hu : U.card = r+2) (hs : S ⊆ U)
    (hsc : S.card < r) (hd : U.powersetCard r \ {X} ⊆ F) :
    ∃ B ∈ F, S ⊆ B := by
  have htr : 2 ≤ ((U \ S).powersetCard (r-S.card)).card := by
    rw [card_powersetCard,card_sdiff_of_subset hs,← Nat.choose_symm (show r-S.card ≤ U.card-S.card by omega),
      show U.card-S.card-(r-S.card) = 2 by omega]
    exact (show 2 ≤ Nat.choose 3 2 by decide).trans (Nat.choose_le_choose _ (by omega))
  obtain ⟨A,ha,B,hb,hab⟩ := one_lt_card.mp htr
  have hrow (R : Finset α) (hr : R ∈ (U \ S).powersetCard (r-S.card)) :
      S ∪ R ∈ U.powersetCard r ∧ (S ∪ R) \ S = R := by
    obtain ⟨hR,hRc⟩ := mem_powersetCard.mp hr
    have hd : Disjoint S R := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hR hj)).2 hi
    exact ⟨mem_powersetCard.mpr ⟨union_subset hs (hR.trans sdiff_subset),
      by rw [card_union_of_disjoint hd,hRc];omega⟩,by
        ext i
        simp only [mem_sdiff,mem_union]
        have hni : i ∈ R → i ∉ S := fun h => (mem_sdiff.mp (hR h)).2
        tauto⟩
  by_cases hh : S ∪ A = X
  · refine ⟨_,hd (mem_sdiff.mpr ⟨(hrow B hb).1,?_⟩),subset_union_left⟩
    intro he
    have heq := hh.trans (mem_singleton.mp he).symm
    exact hab ((hrow A ha).2.symm.trans ((congrArg (fun T => T \ S) heq).trans (hrow B hb).2))
  exact ⟨_,hd (mem_sdiff.mpr ⟨(hrow A ha).1,fun h => hh (mem_singleton.mp h)⟩),subset_union_left⟩

variable [Fintype α]

theorem no_large_triple_clique (ht : Tight 3 F) (h : Failure3 F)
    (hu : U ⊆ usedPoints F) (he : (usedPoints F \ U).card = 2)
    (hcl : U.powersetCard 3 ⊆ shadow 3 F) : False := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (usedPoints F \ U).card by omega)
  obtain ⟨hzF,hzu⟩ := mem_sdiff.mp hz
  obtain ⟨A,ha,hza⟩ := mem_used.mp hzF
  have h2 : 2 ≤ (A ∩ U).card := by
    have := card_sdiff_add_card_inter A U
    have := card_le_card (sdiff_subset_sdiff (in_used ha) (Subset.rfl : U ⊆ U))
    have := h.large _ ha
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp h2
  obtain ⟨hiA,hiU⟩ := mem_inter.mp hi
  obtain ⟨hjA,hjU⟩ := mem_inter.mp hj
  have hs : missingLink F i j ⊆ usedPoints F \ U := by
    intro v hv
    obtain ⟨hvF,hvi,hvj,hole⟩ := in_missing.mp hv
    refine mem_sdiff.mpr ⟨hvF,fun hvU => (hole_iff hij hvi hvj).mp hole (hcl ?_)⟩
    exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr
      ⟨hiU,insert_subset_iff.mpr ⟨hjU,singleton_subset_iff.mpr hvU⟩⟩,by
      rw [card_insert_of_notMem (show i ∉ ({j,v} : Finset α) by simp [hij,hvi.symm]),
        card_pair hvj.symm]⟩
  have hm := eq_of_subset_of_card_le hs (he.le.trans
    (tight_all_pairs_miss_two ht h (hu hiU) (hu hjU) hij))
  exact (in_missing.mp (show z ∈ missingLink F i j from hm.symm ▸ hz)).2.2.2 ⟨A,ha,hiA,hjA,hza⟩

theorem TwoHole.no_cover (h : TwoHole F x y)
    (hh : ∀ S ⊆ thirds F x y, S.card ≤ 3 → ∃ B ∈ twins x y F, S ⊆ B) : False := by
  let W := thirds F x y
  let R := insert x (insert y W)
  have hr : R ⊆ usedPoints F := insert_subset_iff.mpr ⟨h.left,insert_subset_iff.mpr
    ⟨h.right,fun _ hi => (pair_rest_iff.mp (mem_sdiff.mp hi).1).1⟩⟩
  have hx : x ∉ W := fun hm => (mem_thirds.mp hm).1 rfl
  have hy : y ∉ W := fun hm => (mem_thirds.mp hm).2.1 rfl
  have hR : (usedPoints F \ R).card = 2 := by
    rw [card_sdiff_of_subset hr]
    have hne := h.ne
    unfold R
    rw [card_insert_of_notMem (show x ∉ insert y W by simp [hne,hx]),card_insert_of_notMem hy]
    have := h.count
    unfold W
    omega
  refine no_large_triple_clique h.tight h.fails hr hR ?_
  intro T ht
  obtain ⟨hT,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨B,hb,hTB⟩ := hh (T ∩ W) inter_subset_right
    ((card_le_card inter_subset_left).trans hc.le)
  obtain ⟨_,_,hB,hB'⟩ := twins_lift h.fails.ac hb
  by_cases hyT : y ∈ T
  · by_cases hxT : x ∈ T
    · obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ T ⊆ {x,y} from fun hs => by
        have := (card_le_card hs).trans card_le_two;omega)
      obtain ⟨hit,hin⟩ := mem_sdiff.mp hi
      simp only [mem_insert,mem_singleton,not_or] at hin
      have hiW := (mem_insert.mp ((mem_insert.mp (hT hit)).resolve_left hin.1)).resolve_left hin.2
      obtain ⟨_,_,A,ha,hxA,hyA,hiA⟩ := mem_thirds.mp hiW
      have he := eq_of_subset_of_card_le (insert_subset_iff.mpr
        ⟨hxT,insert_subset_iff.mpr ⟨hyT,singleton_subset_iff.mpr hit⟩⟩) (by
        rw [hc,card_insert_of_notMem (show x ∉ ({y,i} : Finset α) by simp [h.ne,Ne.symm hin.1]),
          card_pair (Ne.symm hin.2)])
      exact mem_shadow.mpr ⟨hc,A,ha,he.symm.subset.trans (insert_subset_iff.mpr
        ⟨hxA,insert_subset_iff.mpr ⟨hyA,singleton_subset_iff.mpr hiA⟩⟩)⟩
    refine mem_shadow.mpr ⟨hc,_,hB',?_⟩
    intro i hi
    rcases mem_insert.mp ((mem_insert.mp (hT hi)).resolve_left (fun e => hxT (e ▸ hi))) with hiy | hiW
    · exact mem_insert.mpr (Or.inl hiy)
    exact mem_insert_of_mem (hTB (mem_inter.mpr ⟨hi,hiW⟩))
  refine mem_shadow.mpr ⟨hc,_,hB,?_⟩
  intro i hi
  rcases mem_insert.mp (hT hi) with hix | hi'
  · exact mem_insert.mpr (Or.inl hix)
  exact mem_insert_of_mem (hTB (mem_inter.mpr
    ⟨hi,(mem_insert.mp hi').resolve_left (fun e => hyT (e ▸ hi))⟩))

end VCShadow.Sections
#print axioms VCShadow.Sections.no_large_triple_clique
#print axioms VCShadow.Sections.TwoHole.no_cover
