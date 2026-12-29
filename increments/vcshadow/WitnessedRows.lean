import OmissionClassification

/-!
# Counting (d+1)-rows with fully witnessed boundaries

Q can be any set not containing a bottom member. In particular it
can be any larger member. No condition on the larger ranks is used.
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {F J : Finset (Finset α)}
  {d : ℕ} {Q X Y : Finset α}

def ExtendsInside (d : ℕ) (F : Finset (Finset α)) (Q : Finset α) :=
  (Q.powersetCard (d+1)) ∩ shadow (d+1) F

def witnessedRows (d : ℕ) (F : Finset (Finset α)) (Q : Finset α) :=
  (ExtendsInside d F Q).filter fun Y => Y.powersetCard d ⊆ shadow d (bottom d F)

theorem witnessed_recorded (hout : ∀ A ∈ bottom d F, ¬ A ⊆ Q)
    (hx : X ∈ witnessedRows d F Q) (hy : Y ∈ witnessedRows d F Q) :
    Recorded F X Y := by
  obtain ⟨hx',_⟩ := mem_filter.mp hx
  obtain ⟨hy',hcov⟩ := mem_filter.mp hy
  obtain ⟨hxq,hxc⟩ := mem_powersetCard.mp (mem_inter.mp hx').1
  obtain ⟨hyq,hyc⟩ := mem_powersetCard.mp (mem_inter.mp hy').1
  by_cases he : X = Y
  · subst Y
    obtain ⟨_,B,hb,hs⟩ := mem_shadow.mp (mem_inter.mp hx').2
    exact ⟨B,hb,(inter_eq_left.mpr hs).trans (inter_self _).symm⟩
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ Y ⊆ X from fun hs =>
    he (eq_of_subset_of_card_le hs (by omega)).symm)
  obtain ⟨hiy,hix⟩ := mem_sdiff.mp hi
  have hc : (Y.erase i).card = d := by rw [card_erase_of_mem hiy,hyc];omega
  obtain ⟨_,A,ha,hsa⟩ := mem_shadow.mp (hcov
    (mem_powersetCard.mpr ⟨erase_subset i Y,hc⟩))
  have hlt := card_lt_card (show Q ∩ A ⊂ A from
    ⟨inter_subset_right,fun hh => hout _ ha (hh.trans inter_subset_left)⟩)
  have haC := (mem_filter.mp ha).2
  have hqa := eq_of_subset_of_card_le (subset_inter ((erase_subset _ _).trans hyq) hsa)
    (by omega)
  have hrec : Recorded F Q (Y.erase i) :=
    ⟨A,(mem_filter.mp ha).1,hqa.symm.trans
      (inter_eq_right.mpr ((erase_subset _ _).trans hyq)).symm⟩
  obtain ⟨C,hC,hce⟩ := hrec.restrict hxq
  refine ⟨C,hC,hce.trans ?_⟩
  ext z
  by_cases hz : z = i
  · subst z; simp [hix]
  · simp [hz]

theorem witnessed_bound [Fintype α] (hout : ∀ A ∈ bottom d F, ¬ A ⊆ Q)
    (hac : IsAC F) (hv : F.vcDim ≤ d) :
    (bottom d F).card + (witnessedRows d F Q).card ≤ (shadow d F).card := by
  let L := bottom d F
  let J := witnessedRows d F Q
  have hs : L ⊆ F := filter_subset _ _
  have hr (X : Finset α) (hx : X ∈ J) : X ⊆ Q ∧ X.card = d+1 :=
    mem_powersetCard.mp (mem_inter.mp (mem_filter.mp hx).1).1
  have hd : Disjoint L J := disjoint_left.mpr fun _ hx hy => hout _ hx (hr _ hy).1
  have hsub : shadow d (L ∪ J) ⊆ shadow d F := by
    intro P hp
    obtain ⟨hpc,R,hR,hpr⟩ := mem_shadow.mp hp
    rcases mem_union.mp hR with hh | hh
    · exact mem_shadow.mpr ⟨hpc,R,hs hh,hpr⟩
    obtain ⟨_,B,hb,hs'⟩ := mem_shadow.mp (mem_inter.mp (mem_filter.mp hh).1).2
    exact mem_shadow.mpr ⟨hpc,B,hb,hpr.trans hs'⟩
  have hi : Function.Injective (incidence d (L ∪ J)) := by
    by_contra hn
    obtain ⟨G,hg,ha⟩ := active_subset hn
    have hg' (R : Finset α) (hR : R ∈ G) : R.card = d+1 :=
      (mem_union.mp (hg hR)).elim (fun hh => (mem_filter.mp hh).2) (fun hh => (hr _ hh).2)
    have hgl : G ⊆ L := by
      intro R hR
      rcases mem_union.mp (hg hR) with hL | hJ
      · exact hL
      have hrec (Y : Finset α) (hy : Y ∈ G) : Recorded F R Y := by
        rcases mem_union.mp (hg hy) with hl | hj
        · exact ⟨Y,hs hl,rfl⟩
        · exact witnessed_recorded hout hJ hj
      exact (ha.no_pivot (Nat.le_succ d) hg' hv hrec hR Subset.rfl
        (fun Y hy hh => (eq_of_subset_of_card_le hh (by rw [hg' Y hy,hg' R hR])).symm)).elim
    exact ha.contradicts hgl (bottom_independent hac hv)
  have hle := (card_le_shadow_of_injective hi).trans (card_le_card hsub)
  rwa [card_union_of_disjoint hd] at hle

theorem lost_rows (Q : Finset α) (d : ℕ) (F : Finset (Finset α)) :
    (ExtendsInside d F Q).card ≤ (witnessedRows d F Q).card +
      ((unmapped d F) ∩ Q.powersetCard d).card * (Q.card-d) := by
  classical
  let M := unmapped d F ∩ Q.powersetCard d
  let addOne := fun T : Finset α => (Q \ T).image (fun i => insert i T)
  have hsub : ExtendsInside d F Q ⊆ witnessedRows d F Q ∪ M.biUnion addOne := by
    intro Y hy
    by_cases h : Y.powersetCard d ⊆ shadow d (bottom d F)
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
    obtain ⟨T,ht⟩ := sdiff_nonempty.mpr h
    obtain ⟨hty,htn⟩ := mem_sdiff.mp ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hty
    obtain ⟨hyq,hyc⟩ := mem_powersetCard.mp (mem_inter.mp hy).1
    obtain ⟨_,A,ha,hya⟩ := mem_shadow.mp (mem_inter.mp hy).2
    have htm : T ∈ M := mem_inter.mpr ⟨mem_sdiff.mpr
      ⟨mem_shadow.mpr ⟨hc,A,ha,hs.trans hya⟩,htn⟩,mem_powersetCard.mpr ⟨hs.trans hyq,hc⟩⟩
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ Y ⊆ T from fun hs' => by
      have := card_le_card hs'; omega)
    obtain ⟨hiy,hin⟩ := mem_sdiff.mp hi
    have he := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hiy,hs⟩)
      (by rw [card_insert_of_notMem hin,hyc,hc])
    exact mem_union_right _ (mem_biUnion.mpr ⟨T,htm,mem_image.mpr
      ⟨i,mem_sdiff.mpr ⟨hyq hiy,hin⟩,he⟩⟩)
  apply (card_le_card hsub).trans
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  have hsum : (M.biUnion addOne).card ≤ ∑ _T ∈ M, (Q.card-d) := by
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro T ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_inter.mp ht).2
    exact (card_image_le (f := fun i => insert i T) (s := Q \ T)).trans
      (by rw [card_sdiff_of_subset hs,hc])
  simpa only [sum_const,smul_eq_mul] using hsum

end VCShadow
#print axioms VCShadow.witnessed_bound
#print axioms VCShadow.lost_rows
