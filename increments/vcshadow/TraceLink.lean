import NearExchangeRanks

/-!
# Restricting a link to the traces that lift on both sides

The projected link has the reduced VC bound even when the whole
link does not. The rank separation of the original rows is preserved.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {Q S A X : Finset α} {z : α} {k r : ℕ}

def pairedLink (F : Finset (Finset α)) (Q : Finset α) (z : α) :=
  (F.memberSubfamily z).filter fun A => Q ∩ A ∈ traces Q F

theorem link_traces (F : Finset (Finset α)) (hz : z ∈ Q) :
    traces Q (pairedLink F Q z) = double z (traces Q F) := by
  ext X
  constructor
  · intro hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨hta,hf⟩ := mem_filter.mp ha
    obtain ⟨hA,hzA⟩ := mem_memberSubfamily.mp hta
    exact mem_double.mpr ⟨fun hh => hzA (mem_inter.mp hh).2,hf,
      mem_image.mpr ⟨_,hA,inter_insert_of_mem hz⟩⟩
  intro hx
  obtain ⟨hzx,h0,h1⟩ := mem_double.mp hx
  obtain ⟨A,ha,he⟩ := mem_image.mp h1
  have hza := (mem_inter.mp (he.symm.subset (mem_insert_self _ _))).2
  have hh : Q ∩ A.erase z = X := by
    have he' : Q ∩ A.erase z = (Q ∩ A).erase z := by
      ext i
      simp only [mem_inter,mem_erase]
      tauto
    rw [he',he,erase_insert hzx]
  exact mem_image.mpr ⟨A.erase z,mem_filter.mpr
    ⟨mem_memberSubfamily.mpr ⟨by rwa [insert_erase hza],notMem_erase _ _⟩,
      hh.symm ▸ h0⟩,hh⟩

theorem CrossDistance.member (hr : CrossDistance r F) (z : α) :
    CrossDistance r (F.memberSubfamily z) := by
  intro A ha B hb hlt
  obtain ⟨hA,hza⟩ := mem_memberSubfamily.mp ha
  obtain ⟨hB,hzb⟩ := mem_memberSubfamily.mp hb
  have he : insert z A \ insert z B = A \ B := by
    ext i
    by_cases hi : i = z
    · simp [hi,hza]
    simp [hi]
  have hh := hr _ hA _ hB (by rw [card_insert_of_notMem hza,card_insert_of_notMem hzb];omega)
  rwa [he] at hh

theorem CrossDistance.sub (hr : CrossDistance r F) (hs : G ⊆ F) : CrossDistance r G :=
  fun A ha B hb => hr A (hs ha) B (hs hb)

theorem CrossDistance.paired_count (hr : CrossDistance k F) (hv : (traces Q F).vcDim ≤ k+1)
    (hl : ∀ A ∈ F, k+1 ≤ A.card) (hz : z ∈ Q) :
    (double z (traces Q F)).card ≤ (traces Q (shadow k (pairedLink F Q z))).card := by
  have hg : pairedLink F Q z ⊆ F.memberSubfamily z := filter_subset _ _
  have he := (hr.member z).sub hg
  have hs (A : Finset α) (ha : A ∈ pairedLink F Q z) : k ≤ A.card := by
    obtain ⟨hA,hza⟩ := mem_memberSubfamily.mp (hg ha)
    have hh := hl _ hA
    rw [card_insert_of_notMem hza] at hh
    omega
  have hc := double_vc hv z
  rw [← link_traces F hz] at hc ⊢
  by_contra! hbad
  obtain ⟨R,hR,hh⟩ := (initial_state k _ Q).obstruction hc (by simpa using hs) hbad
  rw [Nat.zero_add] at hh
  exact he.safe Q R hR hh

theorem paired_shadow (hr : CrossDistance k F) (hz : z ∈ Q) :
    traces Q (shadow k (pairedLink F Q z)) ⊆
      double z (insert ∅ (traces Q (shadow (k+1) F))) := by
  intro Y hy
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hy
  obtain ⟨htc,A,ha,hta⟩ := mem_shadow.mp ht
  obtain ⟨ha',h0⟩ := mem_filter.mp ha
  obtain ⟨haf,hza⟩ := mem_memberSubfamily.mp ha'
  have hzt : z ∉ T := fun hh => hza (hta hh)
  have hn : z ∉ Q ∩ T := fun hh => hzt (mem_inter.mp hh).2
  have hh : insert z (Q ∩ T) ∈ traces Q (shadow (k+1) F) := by
    refine mem_image.mpr ⟨insert z T,mem_shadow.mpr
      ⟨by rw [card_insert_of_notMem hzt,htc],_,haf,insert_subset_insert z hta⟩,
      inter_insert_of_mem hz⟩
  refine mem_double.mpr ⟨hn,?_,mem_insert_of_mem hh⟩
  rcases (Q ∩ T).eq_empty_or_nonempty with he | he
  · exact mem_insert.mpr (Or.inl he)
  obtain ⟨B,hb,hB⟩ := mem_image.mp h0
  have hsub : Q ∩ T ⊆ Q ∩ B := (inter_subset_inter Subset.rfl hta).trans hB.symm.subset
  have hc := (card_le_card (inter_subset_right : Q ∩ T ⊆ T)).trans htc.le
  apply mem_insert_of_mem
  apply complete_trace hsub (by omega) _ hb
  rcases lt_or_ge B.card (insert z A).card with hlt | hge
  · have hsmall : B \ insert z A ⊆ B \ Q := by
      intro i hi
      obtain ⟨hib,hin⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨hib,fun hiq => hin (mem_insert_of_mem
        (mem_inter.mp (hB.subset (mem_inter.mpr ⟨hiq,hib⟩))).2)⟩
    have hw := (hr _ hb _ haf hlt).trans (card_le_card hsmall)
    have := card_pos.mpr he
    omega
  rw [card_insert_of_notMem hza] at hge
  have h1 := dropped_card hB
  have h2 := card_sdiff_add_card_inter A Q
  have h3 := card_sdiff_add_card_inter T Q
  rw [inter_comm] at h2 h3
  have h4 := card_le_card (sdiff_subset_sdiff_left Q hta)
  omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.CrossDistance.paired_count
#print axioms VCShadow.FieldProof.paired_shadow
