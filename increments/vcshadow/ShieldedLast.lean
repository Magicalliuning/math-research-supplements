import ShieldedEquality

/-!
# A one-unit projection estimate with a prescribed set of retained points

Only differences below d-1 need to meet Z. At least d-1 points
of each member remain outside Z. First delete coordinates outside
Z, stopping at Z where all nonempty low faces are already paid.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {Q Z : Finset α} {k : ℕ} {z : α}

structure Retained (k : ℕ) (F : Finset (Finset α)) (Z : Finset α) : Prop where
  outside : ∀ A ∈ F, k ≤ (A \ Z).card
  hit : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → (A \ B).card < k →
    ∃ i ∈ A \ B, i ∈ Z

theorem Retained.sub {G : Finset (Finset α)} (h : Retained k F Z) (hg : G ⊆ F) :
    Retained k G Z :=
  ⟨fun A ha => h.outside A (hg ha),fun A ha B hb => h.hit A (hg ha) B (hg hb)⟩

theorem Retained.member (h : Retained k F Z) (z : α) :
    Protected k (F.memberSubfamily z) Z := by
  constructor
  · intro A ha
    obtain ⟨hA,_⟩ := mem_memberSubfamily.mp ha
    have hh := h.outside _ hA
    have hsub : insert z A \ Z ⊆ insert z (A \ Z) := by
      intro i hi
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
      exact mem_insert.mpr ((mem_insert.mp h1).imp_right fun hh' => mem_sdiff.mpr ⟨hh',h2⟩)
    exact hh.trans ((card_le_card hsub).trans (card_insert_le _ _))
  intro A ha B hb hl hc
  obtain ⟨hA,hza⟩ := mem_memberSubfamily.mp ha
  obtain ⟨hB,hzb⟩ := mem_memberSubfamily.mp hb
  have he : insert z A \ insert z B = A \ B := by
    ext i
    by_cases hi : i = z
    · simp [hi,hza]
    simp [hi]
  have hh := h.hit _ hA _ hB (by rw [card_insert_of_notMem hza,card_insert_of_notMem hzb];omega)
    (by rw [he];omega)
  rwa [he] at hh

theorem Retained.exchange (h : Retained k F Z) (hac : IsAC F) (x y : α) :
    Protected k (twins x y F) Z := by
  apply (h.member x).sub
  intro U hu
  obtain ⟨hx,_,hU,_⟩ := twins_lift hac hu
  exact mem_memberSubfamily.mpr ⟨hU,hx⟩

theorem Retained.double (h : Retained k F Z) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F)
    (hz : z ∈ Q) (hq : Z ⊆ Q) :
    (Sections.double z (traces Q F)).card ≤
      (Sections.double z (insert ∅ (traces Q (shadow (k+1) F)))).card := by
  have hg : pairedLink F Q z ⊆ F.memberSubfamily z := filter_subset _ _
  have hvc := double_vc (traces_vc hv Q) z
  rw [← link_traces F hz] at hvc ⊢
  have hs (A : Finset α) (ha : A ∈ pairedLink F Q z) : k ≤ A.card := by
    obtain ⟨hA,hza⟩ := mem_memberSubfamily.mp (hg ha)
    have hh := hl _ hA
    rw [card_insert_of_notMem hza] at hh
    omega
  refine (((h.member z).sub hg).traces_le hvc hs (Or.inl hq)).trans (card_le_card ?_)
  intro Y hy
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hy
  obtain ⟨htc,A,ha,hta⟩ := mem_shadow.mp ht
  obtain ⟨ha',h0⟩ := mem_filter.mp ha
  obtain ⟨haf,hza⟩ := mem_memberSubfamily.mp ha'
  have hzt : z ∉ T := fun hh => hza (hta hh)
  have hn : z ∉ Q ∩ T := fun hh => hzt (mem_inter.mp hh).2
  have hh : insert z (Q ∩ T) ∈ traces Q (shadow (k+1) F) := by
    exact mem_image.mpr ⟨insert z T,mem_shadow.mpr
      ⟨by rw [card_insert_of_notMem hzt,htc],_,haf,insert_subset_insert _ hta⟩,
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
    have hw : k ≤ (B \ Q).card := by
      by_contra! hlt'
      obtain ⟨i,hi,hiz⟩ := h.hit B hb _ haf hlt ((card_le_card hsmall).trans_lt hlt')
      exact (mem_sdiff.mp (hsmall hi)).2 (hq hiz)
    have := card_pos.mpr he
    omega
  rw [card_insert_of_notMem hza] at hge
  have h1 := dropped_card hB
  have h2 := card_sdiff_add_card_inter A Q
  have h3 := card_sdiff_add_card_inter T Q
  rw [inter_comm] at h2 h3
  have h4 := card_le_card (sdiff_subset_sdiff_left Q hta)
  omega

theorem Retained.bound (h : Retained k F Z) (hv : F.vcDim ≤ k+1)
    (hl : Large (k+1) F) (hq : Z ⊆ Q) :
    (traces Q F).card ≤ (insert ∅ (traces Q (shadow (k+1) F))).card := by
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    by_cases he : Q ⊆ Z
    · refine (card_le_card_shatterer _).trans (card_le_card ?_)
      intro S hs
      rcases S.eq_empty_or_nonempty with rfl | hn
      · exact mem_insert_self _ _
      have hsh := mem_shatterer.mp hs
      obtain ⟨X,hx,hsub⟩ := hsh.exists_superset
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
      have hc := hsh.card_le_vcDim.trans (traces_vc hv Q)
      have hh := (h.outside A ha).trans (card_le_card (sdiff_subset_sdiff
        (Subset.rfl : A ⊆ A) he))
      have := card_pos.mpr hn
      exact mem_insert_of_mem (complete_trace hsub hc (by omega) ha)
    obtain ⟨x,hx⟩ := sdiff_nonempty.mpr he
    obtain ⟨hxq,hxz⟩ := mem_sdiff.mp hx
    have h1 := ih _ (erase_ssubset hxq) (subset_erase.mpr ⟨hq,hxz⟩)
    have h2 := h.double hv hl hxq hq
    have h3 := section_count x (traces Q F)
    have h4 := section_count x (insert ∅ (traces Q (shadow (k+1) F)))
    rw [project_traces] at h3
    rw [project_insert_empty,project_traces] at h4
    omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.Retained.bound
