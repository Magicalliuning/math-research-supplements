import TopRows

/-!
# The actual-shadow bound when distinct larger members share no m-face

Here m may be any lower bound on member size strictly above d. If some
member is larger than m, one extra independent row forces strictness.
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {d m : ℕ} {F H : Finset (Finset α)}
  {A B U T X Y : Finset α}

/-- Pick two m-faces of B. Only the first contains T. The trace of the
second on T is itself realized by a different original member. -/
theorem two_pivots (h : ThinAt m F) (hb : B ∈ F) (hbig : m < B.card)
    (hne : (F.erase B).Nonempty) :
    ∃ T X Y : Finset α, T ⊆ X ∧ X ⊆ B ∧ X.card = m ∧ Y ⊆ B ∧ Y.card = m ∧
      ¬ T ⊆ Y ∧ Recorded F T Y ∧ ∀ A ∈ F, A ≠ B → ¬ T ⊆ A := by
  obtain ⟨A,ha,hmax⟩ := (F.erase B).exists_max_image (fun C => (B ∩ C).card) hne
  obtain ⟨hn,haf⟩ := mem_erase.mp ha
  have hlt := h B hb A haf hn.symm
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ B ⊆ A from fun hs => by
    rw [inter_eq_left.mpr hs] at hlt; omega)
  obtain ⟨hzb,hza⟩ := mem_sdiff.mp hz
  let T := insert z (B ∩ A)
  have htc : T.card = (B ∩ A).card + 1 :=
    card_insert_of_notMem fun he => hza (mem_inter.mp he).2
  have htB : T ⊆ B := insert_subset_iff.mpr ⟨hzb,inter_subset_left⟩
  obtain ⟨X,htx,hxb,hxc⟩ := exists_subsuperset_card_eq htB (by omega : T.card ≤ m) hbig.le
  have hsub : B ∩ A ⊆ B.erase z :=
    subset_erase.mpr ⟨inter_subset_left,fun he => hza (mem_inter.mp he).2⟩
  obtain ⟨Y,hiy,hyb,hyc⟩ := exists_subsuperset_card_eq hsub hlt.le (by
    rw [card_erase_of_mem hzb]; omega)
  have hzy : z ∉ Y := fun he => notMem_erase _ _ (hyb he)
  have hty : ¬ T ⊆ Y := fun he => hzy (he (mem_insert_self _ _))
  refine ⟨T,X,Y,htx,hxb,hxc,hyb.trans (erase_subset _ _),hyc,hty,⟨A,haf,?_⟩,?_⟩
  · ext i
    by_cases hiz : i = z
    · subst i; simp [T,hza,hzy]
    have hi : i ∈ B ∩ A → i ∈ Y := fun hi => hiy hi
    simp only [T,mem_inter,mem_insert] at hi ⊢
    tauto
  · intro C hc hne' hs
    have h1 := card_le_card (subset_inter htB hs)
    have h2 := hmax C (mem_erase.mpr ⟨hne',hc⟩)
    omega

variable [Fintype α]

theorem ThinAt.strict (h : ThinAt m F) (hv : F.vcDim ≤ d) (hdm : d ≤ m)
    (hm : 0 < m) (hl : ∀ A ∈ F, m ≤ A.card) (hb : B ∈ F) (hbig : m < B.card)
    (hne : (F.erase B).Nonempty) : F.card < (shadow d F).card := by
  obtain ⟨H,hcount,hr,hproj,hind⟩ := h.background hv hdm hm hl hb
  obtain ⟨T,X,Y,htx,hxb,hxc,hyb,hyc,hty,hrec,hu⟩ := two_pivots h hb hbig hne
  have htb := htx.trans hxb
  have hrecord (R : Finset α) (hR : R ∈ H) : Recorded F B R := by
    obtain ⟨C,hC,_,_,he⟩ := hproj R hR
    exact ⟨C,hC,he⟩
  have hy (R : Finset α) (hR : R ∈ H) : ¬ Y ⊆ R := by
    obtain ⟨C,hC,hn,hs,_⟩ := hproj R hR
    exact fun he => hn (h.unique hC hb hyc (he.trans hs) hyb)
  have ht (R : Finset α) (hR : R ∈ H) : ¬ T ⊆ R := by
    obtain ⟨C,hC,hn,hs,_⟩ := hproj R hR
    exact fun he => hu C hC hn (he.trans hs)
  have hi := insert_pivot hdm hr hv (fun R hR => (hrecord R hR).restrict hyb)
    hy Subset.rfl hyc hyb hb hind
  have hi' : Function.Injective (incidence d (insert X (insert Y H))) := by
    refine insert_pivot hdm ?_ hv ?_ ?_ htx hxc hxb hb hi
    · intro R hR
      rcases mem_insert.mp hR with rfl | hh
      · exact hyc
      · exact hr R hh
    · intro R hR
      rcases mem_insert.mp hR with rfl | hh
      · exact hrec
      · exact (hrecord R hh).restrict htb
    · intro R hR
      rcases mem_insert.mp hR with rfl | hh
      · exact hty
      · exact ht _ hh
  have hs : shadow d (insert X (insert Y H)) ⊆ shadow d F := by
    intro P hp
    obtain ⟨hpc,R,hR,hpr⟩ := mem_shadow.mp hp
    rcases mem_insert.mp hR with rfl | hR'
    · exact mem_shadow.mpr ⟨hpc,B,hb,hpr.trans hxb⟩
    rcases mem_insert.mp hR' with rfl | hh
    · exact mem_shadow.mpr ⟨hpc,B,hb,hpr.trans hyb⟩
    obtain ⟨C,hC,_,hs',_⟩ := hproj R hh
    exact mem_shadow.mpr ⟨hpc,C,hC,hpr.trans hs'⟩
  have hnY : Y ∉ H := fun he => hy _ he Subset.rfl
  have hnX : X ∉ insert Y H := by
    intro he
    rcases mem_insert.mp he with hxy | hh
    · exact hty (hxy ▸ htx)
    · exact ht _ hh htx
  have hle := (card_le_shadow_of_injective hi').trans (card_le_card hs)
  rw [card_insert_of_notMem hnX,card_insert_of_notMem hnY,hcount] at hle
  exact hle

theorem disjoint_m_faces_shadow (hd : 1 ≤ d) (hdm : d < m)
    (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : ∀ A ∈ F, m ≤ A.card)
    (hsep : ∀ A ∈ F, m < A.card → ∀ B ∈ F, m < B.card → A ≠ B → (A ∩ B).card < m) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  have h : ThinAt m F := by
    intro A ha B hb hn
    by_cases ha' : m < A.card
    · by_cases hb' : m < B.card
      · exact hsep A ha ha' B hb hb' hn
      · by_contra! hge
        have he := eq_of_subset_of_card_le (show A ∩ B ⊆ B from inter_subset_right) (by omega)
        exact hn (hac B hb A ha (inter_eq_right.mp he)).symm
    · by_contra! hge
      have he := eq_of_subset_of_card_le (show A ∩ B ⊆ A from inter_subset_left) (by omega)
      exact hn (hac A ha B hb (inter_eq_left.mp he))
  have hm : Large d F := fun _ ha => hdm.trans_le (hl _ ha)
  obtain ⟨B,hb,hmax⟩ := F.exists_max_image card hne
  by_cases he : ∀ A ∈ F, A.card = B.card
  · exact uniform_shadow hd hne hac hv hm he
  push Not at he
  obtain ⟨A,ha,hne'⟩ := he
  have hbig := (hl A ha).trans_lt (lt_of_le_of_ne (hmax A ha) hne')
  have hlt := h.strict hv hdm.le (by omega) hl hb hbig
    ⟨A,mem_erase.mpr ⟨fun heq => hne' (congrArg card heq),ha⟩⟩
  exact ⟨hlt.le,fun he' => (hlt.ne he').elim,layer_eq_card⟩

end VCShadow
#print axioms VCShadow.two_pivots
#print axioms VCShadow.ThinAt.strict
#print axioms VCShadow.disjoint_m_faces_shadow
