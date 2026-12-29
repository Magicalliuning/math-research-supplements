import HoleSize

/-!
# Close to the VC-one antichain bound: private signed coordinates

We orient each incidence column away from a distinguished row R. The
resulting family is laminar. No prior choice of a tree representation
is assumed. We keep the indices of repeated columns.
-/
namespace VCShadow.Columns
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {R Q A B C : Finset α} {i j : α}

def col (F : Finset (Finset α)) (R : Finset α) (i : α) :=
  F.filter fun A => ¬ (i ∈ A ↔ i ∈ R)

theorem mem_col : A ∈ col F R i ↔ A ∈ F ∧ ¬ (i ∈ A ↔ i ∈ R) := by
  simp only [col,mem_filter]

theorem pair_shattered
    (h : ∀ U ⊆ ({i,j} : Finset α), ∃ A ∈ F, (i ∈ A ↔ i ∈ U) ∧ (j ∈ A ↔ j ∈ U)) :
    F.Shatters {i,j} := by
  intro U hu
  obtain ⟨A,ha,h1,h2⟩ := h U hu
  refine ⟨A,ha,?_⟩
  ext k
  by_cases hki : k = i
  · subst k; simp [h1]
  by_cases hkj : k = j
  · subst k; simp [h2]
  have hn : k ∉ U := fun hk =>
    hkj (mem_singleton.mp ((mem_insert.mp (hu hk)).resolve_left hki))
  simp [hki,hkj,hn]

private theorem same_bit {a b c : Prop} (h : ¬(a ↔ c)) (g : ¬(b ↔ c)) : a ↔ b := by tauto

theorem comparable (hv : F.vcDim ≤ 1) (hr : R ∈ F)
    (hai : A ∈ col F R i) (haj : A ∈ col F R j) :
    col F R i ⊆ col F R j ∨ col F R j ⊆ col F R i := by
  by_contra! hn
  obtain ⟨B,hB⟩ := sdiff_nonempty.mpr hn.1
  obtain ⟨C,hC⟩ := sdiff_nonempty.mpr hn.2
  have hne : i ≠ j := by rintro rfl; exact hn.1 Subset.rfl
  obtain ⟨hbi,hbj⟩ := mem_sdiff.mp hB
  obtain ⟨hcj,hci⟩ := mem_sdiff.mp hC
  obtain ⟨ha,hi⟩ := mem_col.mp hai
  have hj := (mem_col.mp haj).2
  obtain ⟨hb,bi⟩ := mem_col.mp hbi
  obtain ⟨hc,cj⟩ := mem_col.mp hcj
  have bj : j ∈ B ↔ j ∈ R := by_contradiction fun h => hbj (mem_col.mpr ⟨hb,h⟩)
  have ci : i ∈ C ↔ i ∈ R := by_contradiction fun h => hci (mem_col.mpr ⟨hc,h⟩)
  have hs : F.Shatters {i,j} := by
    apply pair_shattered
    intro U _
    by_cases h1 : i ∈ U ↔ i ∈ R
    · by_cases h2 : j ∈ U ↔ j ∈ R
      · exact ⟨R,hr,h1.symm,h2.symm⟩
      · exact ⟨C,hc,ci.trans h1.symm,same_bit cj h2⟩
    · by_cases h2 : j ∈ U ↔ j ∈ R
      · exact ⟨B,hb,same_bit bi h1,bj.trans h2.symm⟩
      · exact ⟨A,ha,same_bit hi h1,same_bit hj h2⟩
  have := hs.card_le_vcDim.trans hv
  rw [card_pair hne] at this
  omega

structure Assignment (F : Finset (Finset α)) (R Q : Finset α)
    (f : Finset α → α) : Prop where
  ac : IsAC F
  vc : F.vcDim ≤ 1
  root : R ∈ F
  supp : ∀ A ∈ F, A ⊆ Q
  index : ∀ A ∈ F.erase R, f A ∈ Q
  owns : ∀ A ∈ F.erase R, A ∈ col F R (f A)
  least : ∀ A ∈ F.erase R, ∀ i ∈ Q, A ∈ col F R i → col F R (f A) ⊆ col F R i

theorem assign [Nonempty α] (hac : IsAC F) (hv : F.vcDim ≤ 1)
    (hr : R ∈ F) (hs : ∀ A ∈ F, A ⊆ Q) : ∃ f, Assignment F R Q f := by
  classical
  have have_coord (A : Finset α) (ha : A ∈ F.erase R) :
      ∃ i ∈ Q, A ∈ col F R i ∧
        ∀ j ∈ Q, A ∈ col F R j → col F R i ⊆ col F R j := by
    obtain ⟨hn,hA⟩ := mem_erase.mp ha
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (fun hh => hn (hac _ hA _ hr hh))
    obtain ⟨hiA,hiR⟩ := mem_sdiff.mp hi
    let D := Q.filter fun j => A ∈ col F R j
    have hne : D.Nonempty := ⟨i,mem_filter.mpr ⟨hs _ hA hiA,mem_col.mpr ⟨hA,
      fun he => hiR (he.mp hiA)⟩⟩⟩
    obtain ⟨x,hx,hmin⟩ := D.exists_min_image (fun j => (col F R j).card) hne
    obtain ⟨hxq,hxa⟩ := mem_filter.mp hx
    refine ⟨x,hxq,hxa,?_⟩
    intro j hj hja
    rcases comparable hv hr hxa hja with h | h
    · exact h
    · exact (eq_of_subset_of_card_le h (hmin j (mem_filter.mpr ⟨hj,hja⟩))).symm.subset
  choose! f hf ho hl using have_coord
  exact ⟨f,hac,hv,hr,hs,hf,ho,hl⟩

variable {f : Finset α → α}

theorem Assignment.distinguish (h : Assignment F R Q f)
    (ha : A ∈ F.erase R) (hb : B ∈ F.erase R)
    (h1 : B ∈ col F R (f A)) (h2 : A ∈ col F R (f B)) : A = B := by
  have hAf := (mem_erase.mp ha).2
  have hBf := (mem_erase.mp hb).2
  apply h.ac _ hAf _ hBf
  intro i hi
  by_contra hn
  have hiq := h.supp _ hAf hi
  by_cases hir : i ∈ R
  · have hbi : B ∈ col F R i := mem_col.mpr ⟨hBf,fun he => hn (he.mpr hir)⟩
    exact (mem_col.mp (h.least B hb i hiq hbi h2)).2 (iff_of_true hi hir)
  · have hai : A ∈ col F R i := mem_col.mpr ⟨hAf,fun he => hir (he.mp hi)⟩
    exact (mem_col.mp (h.least A ha i hiq hai h1)).2 (iff_of_false hn hir)

theorem Assignment.inj (h : Assignment F R Q f) : Set.InjOn f (F.erase R) := by
  intro A ha B hb he
  exact h.distinguish ha hb (by rw [he];exact h.owns B hb) (by rw [← he];exact h.owns A ha)

end VCShadow.Columns
