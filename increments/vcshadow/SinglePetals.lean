import PrivateColumns

/-!
# Single-point sunflower or single omitted points from a small support slack

The parameter here is support size minus family size, not the uniform
rank. The given VC-one antichain need not be uniform.
-/
namespace VCShadow.Columns
open Finset
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
  {A B R Q : Finset α} {f : Finset α → α} {s : ℕ}

def SinglePetals (G : Finset (Finset α)) : Prop :=
  (∃ S, IsStar G S) ∨ (∃ S, ∀ A ∈ G, A ⊆ S ∧ (S \ A).card = 1)

def Clique (G : Finset (Finset α)) : Prop :=
  ∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A \ B).card = 1

theorem Clique.petals (h : Clique G) (hac : IsAC G) (hc : 2 ≤ G.card) :
    SinglePetals G := by
  have hf : FixedDifferences G := by
    intro A ha B hb hle
    by_cases he : A = B
    · simp [he] at hle
    · rw [h A ha B hb he] at hle
      omega
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < G.card by omega)
  rcases hf.star_or_point hac hc ha with hstar | ⟨x,hx,hh⟩
  · exact Or.inl hstar
  right
  refine ⟨insert x A,?_⟩
  intro B hb
  by_cases he : B = A
  · subst B
    exact ⟨subset_insert _ _,by rw [card_sdiff_of_subset (subset_insert _ _),
      card_insert_of_notMem hx];omega⟩
  have h1 := h B hb A ha he
  have h2 := h A ha B hb (Ne.symm he)
  have hba : B \ A = {x} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hh _ hb he,hx⟩))
      (by rw [h1,card_singleton])).symm
  have hs : B ⊆ insert x A := by
    intro i hi
    by_cases ha' : i ∈ A
    · exact mem_insert_of_mem ha'
    exact mem_insert.mpr (Or.inl (mem_singleton.mp (hba ▸ mem_sdiff.mpr ⟨hi,ha'⟩)))
  refine ⟨hs,?_⟩
  have h3 := card_sdiff_add_card_inter A B
  have h4 := card_sdiff_add_card_inter B A
  rw [inter_comm] at h4
  rw [card_sdiff_of_subset hs,card_insert_of_notMem hx]
  omega

theorem trace_count (hv : F.vcDim ≤ 1) (Q : Finset α) :
    (F.image fun A => A ∩ Q).card ≤ 1 + Q.card := by
  let L := F.image fun A => A ∩ Q
  have hs : usedPoints L ⊆ Q := by
    intro i hi
    obtain ⟨T,ht,hiT⟩ := Sections.mem_used.mp hi
    obtain ⟨A,_,rfl⟩ := mem_image.mp ht
    exact (mem_inter.mp hiT).2
  have ht : L.vcDim ≤ 1 := by
    refine vc_iff.mpr ?_
    intro S hsh
    obtain ⟨A,ha,hsa⟩ := hsh.exists_superset
    have hsq := hsa.trans ((show A ⊆ usedPoints L from in_used ha).trans hs)
    apply vc_iff.mp hv
    intro P hp
    obtain ⟨T,ht,he⟩ := hsh hp
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ht
    refine ⟨B,hb,?_⟩
    rwa [inter_comm B Q,← inter_assoc,inter_eq_left.mpr hsq] at he
  exact (Sections.singleton_bound ht).trans (Nat.add_le_add_left (card_le_card hs) _)

def leftover (F : Finset (Finset α)) (R Q : Finset α) (f : Finset α → α) :=
  Q \ (Leaves F R f).image f

theorem Assignment.small_rest (h : Assignment F R Q f) :
    (leftover F R Q f).card + (Leaves F R f).card = Q.card := by
  have hs : Leaves F R f ⊆ F.erase R := filter_subset _ _
  have hi : (Leaves F R f).image f ⊆ Q := by
    intro i hi
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    exact h.index A (hs ha)
  have he := card_sdiff_add_card_eq_card hi
  rw [card_image_of_injOn (h.inj.mono (show (Leaves F R f : Set (Finset α)) ⊆
    (F.erase R : Set (Finset α)) from fun _ ht => hs ht))] at he
  exact he

theorem Assignment.near (h : Assignment F R Q f) (ha : A ∈ Leaves F R f)
    (hb : B ∈ Leaves F R f)
    (he : A ∩ leftover F R Q f = B ∩ leftover F R Q f) :
    A \ B ⊆ ({f A,f B} : Finset α) := by
  have hAf := (mem_erase.mp (mem_filter.mp ha).1).2
  have hBf := (mem_erase.mp (mem_filter.mp hb).1).2
  intro i hi
  obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
  have him : i ∈ (Leaves F R f).image f := by
    by_contra hn
    have hL : i ∈ leftover F R Q f := mem_sdiff.mpr ⟨h.supp _ hAf hia,hn⟩
    exact hib (mem_inter.mp (show i ∈ B ∩ leftover F R Q f from he ▸ mem_inter.mpr ⟨hia,hL⟩)).1
  obtain ⟨C,hc,rfl⟩ := mem_image.mp him
  have hfc := (mem_filter.mp hc).2
  by_cases hr : f C ∈ R
  · have hbc : B ∈ col F R (f C) := mem_col.mpr ⟨hBf,fun h => hib (h.mpr hr)⟩
    have he' : B = C := mem_singleton.mp (hfc ▸ hbc)
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg f he'.symm)))
  · have hac : A ∈ col F R (f C) := mem_col.mpr ⟨hAf,fun h => hr (h.mp hia)⟩
    have he' : A = C := mem_singleton.mp (hfc ▸ hac)
    exact mem_insert.mpr (Or.inl (congrArg f he'.symm))

theorem Assignment.one_step (h : Assignment F R Q f) (ha : A ∈ Leaves F R f)
    (hb : B ∈ Leaves F R f) (hne : A ≠ B)
    (he : A ∩ leftover F R Q f = B ∩ leftover F R Q f) :
    (A \ B).card = 1 := by
  have hAf := (mem_erase.mp (mem_filter.mp ha).1).2
  have hBf := (mem_erase.mp (mem_filter.mp hb).1).2
  have h1 := card_pos.mpr (sdiff_nonempty.mpr (fun hh => hne (h.ac A hAf B hBf hh)))
  have h2 := card_pos.mpr (sdiff_nonempty.mpr (fun hh => hne (h.ac B hBf A hAf hh).symm))
  have hs := union_subset (h.near ha hb he) (show B \ A ⊆ ({f A,f B} : Finset α) by
    rw [pair_comm];exact h.near hb ha he.symm)
  have hd : Disjoint (A \ B) (B \ A) := disjoint_left.mpr
    fun _ ha' hb' => (mem_sdiff.mp ha').2 (mem_sdiff.mp hb').1
  have := (card_le_card hs).trans card_le_two
  rw [card_union_of_disjoint hd] at this
  omega

end VCShadow.Columns
