import SharedDrops

/-! Either a common core or a distinct omitted point for each upper member. -/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {L : Finset (Finset α)} {A B C : Finset α}

def CoPoint (L : Finset (Finset α)) (A : Finset α) (i : α) : Prop :=
  i ∉ A ∧ ∀ B ∈ L, B ≠ A → i ∈ B

theorem FixedDifferences.one (h : FixedDifferences L)
    (ha : A ∈ L) (hb : B ∈ L) {x : α} (hxa : x ∈ A) (hxb : x ∉ B)
    (hc : C ∈ L) (hcn : C ≠ B) (hxc : x ∉ C) : A \ B = {x} := by
  have hm : x ∈ A \ B := mem_sdiff.mpr ⟨hxa,hxb⟩
  refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) ?_).symm
  rw [card_singleton]
  by_contra! hgt
  exact hxc (h A ha B hb hgt C hc hcn hm)

theorem FixedDifferences.core_pair (h : FixedDifferences L)
    (ha : A ∈ L) (hb : B ∈ L) (hc : C ∈ L) {i j : α}
    (hi : B \ A = {i}) (hj : C \ A = {j}) (hne : i ≠ j) :
    B ∩ A = C ∩ A := by
  obtain ⟨hib,hia⟩ := mem_sdiff.mp (show i ∈ B \ A by rw [hi];simp)
  obtain ⟨hjc,hja⟩ := mem_sdiff.mp (show j ∈ C \ A by rw [hj];simp)
  have hic : i ∉ C := fun hh => hne (mem_singleton.mp (hj ▸ mem_sdiff.mpr ⟨hh,hia⟩))
  have hjb : j ∉ B := fun hh => hne (mem_singleton.mp (hi ▸ mem_sdiff.mpr ⟨hh,hja⟩)).symm
  have hbc := h.one hb hc hib hic ha (fun e => hja (e.symm ▸ hjc)) hia
  have hcb := h.one hc hb hjc hjb ha (fun e => hia (e.symm ▸ hib)) hja
  ext x
  have h1 := Finset.ext_iff.mp hbc x
  have h2 := Finset.ext_iff.mp hcb x
  have hi' : x = i → x ∉ A := by rintro rfl; exact hia
  have hj' : x = j → x ∉ A := by rintro rfl; exact hja
  simp only [mem_inter,mem_sdiff,mem_singleton] at h1 h2 ⊢
  tauto

theorem FixedDifferences.star_or_point (h : FixedDifferences L)
    (hac : IsAC L) (hk : 2 ≤ L.card) (ha : A ∈ L) :
    (∃ S, IsStar L S) ∨ ∃ x, CoPoint L A x := by
  classical
  by_cases hpt : ∃ x, CoPoint L A x
  · exact Or.inr hpt
  left
  have hone (D : Finset α) (hd : D ∈ L) (hn : D ≠ A) : ∃ i, D \ A = {i} := by
    obtain ⟨x,hx⟩ := sdiff_nonempty.mpr (fun hs => hn (hac D hd A ha hs))
    obtain ⟨hxd,hxa⟩ := mem_sdiff.mp hx
    have hn' : ¬ ∀ C ∈ L, C ≠ A → x ∈ C := fun hh => hpt ⟨x,hxa,hh⟩
    push Not at hn'
    obtain ⟨C,hc,hne,hxc⟩ := hn'
    exact ⟨x,h.one hd ha hxd hxa hc hne hxc⟩
  obtain ⟨B,hb⟩ := card_pos.mp (show 0 < (L.erase A).card by
    have := card_erase_add_one ha;omega)
  obtain ⟨hba,hbl⟩ := mem_erase.mp hb
  obtain ⟨i,hi⟩ := hone B hbl hba
  have hia : i ∉ A := (mem_sdiff.mp (show i ∈ B \ A by rw [hi];simp)).2
  have hn : ¬ ∀ C ∈ L, C ≠ A → i ∈ C := fun hh => hpt ⟨i,hia,hh⟩
  push Not at hn
  obtain ⟨C,hc,hca,hic⟩ := hn
  obtain ⟨j,hj⟩ := hone C hc hca
  have hij : i ≠ j := by
    rintro rfl
    exact hic (mem_sdiff.mp (show i ∈ C \ A by rw [hj];simp)).1
  have he := h.core_pair ha hbl hc hi hj hij
  have hcb : C ≠ B := by
    rintro rfl
    exact hic (mem_sdiff.mp (show i ∈ C \ A by rw [hi];simp)).1
  have all (D : Finset α) (hd : D ∈ L) (hn : D ≠ A) : D ∩ A = B ∩ A := by
    obtain ⟨k,hk⟩ := hone D hd hn
    by_cases he' : k = i
    · subst k
      exact (h.core_pair ha hd hc hk hj hij).trans he.symm
    · exact h.core_pair ha hd hbl hk hi he'
  refine ⟨B ∩ A,?_⟩
  intro D hd
  by_cases hn : D = A
  · subst D
    refine ⟨inter_subset_right,?_⟩
    obtain ⟨x,hx⟩ := sdiff_nonempty.mpr (fun hs => hba (hac _ ha _ hbl hs).symm)
    obtain ⟨hxa,hxb⟩ := mem_sdiff.mp hx
    have hxc : x ∉ C := fun hx' => hxb (mem_inter.mp
      (show x ∈ B ∩ A from he.symm ▸ mem_inter.mpr ⟨hx',hxa⟩)).1
    have hone' := h.one ha hbl hxa hxb hc hcb hxc
    have hdif : A \ (B ∩ A) = A \ B := by ext k; simp only [mem_sdiff,mem_inter]; tauto
    rw [hdif,hone',card_singleton]
  · obtain ⟨k,hk⟩ := hone D hd hn
    rw [← all D hd hn]
    have hdif : D \ (D ∩ A) = D \ A := by ext z; simp only [mem_sdiff,mem_inter]; tauto
    exact ⟨inter_subset_left,by rw [hdif,hk,card_singleton]⟩

end VCShadow
#print axioms VCShadow.FixedDifferences.star_or_point
