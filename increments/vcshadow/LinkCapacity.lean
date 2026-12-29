import LinkRatio

/-! The sole overloaded link of width at most d+2 is the family of
all d+2 singletons. A mixed link of that width has strict slack. -/
namespace VCShadow.Lubell
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
   {d k n : ℕ}

def singles (F : Finset (Finset α)) := F.filter (fun A => A.card = 1)
def long (F : Finset (Finset α)) := F.filter (fun A => 1 < A.card)

def Fan (d : ℕ) (F : Finset (Finset α)) : Prop :=
  F.card = d+2 ∧ ∀ A ∈ F, A.card = 1

theorem width_split (hac : IsAC F) :
    (singles F).card + (usedPoints (long F)).card ≤ (usedPoints F).card := by
  have h0 := singletons' (F := F)
  have hd : Disjoint (usedPoints (singles F)) (usedPoints (long F)) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨A,ha,hia⟩ := Sections.mem_used.mp hi
    obtain ⟨B,hb,hib⟩ := Sections.mem_used.mp hj
    obtain ⟨hAf,hAc⟩ := mem_filter.mp ha
    obtain ⟨hBf,hBc⟩ := mem_filter.mp hb
    have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr hia)
      (by rw [card_singleton,hAc])
    have hab := hac _ hAf _ hBf (he ▸ (singleton_subset_iff.mpr hib))
    rw [hab] at hAc
    omega
  have hs : usedPoints (singles F) ∪ usedPoints (long F) ⊆ usedPoints F := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain ⟨A,ha,hia⟩ := Sections.mem_used.mp h
      exact in_used (mem_filter.mp ha).1 hia
    · obtain ⟨A,ha,hia⟩ := Sections.mem_used.mp h
      exact in_used (mem_filter.mp ha).1 hia
  have hsum := card_le_card hs
  rw [card_union_of_disjoint hd] at hsum
  exact (Nat.add_le_add_right h0 _).trans hsum
where
  singletons' {F : Finset (Finset α)} : (singles F).card ≤ (usedPoints (singles F)).card := by
    have hsub : singles F ⊆ shadow 1 (singles F) :=
      fun A ha => mem_shadow.mpr ⟨(mem_filter.mp ha).2,A,ha,Subset.rfl⟩
    rw [← Sections.singletons]
    exact card_le_card hsub

omit [DecidableEq α] in
theorem short_mass (d : ℕ) (F : Finset (Finset α)) :
    (∑ A ∈ singles F, share d A) = ((singles F).card : ℚ) / (d+1 : ℚ) := by
  have he (A : Finset α) (ha : A ∈ singles F) :
      share d A = ((d:ℚ)+1)⁻¹ := by
    unfold share
    rw [(mem_filter.mp ha).2,Nat.choose_one_right,Nat.cast_add,Nat.cast_one]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,div_eq_mul_inv]

theorem discount_le (hn : n ≤ d+2) : discount d n ≤ 1 := by
  unfold discount
  have hp : (0 : ℚ) < ((d+2).choose 2 : ℚ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ d+2 by omega)
  rw [div_le_iff₀ hp,one_mul]
  exact_mod_cast Nat.choose_le_choose 2 hn

theorem discount_strict (hk : 0 < k) (hn : 2 ≤ n) (hkn : k+n ≤ d+2) :
    (k:ℚ)/(d+1:ℚ) + discount d n < 1 := by
  rw [discount_formula hn]
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have hn' : (2:ℚ) ≤ n := by exact_mod_cast hn
  have hkn' : (k:ℚ)+n ≤ d+2 := by exact_mod_cast hkn
  have h1 := mul_le_mul_of_nonneg_right hkn' (show (0:ℚ) ≤ d+2 by positivity)
  have h2 := mul_lt_mul_of_pos_right (show (n:ℚ) < d+2 by linarith)
    (show (0:ℚ) < n-1 by linarith)
  field_simp
  nlinarith only [h1,h2]

theorem capacity (hac : IsAC F) (he : ∅ ∉ F)
    (hw : (usedPoints F).card ≤ d+2) (hn : ¬ Fan d F) :
    (∑ A ∈ F, share d A) ≤ 1 ∧ (Mixed F → (∑ A ∈ F, share d A) < 1) := by
  have hsl := (width_split hac).trans hw
  have h0 (A : Finset α) (ha : A ∈ F) : 0 < A.card :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem ha he))
  have hdis : Disjoint (singles F) (long F) :=
    disjoint_left.mpr fun _ ha hb => (mem_filter.mp hb).2.ne (mem_filter.mp ha).2.symm
  have hu : singles F ∪ long F = F := by
    ext A
    simp only [singles,long,mem_union,mem_filter]
    constructor
    · exact fun hh => hh.elim And.left And.left
    intro ha
    rcases (show 1 ≤ A.card from h0 A ha).eq_or_lt with hh | hh
    · exact Or.inl ⟨ha,hh.symm⟩
    · exact Or.inr ⟨ha,hh⟩
  by_cases hs : singles F = ∅
  · have hL : long F = F := by simpa [hs] using hu
    have hr (A : Finset α) (ha : A ∈ F) : 2 ≤ A.card :=
      (mem_filter.mp (show A ∈ long F from hL.symm ▸ ha)).2
    obtain ⟨h1,h2⟩ := share_sum hac hr hw
    exact ⟨h1.trans (discount_le hw),fun hm => (h2 hm).trans_le (discount_le hw)⟩
  have hsum := sum_union (f := share d) hdis
  rw [hu,short_mass] at hsum
  rcases (long F).eq_empty_or_nonempty with hL | ⟨A,ha⟩
  · have hh : singles F = F := by simpa [hL] using hu
    have hall (A : Finset α) (ha : A ∈ F) : A.card = 1 :=
      (mem_filter.mp (show A ∈ singles F from hh.symm ▸ ha)).2
    have hle : (singles F).card ≤ d+1 := by
      rw [hh] at hsl ⊢
      by_contra! h
      exact hn ⟨by omega,hall⟩
    constructor
    · rw [hsum,hL,sum_empty,add_zero,div_le_iff₀ (by positivity : (0:ℚ) < d+1),one_mul]
      exact_mod_cast hle
    · rintro ⟨U,hU,V,hV,hlt⟩
      rw [hall U hU,hall V hV] at hlt
      exact (lt_irrefl _ hlt).elim
  · have hr (B : Finset α) (hb : B ∈ long F) : 2 ≤ B.card := (mem_filter.mp hb).2
    have hle := (share_sum (hac.subfamily (filter_subset _ _)) hr (by omega :
      (usedPoints (long F)).card ≤ d+2)).1
    have hn' := (hr _ ha).trans (card_le_card (in_used ha))
    have hlt := discount_strict (card_pos.mpr (nonempty_iff_ne_empty.mpr hs)) hn' hsl
    have hlt' : (∑ A ∈ F, share d A) < 1 := by rw [hsum];exact (add_le_add_right hle _).trans_lt hlt
    exact ⟨hlt'.le,fun _ => hlt'⟩

end VCShadow.Lubell
#print axioms VCShadow.Lubell.capacity
