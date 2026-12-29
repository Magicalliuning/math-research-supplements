import StrictLubell

/-!
# Rational dual weights on the actual d-shadow

Each face T has budget one, allocated by Lubell weights on its own link.
Equality of total expenditures in a tight family forces constant rank.
-/
namespace VCShadow.Lubell
open Finset
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {T A B : Finset α} {d : ℕ}

def link (F : Finset (Finset α)) (T : Finset α) :=
  (F.filter fun A => T ⊆ A).image fun A => A \ T

def width (F : Finset (Finset α)) (T : Finset α) := (usedPoints (link F T)).card

def ticket (F : Finset (Finset α)) (T A : Finset α) : ℚ :=
  if T ⊆ A then weight (width F T) (A \ T) else 0

def mass (d : ℕ) (F : Finset (Finset α)) (A : Finset α) : ℚ :=
  ∑ T ∈ shadow d F, ticket F T A

theorem in_link (ha : A ∈ F) (ht : T ⊆ A) : A \ T ∈ link F T :=
  mem_image_of_mem _ (mem_filter.mpr ⟨ha,ht⟩)

theorem restore (_ht : T ⊆ A) (hs : A \ T ⊆ B \ T) (hb : T ⊆ B) :
    A ⊆ B := by
  intro i hi
  by_cases h : i ∈ T
  · exact hb h
  · exact (mem_sdiff.mp (hs (mem_sdiff.mpr ⟨hi,h⟩))).1

theorem link_ac (hac : IsAC F) (T : Finset α) : IsAC (link F T) := by
  intro U hu V hv huv
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hv
  obtain ⟨ha',hta⟩ := mem_filter.mp ha
  obtain ⟨hb',htb⟩ := mem_filter.mp hb
  rw [hac A ha' B hb' (restore hta huv htb)]

theorem ticket_sum (hac : IsAC F) (T : Finset α) :
    (∑ A ∈ F, ticket F T A) = ∑ R ∈ link F T, weight (usedPoints (link F T)).card R := by
  have hi : Set.InjOn (fun A : Finset α => A \ T)
      (↑(F.filter (fun A => T ⊆ A)) : Set (Finset α)) := by
    intro A ha B hb he
    obtain ⟨ha',hta⟩ := mem_filter.mp ha
    obtain ⟨hb',htb⟩ := mem_filter.mp hb
    exact hac _ ha' _ hb' (restore hta (le_of_eq he) htb)
  unfold ticket width link
  rw [sum_image hi,sum_filter]

theorem ticket_budget (hac : IsAC F) (hl : Large d F) (ht : T ∈ shadow d F) :
    (∑ A ∈ F, ticket F T A) ≤ 1 ∧ (Mixed (link F T) → (∑ A ∈ F, ticket F T A) < 1) := by
  obtain ⟨hc,B,hb,hs⟩ := mem_shadow.mp ht
  have he : ∅ ∉ link F T := by
    intro h
    obtain ⟨A,ha,he⟩ := mem_image.mp h
    have hsub := sdiff_eq_empty_iff_subset.mp he
    have hle := (hl _ (mem_filter.mp ha).1).trans (card_le_card hsub)
    omega
  rw [ticket_sum hac]
  exact actual_bound (link_ac hac T) ⟨_,in_link hb hs⟩ he

theorem mass_sum (hac : IsAC F) (hl : Large d F) :
    (∑ A ∈ F, mass d F A) ≤ (shadow d F).card ∧
    ((∃ T ∈ shadow d F, Mixed (link F T)) → (∑ A ∈ F, mass d F A) < (shadow d F).card) := by
  unfold mass
  rw [sum_comm]
  have hsum : (∑ _T ∈ shadow d F, (1 : ℚ)) = (shadow d F).card := by simp
  refine ⟨(sum_le_sum (fun T ht => (ticket_budget hac hl ht).1)).trans hsum.le,?_⟩
  rintro ⟨T,ht,hm⟩
  exact (sum_lt_sum (fun S hs => (ticket_budget hac hl hs).1)
    ⟨T,ht,(ticket_budget hac hl ht).2 hm⟩).trans_eq hsum

theorem mixed_link (ht : Tight d F) (hm : Mixed F) :
    ∃ T ∈ shadow d F, Mixed (link F T) := by
  obtain ⟨A,ha,B,hb,hlt⟩ := hm
  let G := F.filter fun X => X.card ≤ A.card
  have hgf : G ⊆ F := filter_subset _ _
  have hproper : G ⊂ F := ⟨hgf,fun hh => hlt.not_ge (mem_filter.mp (hh hb)).2⟩
  obtain ⟨T,hT,hT'⟩ := ht.crossing hproper ⟨A,mem_filter.mpr ⟨ha,le_rfl⟩⟩
  refine ⟨T,shadow_mono hgf hT,?_⟩
  obtain ⟨_,X,hX,htx⟩ := mem_shadow.mp hT
  obtain ⟨_,Y,hY,hty⟩ := mem_shadow.mp hT'
  obtain ⟨hYF,hn⟩ := mem_sdiff.mp hY
  have h1 := (mem_filter.mp hX).2
  have h2 : A.card < Y.card := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hYF,h⟩))
  refine ⟨_,in_link (hgf hX) htx,_,in_link hYF hty,?_⟩
  rw [card_sdiff_of_subset htx,card_sdiff_of_subset hty]
  have := card_le_card htx
  omega

theorem tight_short (ht : Tight d F) (hac : IsAC F) (hl : Large d F)
    (hm : Mixed F) : ∃ A ∈ F, mass d F A < 1 := by
  have hlt := (mass_sum hac hl).2 (mixed_link ht hm)
  rw [← ht.equal] at hlt
  by_contra! hn
  have hle : (∑ _A ∈ F, (1 : ℚ)) ≤ ∑ A ∈ F, mass d F A := sum_le_sum hn
  exact hlt.not_ge (by simpa using hle)

end VCShadow.Lubell
#print axioms VCShadow.Lubell.mass_sum
#print axioms VCShadow.Lubell.tight_short
