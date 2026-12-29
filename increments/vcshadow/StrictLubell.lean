import FiniteThree
import Mathlib.Combinatorics.SetFamily.AhlswedeZhang

/-!
# Strictness for nonuniform links using the Ahlswede–Zhang identity
See Ahlswede and Zhang, Adv. Math. 80 (1990), 137–151,
https://doi.org/10.1016/0001-8708(90)90023-G.
-/
namespace VCShadow.Lubell
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {B : Finset α}

def Mixed (F : Finset (Finset α)) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, A.card < B.card

theorem witness (hac : IsAC F) (hm : Mixed F) :
    ∃ U : Finset α, U ∉ F ∧ U.Nonempty ∧
      (∃ A ∈ F, A ⊆ U) ∧ ∃ i, ∀ B ∈ F, B ⊆ U → i ∈ B := by
  classical
  obtain ⟨L,hl,B,hb,hlb⟩ := hm
  obtain ⟨R,hr,hmin⟩ := F.exists_min_image card ⟨L,hl⟩
  let M := F.filter fun A => A.card = R.card
  obtain ⟨A,ha,hmax⟩ := M.exists_max_image (fun C => (C ∩ B).card)
    ⟨R,mem_filter.mpr ⟨hr,rfl⟩⟩
  obtain ⟨haf,har⟩ := mem_filter.mp ha
  have hab : A.card < B.card := by have := hmin L hl;omega
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr (show ¬ B ⊆ A from fun hh => hab.not_ge (card_le_card hh))
  obtain ⟨hxb,hxa⟩ := mem_sdiff.mp hx
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬ A ⊆ B from fun hh =>
    hab.ne (congrArg card (hac _ haf _ hb hh)))
  obtain ⟨hia,hib⟩ := mem_sdiff.mp hi
  let U := insert x A
  have hu : U ∉ F := fun h => hxa ((hac A haf U h (subset_insert _ _)).symm ▸ mem_insert_self _ _)
  refine ⟨U,hu,⟨x,mem_insert_self _ _⟩,⟨A,haf,subset_insert _ _⟩,i,?_⟩
  intro C hc hcu
  by_contra hni
  have hsub := subset_erase.mpr ⟨hcu,hni⟩
  have hcard : (U.erase i).card = R.card := by
    rw [card_erase_of_mem (mem_insert_of_mem hia : i ∈ insert x A),
      card_insert_of_notMem hxa,har];omega
  have he := eq_of_subset_of_card_le hsub (hcard.le.trans (hmin C hc))
  have hlt : A ∩ B ⊂ C ∩ B := by
    rw [he]
    refine ⟨subset_inter (subset_erase.mpr ⟨inter_subset_left.trans (subset_insert _ _),
      fun h' => hib (mem_inter.mp h').2⟩) inter_subset_right,?_⟩
    have hxi : x ≠ i := fun e => hxa (e.symm ▸ hia)
    exact fun hh => hxa (mem_inter.mp (hh (mem_inter.mpr
      ⟨mem_erase.mpr ⟨hxi,mem_insert_self _ _⟩,hxb⟩))).1
  exact (card_lt_card hlt).not_ge (hmax C (mem_filter.mpr ⟨hc,(congrArg card he).trans hcard⟩))

def weight (n : ℕ) (A : Finset α) : ℚ := (n.choose A.card : ℚ)⁻¹

section
variable [Fintype α]

theorem ambient_bound (hac : IsAC F) (hn : F.Nonempty) (he : ∅ ∉ F) :
    (∑ A ∈ F, weight (Fintype.card α) A) ≤ 1 ∧
      (Mixed F → (∑ A ∈ F, weight (Fintype.card α) A) < 1) := by
  classical
  obtain ⟨A,ha⟩ := hn
  obtain ⟨x,_⟩ := nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem ha he)
  let _inst : Nonempty α := ⟨x⟩
  have hac' : IsAntichain (· ⊆ ·) (F : Set (Finset α)) :=
    fun B hb C hc hne hs => hne (hac B hb C hc hs)
  have hid := AhlswedeZhang.infSum_eq_one (show F.Nonempty from ⟨A,ha⟩) he
  let val := fun S => ((truncatedInf F S).card : ℚ) /
    ((S.card : ℚ) * ((Fintype.card α).choose S.card : ℚ))
  have hsum : (∑ B ∈ F, weight (Fintype.card α) B) = ∑ B ∈ F, val B := by
    refine sum_congr rfl ?_
    intro B hb
    unfold weight val
    rw [truncatedInf_of_isAntichain hac' hb,div_mul_cancel_left₀]
    have : 0 < B.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem hb he))
    positivity
  have hpos (S : Finset α) : 0 ≤ val S := by unfold val;positivity
  change (∑ S, val S) = 1 at hid
  rw [hsum,← hid]
  refine ⟨sum_le_univ_sum_of_nonneg (fun S => hpos S),?_⟩
  intro hm
  obtain ⟨U,hu,hune,⟨B,hb,hbu⟩,i,hi⟩ := witness hac hm
  have haU : U ∈ upperClosure (F : Set (Finset α)) := ⟨B,hb,hbu⟩
  have hmem : ({i} : Finset α) ≤ truncatedInf F U := by
    rw [truncatedInf_of_mem haU,le_inf'_iff]
    intro C hc
    exact singleton_subset_iff.mpr (hi C (mem_filter.mp hc).1 (mem_filter.mp hc).2)
  have h1 : 0 < (truncatedInf F U).card := card_pos.mpr ⟨i,singleton_subset_iff.mp hmem⟩
  have h2 := card_pos.mpr hune
  have h3 := Nat.choose_pos (card_le_univ U)
  have hp : 0 < val U := by unfold val; positivity
  have hle : ∑ S ∈ insert U F, val S ≤ ∑ S, val S :=
    sum_le_univ_sum_of_nonneg (fun S => hpos S)
  rw [sum_insert hu] at hle
  exact (lt_add_of_pos_left _ hp).trans_le hle

end

theorem actual_bound (hac : IsAC F) (hn : F.Nonempty) (he : ∅ ∉ F) :
    (∑ A ∈ F, weight (usedPoints F).card A) ≤ 1 ∧
      (Mixed F → (∑ A ∈ F, weight (usedPoints F).card A) < 1) := by
  classical
  obtain ⟨G,f,hfg,_⟩ := Sections.full_representative F
  have ha : IsAC G := by
    intro A ha B hb hs
    have hA := Sections.relabel_mem (f := f) ha
    have hB := Sections.relabel_mem (f := f) hb
    rw [hfg] at hA hB
    exact map_injective f (hac _ hA _ hB (map_subset_map.mpr hs))
  have hg : G.Nonempty := by
    obtain ⟨A,hA⟩ := hn
    rw [← hfg] at hA
    obtain ⟨B,hb,_⟩ := mem_image.mp hA
    exact ⟨B,hb⟩
  have hge : ∅ ∉ G := by
    intro h
    have hh := Sections.relabel_mem (f := f) h
    rw [hfg,map_empty] at hh
    exact he hh
  have hmix : Mixed F → Mixed G := by
    rintro ⟨A,hA,B,hB,hl⟩
    rw [← hfg] at hA hB
    obtain ⟨A',ha',rfl⟩ := mem_image.mp hA
    obtain ⟨B',hb',rfl⟩ := mem_image.mp hB
    exact ⟨A',ha',B',hb',by simpa using hl⟩
  have heq : (∑ A ∈ F, weight (usedPoints F).card A) =
      ∑ B ∈ G, weight (Fintype.card (Fin (usedPoints F).card)) B := by
    conv_lhs => arg 1; rw [← hfg]
    unfold Sections.relabel
    rw [sum_image (map_injective f).injOn]
    simp [weight]
  rw [heq]
  obtain ⟨hle,hlt⟩ := ambient_bound ha hg hge
  exact ⟨hle,fun h => hlt (hmix h)⟩

end VCShadow.Lubell
