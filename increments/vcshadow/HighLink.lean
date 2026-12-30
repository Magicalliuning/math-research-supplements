import HighPairs
import DoubleOmission

/-!
# Shattered triples in a link that are also covered away from the point

In a tight family, for every used point these triples avoid each
individually prescribed point. The opposite section cannot shatter
any of them.
-/
namespace VCShadow.High
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {x y : α} {S : Finset α}

theorem link_three_large (hl : Large 3 F) (x : α) : Large 2 (F.memberSubfamily x) := by
  intro A ha
  obtain ⟨hA,hn⟩ := mem_memberSubfamily.mp ha
  have := hl _ hA
  rw [card_insert_of_notMem hn] at this
  omega

theorem link_high (hv : F.vcDim ≤ 3) (x : α) :
    high 2 (F.memberSubfamily x) ⊆ shadow 3 (project x F) := by
  have hsub : F.memberSubfamily x ⊆ project x F := fun _ ha =>
    mem_project.mpr ⟨(mem_memberSubfamily.mp ha).2,Or.inr (mem_memberSubfamily.mp ha).1⟩
  intro T ht
  obtain ⟨hs,hc⟩ := mem_high.mp (high_mono hsub ht)
  have := hs.card_le_vcDim.trans (project_vc hv x)
  exact mem_shadow.mpr ⟨by omega,hs.exists_superset⟩

theorem opposite (hv : F.vcDim ≤ 3) (hs : S ∈ high 2 (F.memberSubfamily x)) :
    ¬ (F.nonMemberSubfamily x).Shatters S := by
  intro hN
  obtain ⟨hL,hc⟩ := mem_high.mp hs
  obtain ⟨B,hb,hsb⟩ := hL.exists_superset
  have hx : x ∉ S := fun he => (mem_memberSubfamily.mp hb).2 (hsb he)
  have hsh : F.Shatters (insert x S) := by
    intro T ht
    by_cases hxt : x ∈ T
    · obtain ⟨A,ha,he⟩ := hL (subset_insert_iff.mp ht)
      exact ⟨_,(mem_memberSubfamily.mp ha).1,by rw [← insert_inter_distrib,he,insert_erase hxt]⟩
    obtain ⟨A,ha,he⟩ := hN (subset_insert_iff.mp ht)
    obtain ⟨hf,hn⟩ := mem_nonMemberSubfamily.mp ha
    exact ⟨A,hf,by rw [insert_inter_of_notMem hn,he,erase_eq_self.mpr hxt]⟩
  have := hsh.card_le_vcDim.trans hv
  rw [card_insert_of_notMem hx] at this
  omega

theorem corrected_any (hac : IsAC F) (hl : Large 2 F) (y : α) :
    F.card ≤ (shadow 2 F).card + ((high 2 F).nonMemberSubfamily y).card := by
  by_cases hy : y ∈ usedPoints F
  · exact avoid_subfamily (by decide) hac hl hy
  have hs : high 2 F ⊆ (high 2 F).nonMemberSubfamily y := by
    intro T ht
    obtain ⟨A,ha,hta⟩ := (mem_high.mp ht).1.exists_superset
    exact mem_nonMemberSubfamily.mpr ⟨ht,fun hh => hy (in_used ha (hta hh))⟩
  exact (corrected (by decide) hac hl).trans (Nat.add_le_add_left (card_le_card hs) _)

def collisions (F : Finset (Finset α)) (x y : α) :=
  (high 2 (F.memberSubfamily x)).nonMemberSubfamily y ∩ shadow 3 (F.nonMemberSubfamily x)

theorem collision_budget (hac : IsAC F) (hl : Large 3 F)
    (hv : F.vcDim ≤ 3) (x y : α) :
    F.card + (shadow 3 (F.nonMemberSubfamily x)).card ≤
      (shadow 3 F).card + (F.nonMemberSubfamily x).card + (collisions F x y).card := by
  let C := (high 2 (F.memberSubfamily x)).nonMemberSubfamily y
  let N := F.nonMemberSubfamily x
  have hh := corrected_any (link_ac hac x) (link_three_large hl x) y
  have hsub : C ∪ shadow 3 N ⊆ shadow 3 (project x F) := union_subset
    ((omit_sub _ _).trans (link_high hv x)) (shadow_mono (omit_project F x))
  have he := card_union_add_card_inter C (shadow 3 N)
  have := card_le_card hsub
  have hc := split_shadow F 2 x
  rw [show 2+1 = 3 by rfl] at hc
  have := card_memberSubfamily_add_card_nonMemberSubfamily x F
  unfold collisions
  unfold C N at *
  omega

theorem tight_omits (ht : Tight 3 F) (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (x : α) : (F.nonMemberSubfamily x).Nonempty := by
  by_contra hn
  have he := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
  have := ht.equal
  have := card_memberSubfamily_add_card_nonMemberSubfamily x F
  have hc := split_shadow F 2 x
  rw [show 2+1 = 3 by rfl] at hc
  have hh := card_le_card (link_high hv x)
  have hla := link_ac hac x
  have hll := link_three_large hl x
  rcases (high 2 (F.memberSubfamily x)).eq_empty_or_nonempty with hm | hm
  · have h1 := corrected (by decide : 2 ≤ 2) hla hll
    rw [hm,card_empty] at h1
    obtain ⟨A,ha⟩ := ht.nonempty
    have hc := hl _ ha
    obtain ⟨S,hs,hsc⟩ := exists_subset_card_eq (show 3 ≤ (A.erase x).card by
      rw [card_erase_eq_ite];split <;> omega)
    have := card_pos.mpr (show (shadow 3 (project x F)).Nonempty from
      ⟨S,mem_shadow.mpr ⟨hsc,A.erase x,mem_image_of_mem _ ha,hs⟩⟩)
    omega
  have := strict_high (by decide : 2 ≤ 2) hla hll hm
  omega

theorem tight_link_triple (ht : Tight 3 F) (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (hx : x ∈ usedPoints F) (y : α) :
    ∃ T ∈ shadow 3 (F.nonMemberSubfamily x), y ∉ T ∧
      (F.memberSubfamily x).Shatters T ∧ ¬ (F.nonMemberSubfamily x).Shatters T := by
  have hp : F.nonMemberSubfamily x ⊂ F := by
    obtain ⟨A,ha,hxa⟩ := mem_used.mp hx
    exact ⟨omit_sub _ _,fun hh => (mem_nonMemberSubfamily.mp (hh ha)).2 hxa⟩
  have := ht.strict _ hp (tight_omits ht hac hv hl x)
  have := ht.equal
  have := collision_budget hac hl hv x y
  obtain ⟨T,ht'⟩ := card_pos.mp (show 0 < (collisions F x y).card by omega)
  obtain ⟨h1,h2⟩ := mem_inter.mp ht'
  obtain ⟨hh,hy⟩ := mem_nonMemberSubfamily.mp h1
  exact ⟨T,h2,hy,(mem_high.mp hh).1,opposite hv hh⟩

end VCShadow.High
#print axioms VCShadow.High.collision_budget
#print axioms VCShadow.High.tight_link_triple
