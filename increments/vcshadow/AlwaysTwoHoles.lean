import TwoHoleRank
import AllGapOne

/-!
# No pair with a single missing third point in a tight failure

The support size is unrestricted. The general implication for
an arbitrary failure passes to a tight subfamily.
-/
namespace VCShadow.Sections
open Finset Lubell
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)} {x y : α}

theorem tight_all_pairs_miss_two (ht : Tight 3 F) (h : Failure3 F)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y) :
    2 ≤ (missingLink F x y).card := by
  obtain ⟨a,ha,hax,hay,hh⟩ := all_pairs_miss h.nonempty h.ac h.vc h.large
    h.bad h.not_layer x hx y hy hxy
  have hpos : 0 < (missingLink F x y).card :=
    card_pos.mpr ⟨a,in_missing.mpr ⟨ha,hax,hay,hh⟩⟩
  by_contra! hlt
  obtain ⟨z,hu⟩ := card_eq_one.mp (show (missingLink F x y).card = 1 by omega)
  have hne : (twins x y F).Nonempty := by
    have hge := tight_one_hole_twins_ge_eight ht h hx hy hxy hu
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (usedPoints (twins x y F)).card by omega)
    obtain ⟨A,ha',_⟩ := mem_used.mp hi
    exact ⟨A,ha'⟩
  have htwin : (shadow 2 (twins x y F)).card ≤ (twins x y F).card+1 := by
    refine (card_le_card (shadow_twins (k := 2) h.ac x y)).trans ?_
    change (twins x y (shadow 3 F)).card ≤ (twins x y F).card+1
    have := cut_identity h.ac x y
    have := cut_identity (shadow_ac 3 F) x y
    have := h.bad
    have := single_allowance hxy hu
    have := strict_allowance (by decide : 3 ≤ 3) h.ac h.vc h.large hne
    omega
  have hcls := all_gap_one_classify hne (twins_ac h.ac x y)
    (double_vc (project_vc h.vc x) y) (twins_rank h.ac h.large x y) htwin
  have hno := tight_one_hole_no_layer ht h hx hy hxy hu
  exact hcls.elim hno.1 hno.2

theorem tight_three_max_size (ht : Tight 3 F) (h : Failure3 F)
    {B : Finset α} (hb : B ∈ F) : B.card+4 ≤ (usedPoints F).card := by
  have hc := (shadow_ge_two (by decide : 1 ≤ 3) h.nonempty h.large).trans h.bad
  refine tight_gap_max_size_two (by decide : 2 ≤ 3) ht hc h.ac h.large ?_ hb
  intro S hS hsc
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
  have hmiss := tight_all_pairs_miss_two ht h (hS (mem_insert_self _ _))
    (hS (mem_insert_of_mem (mem_singleton_self _))) hxy
  refine hmiss.trans (card_le_card ?_)
  intro i hi
  obtain ⟨hiU,hix,hiy,hh⟩ := in_missing.mp hi
  refine mem_filter.mpr ⟨hiU,by simp [hix,hiy],?_⟩
  rw [insert_comm i x,Finset.pair_comm i y]
  exact (hole_iff hxy hix hiy).mp hh

theorem Failure3.reduced_two_holes (h : Failure3 F) :
    ∃ G ⊆ F, Tight 3 G ∧ Failure3 G ∧ 10 ≤ (usedPoints G).card ∧
      (∀ x ∈ usedPoints G, ∀ y ∈ usedPoints G, x ≠ y → 2 ≤ (missingLink G x y).card) ∧
      (∀ B ∈ G, B.card+4 ≤ (usedPoints G).card) := by
  obtain ⟨G,hg,ht⟩ := exists_tight (by decide : 1 ≤ 3) h.nonempty h.large h.bad
  have hnl : ¬ Layer 3 G := by
    rintro ⟨r,Q,hr,hq,he⟩
    exact h.not_layer ⟨r,Q,hr,hq,eq_of_layer_subset h.ac h.vc hr hq (he ▸ hg)⟩
  have hG : Failure3 G := ⟨ht.nonempty,h.ac.subfamily hg,subfamily_vc h.vc hg,
    h.large.subfamily hg,ht.equal.ge,hnl⟩
  exact ⟨G,hg,ht,hG,hG.support_ge_ten,fun _ hx _ hy => tight_all_pairs_miss_two ht hG hx hy,
    fun _ hb => tight_three_max_size ht hG hb⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.tight_all_pairs_miss_two
#print axioms VCShadow.Sections.tight_three_max_size
#print axioms VCShadow.Sections.Failure3.reduced_two_holes
