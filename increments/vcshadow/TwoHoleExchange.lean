import NoShortExchange
import CutBudget

/-!
# A missing exchange between ordinary third points

At a two-hole pair in a minimal tight failure, the exchange family
has pair-shadow gap exactly two. It misses an edge even among the
ordinary third points of the original pair.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {x y z w : α}

omit [Fintype α] in
theorem thirds_symm (F : Finset (Finset α)) (x y : α) : thirds F x y = thirds F y x := by
  ext i
  rw [mem_thirds,mem_thirds]
  grind

omit [Fintype α] in
theorem TwoHole.reverse (h : TwoHole F x y) : TwoHole F y x := by
  have heq : missingLink F y x = missingLink F x y := by
    ext i
    rw [in_missing,in_missing]
    exact ⟨fun ⟨hi,hiy,hix,hn⟩ => ⟨hi,hix,hiy,hn.swap⟩,
      fun ⟨hi,hix,hiy,hn⟩ => ⟨hi,hiy,hix,hn.swap⟩⟩
  exact ⟨h.fails,h.tight,h.right,h.left,h.ne.symm,heq ▸ h.misses⟩

omit [Fintype α] in
theorem twins_commute (hac : IsAC F) (x y : α) : twins x y F = twins y x F := by
  ext T
  rw [twins_iff hac,twins_iff hac,ne_comm (a := x)]
  tauto

theorem TwoHole.avoids_left (h : TwoHole F x y)
    (hcl : (thirds F x y).powersetCard 2 ⊆ twins x y (shadow 3 F))
    (hz : z ∈ missingLink F x y) : x ∉ nbr z F := by
  obtain ⟨_,hzx,hzy,hh⟩ := in_missing.mp hz
  rintro hx
  obtain ⟨_,A,ha,hzA,hxA⟩ := mem_nbr.mp hx
  have hny : y ∉ A := fun hy => hh ⟨A,ha,hxA,hy,hzA⟩
  have hnsub : ¬ A ⊆ insert x (missingLink F x y) := by
    intro hs
    have := (h.fails.large A ha).trans ((card_le_card hs).trans (card_insert_le _ _))
    have := h.misses
    omega
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr hnsub
  obtain ⟨hiA,hi'⟩ := mem_sdiff.mp hi
  have hix : i ≠ x := fun e => hi' (mem_insert.mpr (Or.inl e))
  have hiy : i ≠ y := fun e => hny (e ▸ hiA)
  have hiW : i ∈ thirds F x y := mem_sdiff.mpr ⟨pair_rest_iff.mpr
    ⟨in_used ha hiA,hix,hiy⟩,fun hm => hi' (mem_insert_of_mem hm)⟩
  have hiZ : z ≠ i := fun e => hi' (mem_insert_of_mem (e ▸ hz))
  have hfull : thirds F x i = insert y ((thirds F x y).erase i) := by
    apply h.full_through_left hiW
    intro j hj hji
    have hK := hcl (mem_powersetCard.mpr ⟨insert_subset_iff.mpr
      ⟨hiW,singleton_subset_iff.mpr hj⟩,card_pair hji.symm⟩)
    exact ((swap_pair_iff h.ne hix hiy (mem_thirds.mp hj).1 (mem_thirds.mp hj).2.1 hji.symm).mp hK).1
  have hz' : z ∈ thirds F x i := mem_thirds.mpr ⟨hzx,hiZ,A,ha,hxA,hiA,hzA⟩
  rw [hfull] at hz'
  exact (mem_sdiff.mp (mem_erase.mp ((mem_insert.mp hz').resolve_left hzy)).2).2 hz

theorem TwoHole.external_member (h : TwoHole F x y)
    (hcl : (thirds F x y).powersetCard 2 ⊆ twins x y (shadow 3 F))
    (hz : z ∈ missingLink F x y) :
    IsAC ((cut x y F).memberSubfamily z) ∧ Large 2 ((cut x y F).memberSubfamily z) := by
  obtain ⟨_,hzx,hzy,_⟩ := in_missing.mp hz
  have hrev : z ∈ missingLink F y x := by
    obtain ⟨h1,h2,h3,h4⟩ := in_missing.mp hz
    exact in_missing.mpr ⟨h1,h3,h2,h4.swap⟩
  have hcl' : (thirds F y x).powersetCard 2 ⊆ twins y x (shadow 3 F) := by
    rw [thirds_symm F y x,twins_commute (shadow_ac 3 F) y x]
    exact hcl
  rw [two_missed_link hzx hzy (h.avoids_left hcl hz) (h.reverse.avoids_left hcl' hrev)]
  refine ⟨link_ac h.fails.ac z,?_⟩
  intro A ha
  obtain ⟨hA,hn⟩ := mem_memberSubfamily.mp ha
  have := h.fails.large _ hA
  rw [card_insert_of_notMem hn] at this
  omega

theorem TwoHole.missing_exchange (h : TwoHole F x y) :
    ∃ i ∈ thirds F x y, ∃ j ∈ thirds F x y, i ≠ j ∧
      ({i,j} : Finset α) ∉ shadow 2 (twins x y F) := by
  by_contra! hn
  obtain ⟨_,_,he,hcard⟩ := h.exact_gap
  have hcl : (thirds F x y).powersetCard 2 ⊆ twins x y (shadow 3 F) := by
    rw [← he]
    intro E hE
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hE
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
    exact hn i (hs (mem_insert_self _ _)) j (hs (mem_insert_of_mem (mem_singleton_self _))) hij
  obtain ⟨a,b,hab,hZ⟩ := card_eq_two.mp h.misses
  obtain ⟨haa,hla⟩ := h.external_member hcl
    (show a ∈ missingLink F x y by rw [hZ];simp)
  obtain ⟨hbb,hlb⟩ := h.external_member hcl
    (show b ∈ missingLink F x y by rw [hZ];simp)
  have hsub : usedPoints (cut a b (cut x y F)) ⊆ thirds F x y := by
    rw [cut,project_support,project_support,cut,project_support,project_support]
    intro i hi
    obtain ⟨hib,hi⟩ := mem_erase.mp hi
    obtain ⟨hia,hi⟩ := mem_erase.mp hi
    exact mem_sdiff.mpr ⟨hi,by rw [hZ];simp [hia,hib]⟩
  have hle := triple_budget_after_two (P := cut x y F) hab (project_vc (project_vc h.fails.vc x) y)
    haa hla hbb hlb hsub (fun _ hi => third_in_projection h.ne hi)
    (hcl.trans (exchange_in_projection (shadow_ac 3 F))) (fun _ ht => projected_face ht)
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.TwoHole.missing_exchange
