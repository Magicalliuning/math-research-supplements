import ClassPoint

/-!
# Summing cuts by original member rather than by point

A row B can receive one contribution per singleton difference point.
Different witnesses for the same ordered pair (B,x) are counted only
once. No disjointness between different point matchings is assumed.
-/
namespace VCShadow.Descent
open Finset Sections Hall
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {x : α} {A B : Finset α} {d : ℕ}

open Classical in
noncomputable def arrivals (G : Finset (Finset α)) (B : Finset α) :=
  (usedPoints G).filter fun x => ∃ A ∈ G, A \ B = {x}

theorem in_arrivals : x ∈ arrivals G B ↔ ∃ A ∈ G, A \ B = {x} := by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  rintro ⟨A,ha,he⟩
  have hx := (mem_sdiff.mp (show x ∈ A \ B by rw [he];simp)).1
  exact mem_filter.mpr ⟨in_used ha hx,A,ha,he⟩

theorem arrival_neighbors (F G : Finset (Finset α)) (x : α) :
    (G.memberSubfamily x).biUnion (extensions F x) = F.filter fun B => x ∈ arrivals G B := by
  ext B
  rw [mem_biUnion,mem_filter,in_arrivals]
  constructor
  · rintro ⟨U,hu,hb⟩
    obtain ⟨ha,_⟩ := mem_memberSubfamily.mp hu
    obtain ⟨hB,hx,hs⟩ := mem_extensions.mp hb
    refine ⟨hB,_,ha,?_⟩
    ext i
    have hi : i ∈ U → i ∈ B := fun h => hs h
    by_cases he : i = x
    · simp [he,hx]
    simp only [mem_insert,mem_sdiff,mem_singleton,he]
    tauto
  rintro ⟨hb,A,ha,he⟩
  obtain ⟨hxa,hxb⟩ := mem_sdiff.mp (show x ∈ A \ B by rw [he];simp)
  refine ⟨A.erase x,mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxa],notMem_erase _ _⟩,
    mem_extensions.mpr ⟨hb,hxb,?_⟩⟩
  intro i hi
  obtain ⟨hix,hia⟩ := mem_erase.mp hi
  by_contra hn
  exact hix (mem_singleton.mp (he.subset (mem_sdiff.mpr ⟨hia,hn⟩)))

theorem arrival_sum (hg : G ⊆ F) :
    (∑ x ∈ usedPoints F, ((G.memberSubfamily x).biUnion (extensions F x)).card) =
      ∑ B ∈ F, (arrivals G B).card := by
  simp_rw [arrival_neighbors,card_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro B _
  rw [← card_filter]
  apply congrArg card
  ext x
  rw [mem_filter]
  exact and_iff_right_of_imp fun hx => support_sub hg ((mem_filter.mp hx).1)

theorem link_diff (F G : Finset (Finset α)) (x : α) :
    F.memberSubfamily x \ G.memberSubfamily x = (F \ G).memberSubfamily x := by
  ext T
  simp only [mem_sdiff,mem_memberSubfamily]
  tauto

theorem link_sub (hg : G ⊆ F) (x : α) : G.memberSubfamily x ⊆ F.memberSubfamily x := by
  intro U hu
  obtain ⟨ha,hx⟩ := mem_memberSubfamily.mp hu
  exact mem_memberSubfamily.mpr ⟨hg ha,hx⟩

theorem combined_cost (hg : G ⊆ F) :
    (∑ x ∈ usedPoints F, costAt F x (G.memberSubfamily x)) =
      cost (F \ G) + ∑ B ∈ F, (arrivals G B).card := by
  unfold costAt capacity
  simp_rw [link_diff]
  rw [sum_add_distrib,arrival_sum hg,link_sum _ (fun _ h => in_used (mem_sdiff.mp h).1)]
  rfl

theorem Least.arrivals_bound [Fintype α] (h : Least d F) (hg : G ⊆ F) :
    (shadow d F).card*d + (usedPoints F).card ≤
      cost (F \ G) + ∑ B ∈ F, (arrivals G B).card :=
  (h.all_cost (fun x => G.memberSubfamily x) (fun x _ => link_sub hg x)).trans_eq (combined_cost hg)

end VCShadow.Descent
#print axioms VCShadow.Descent.combined_cost
#print axioms VCShadow.Descent.Least.arrivals_bound
