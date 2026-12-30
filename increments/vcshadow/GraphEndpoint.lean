import LinkBudget
import GraphDeficit

/-!
# Endpoint bounds for nonedges with graph links

Combining `LinkBudget.nonedge_shattered_deficit` with
`GraphDeficit.near_graph_link_deficit` (and its odd sharpening) yields a
universal upper bound on the opposite endpoint's degree whenever one endpoint
of a nonedge has a dense graph link and neither endpoint is deletable.
-/
namespace VCShadow.Sections
open Finset

theorem nonedge_graph_endpoint_bound {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {u v : α}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1)
    (hu : u ∈ usedPoints F) (hv' : v ∈ usedPoints F)
    (hne : u ≠ v) (hn : v ∉ nbr u F)
    (hgraph : ∀ e ∈ F.memberSubfamily u, e.card = 2)
    (hAu : (nbr u F).card + 1 ≤ (F.memberSubfamily u).card)
    (hBv : (nbr v F).card + 1 ≤ (F.memberSubfamily v).card) :
    (nbr v F).card + 4 ≤ (usedPoints F).card ∧
    (Odd (nbr u F).card → (nbr v F).card + 5 ≤ (usedPoints F).card) := by
  let W := ((usedPoints F).erase u).erase v
  let A := F.memberSubfamily u
  have hW : W.card + 2 = (usedPoints F).card := by
    have h1 := card_erase_add_one hu
    have h2 := card_erase_add_one (mem_erase.mpr ⟨hne.symm, hv'⟩)
    change W.card + 1 = ((usedPoints F).erase u).card at h2
    omega
  have hA_sub : A ⊆ (nbr u F).powersetCard 2 := fun e he =>
    mem_powersetCard.mpr ⟨(in_used he).trans (link_support F u).subset, hgraph e he⟩
  have hnu4 : 4 ≤ (nbr u F).card := by
    have hch : (nbr u F).card + 1 ≤ (nbr u F).card.choose 2 :=
      hAu.trans ((card_le_card hA_sub).trans_eq (card_powersetCard _ _))
    have hno : ∀ r, r ≤ 3 → ¬ r + 1 ≤ r.choose 2 := by intro r hr; interval_cases r <;> decide
    by_contra! hlt
    exact hno _ (by omega) hch
  have hbud : (shatteredPairs A).card + (nbr u F).card + (nbr v F).card ≤ A.card + W.card + 1 := by
    rcases nonedge_shattered_deficit hac hv hl hgap hne hn with hdel | ⟨_, hsh⟩
    · omega
    · exact hsh
  refine ⟨?_, fun hodd => ?_⟩
  · have hdef := near_graph_link_deficit hac hv hl hgap hgraph hAu
    change A.card ≤ (shatteredPairs A).card + ((nbr u F).card - 3) at hdef
    omega
  · have hdef := near_graph_link_deficit_odd hac hv hl hgap hgraph hAu hodd
    change A.card ≤ (shatteredPairs A).card + ((nbr u F).card - 4) at hdef
    omega

theorem eight_nonedge_graph_degree_le_four {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {u v : α}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1)
    (hu : u ∈ usedPoints F) (hv' : v ∈ usedPoints F)
    (hne : u ≠ v) (hn : v ∉ nbr u F)
    (hsize : (usedPoints F).card ≤ 8)
    (hgraph : ∀ e ∈ F.memberSubfamily u, e.card = 2)
    (hAu : (nbr u F).card + 1 ≤ (F.memberSubfamily u).card)
    (hBv : (nbr v F).card + 1 ≤ (F.memberSubfamily v).card) :
    (nbr v F).card ≤ 4 ∧ ¬ Odd (nbr u F).card := by
  obtain ⟨heven, hodd⟩ := nonedge_graph_endpoint_bound hac hv hl hgap hu hv' hne hn hgraph hAu hBv
  refine ⟨by omega, fun ho => ?_⟩
  have hdv_le3 : (nbr v F).card ≤ 3 := by have := hodd ho; omega
  have hdv_ge3 : 3 ≤ (nbr v F).card := by
    obtain ⟨S, hSF, huS⟩ := mem_used.mp hu
    exact near_degree hac hv hl hgap hv' ⟨S, mem_nonMemberSubfamily.mpr
      ⟨hSF, fun hvS => hn (mem_nbr.mpr ⟨hne.symm, S, hSF, huS, hvS⟩)⟩⟩
  have hsmall : (F.memberSubfamily v).card ≤ 3 :=
    small_ac (link_ac hac v) (by rw [link_support]; exact hdv_le3)
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.nonedge_graph_endpoint_bound
#print axioms VCShadow.Sections.eight_nonedge_graph_degree_le_four
