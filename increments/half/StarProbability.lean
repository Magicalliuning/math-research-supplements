import FreeDigits
import IndependentStars
import DyadicTune

/-! On a random spanning state the independent set is non-isolated
with a product probability. This suffices for connectivity when the
old vertices can reach each other. -/
namespace OMA.S_half_connected_spanning_subgraphs.Stars
open SimpleGraph Finset Bundle FairStates Tune
open scoped Classical
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {S : Fans n k}

theorem adj_tip (G : SimpleGraph (Fin n)) (S : Fans n k)
    (i : Fin k) (x : Fin (n+k)) :
    (Stars.attach G S).Adj (tip n k i) x ↔ ∃ j ∈ S i, old n k j = x := by
  constructor
  · rintro (he|he)
    · obtain ⟨u,v,_,eq,_⟩ := (SimpleGraph.map_adj _ _ _ _).mp he
      exact (apart u i eq).elim
    obtain ⟨⟨j,v⟩,hj,h|h⟩ := at_link he
    · exact (apart v i h.1.symm).elim
    have heq : i=j := (tip n k).injective h.2
    subst j
    exact ⟨v,(mem_sigma.mp hj).2,h.1.symm⟩
  rintro ⟨j,hj,rfl⟩
  have h : (⟨i,j⟩ : Arm n k) ∈ univ.sigma S := mem_sigma.mpr ⟨mem_univ _,hj⟩
  exact Or.inr (present h (apart j i)).symm

theorem degree_tip (G : SimpleGraph (Fin n)) (S : Fans n k) (i : Fin k) :
    (Stars.attach G S).degree (tip n k i) = (S i).card := by
  have h : (Stars.attach G S).neighborFinset (tip n k i) = (S i).map (old n k) := by
    ext x
    rw [mem_neighborFinset,adj_tip,mem_map]
  rw [← card_neighborFinset_eq_degree,h,card_map]

lemma live_all (G : SimpleGraph (Fin n)) (S : Fans n k) :
    pr (Stars.attach G S) (fun F => ∀ i, Live (Stars.attach G S) (tip n k i) F) =
      ∏ i, keep (S i).card := by
  have hi (i j : Fin k) : ¬(Stars.attach G S).Adj (tip n k i) (tip n k j) := by
    rw [adj_tip]
    rintro ⟨x,_,he⟩
    exact apart _ _ he
  rw [independent_row _ (tip n k).injective hi]
  exact prod_congr rfl fun i _ => by rw [degree_tip];rfl

lemma sew (r : Fin n) {F : SimpleGraph (Fin (n+k))}
    (hc : Together (old n k) r F)
    (hl : ∀ i, Live (Stars.attach G S) (tip n k i) F) :
    F.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨old n k r,?_⟩
  intro x
  obtain ⟨i|j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=k)).surjective x
  · exact hc i
  obtain ⟨w,he,hf⟩ := hl j
  obtain ⟨v,_,rfl⟩ := (adj_tip G S j w).mp he
  exact (hc v).trans hf.symm.reachable

theorem probability (r : Fin n) (G : SimpleGraph (Fin n)) (S : Fans n k) :
    let t := ∏ i, keep (S i).card
    t - pr (Stars.attach G S) (fun F => ¬ Together (old n k) r F) ≤ rel (Stars.attach G S) ∧
      rel (Stars.attach G S) ≤ t := by
  let H := Stars.attach G S
  let no := fun F => ¬ Together (old n k) r F
  let live := fun F => ∀ i, Live H (tip n k i) F
  have h : pr H live ≤ pr H (fun F => F.Connected ∨ no F) := by
    apply pr_mono
    intro F _ hl
    by_cases he : Together (old n k) r F
    · exact .inl (sew r he hl)
    exact .inr he
  dsimp only
  rw [← live_all]
  apply And.intro
  · exact sub_le_iff_le_add.mpr (h.trans (FairStates.union H SimpleGraph.Connected no))
  exact pr_mono (fun F hh hc i => live_of_connected hh hc (apart r i).symm)

#print axioms degree_tip
#print axioms live_all
#print axioms probability
end OMA.S_half_connected_spanning_subgraphs.Stars
