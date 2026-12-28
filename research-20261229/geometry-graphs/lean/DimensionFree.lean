import RegionCount
import CubeLevels
import GlobalHalf

/-! Order independent bounds in a fair random spanning subgraph.
No asymptotic assumption and no degree or edge-width condition. -/
noncomputable section
open SimpleGraph Finset FairCube BitEntropy
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ} {G : Graph n} {W : Edges n}

lemma one_region (s : Fin n) (W : Edges n) : components W ≤ 1 ↔ (g W).Connected := by
  unfold components
  have hc : ((regions W).card:ℝ) ≤ 1 ↔ (regions W).card ≤ 1 := by norm_cast
  rw [hc,card_le_one_iff,connected_iff_exists_forall_reachable]
  constructor
  · exact fun h => ⟨s,fun v => region_eq.mp (h (here W s) (here W v))⟩
  · rintro ⟨v,hv⟩ A B hA hB
    obtain ⟨a,rfl⟩ := from_region hA
    obtain ⟨b,rfl⟩ := from_region hB
    exact region_eq.mpr ((hv a).symm.trans (hv b))

lemma two_regions (s : Fin n) (W : Edges n) :
    (1 < components W ∧ components W ≤ 1+1) ↔ two s (g W) := by
  rw [← not_le, one_region s,two]
  apply and_congr_right
  intro hn
  have hn' := mt (one_region s W).mp hn
  have h₁ : 1 < (regions W).card := by
    unfold components at hn'
    exact_mod_cast lt_of_not_ge hn'
  have h₂ : components W ≤ 1+1 ↔ (regions W).card ≤ 2 := by
    unfold components
    norm_num
  rw [h₂]
  constructor
  · intro h
    have he := card_erase_add_one (here W s)
    have ha : ((regions W).erase (side s (g W))).card = 1 := by omega
    obtain ⟨T,hT⟩ := Finset.card_eq_one.mp ha
    have ht : T ∈ (regions W).erase (side s (g W)) := by rw [hT]; simp
    obtain ⟨v,rfl⟩ := from_region (mem_erase.mp ht).2
    refine ⟨v,fun u => ?_⟩
    by_cases hu : (g W).Reachable s u
    · exact Or.inl hu
    have hu' : side u (g W) ∈ (regions W).erase (side s (g W)) :=
      mem_erase.mpr ⟨fun he => hu (region_eq.mp he.symm),here _ _⟩
    rw [hT,mem_singleton] at hu'
    exact Or.inr (region_eq.mp hu'.symm)
  rintro ⟨v,hv⟩
  have hs : regions W ⊆ {side s (g W),side v (g W)} := by
    intro S hS
    obtain ⟨u,rfl⟩ := from_region hS
    rw [mem_insert,mem_singleton]
    exact (hv u).imp (fun h => region_eq.mpr h.symm) (fun h => region_eq.mpr h.symm)
  have hcard := card_insert_le (side s (g W)) ({side v (g W)} : Finset _)
  rw [card_singleton] at hcard
  exact (card_le_card hs).trans hcard

lemma one_prob (G : Graph n) (s : Fin n) :
    avg G.edgeSet.toFinset ∅ (level components 1) =
      (connectingCount G:ℝ) / 2^G.edgeSet.ncard := by
  have he : level components 1 = mark (success (n := n)) := by
    unfold level success
    exact congrArg mark (funext (fun x => propext (one_region s x)))
  rw [he,avg_mark,success_count,← Set.ncard_eq_toFinset_card']

lemma two_prob (G : Graph n) (s : Fin n) :
    avg G.edgeSet.toFinset ∅ (strip components 1) =
      ((allTwo G s).ncard:ℝ) / 2^G.edgeSet.ncard := by
  have he : strip components 1 = mark (fun x => two s (g x)) := by
    unfold strip
    exact congrArg mark (funext (fun x => propext (two_regions s x)))
  rw [he,avg_mark,count_graph G (two s),← Set.ncard_eq_toFinset_card']
  rfl

lemma half_prob (hh : IsHalfConnected G) (s : Fin n) :
    avg G.edgeSet.toFinset ∅ (level components 1) = 1/2 := by
  rw [one_prob G s,div_eq_div_iff (by positivity) (by norm_num)]
  unfold IsHalfConnected at hh
  rw [mul_comm,one_mul]
  exact_mod_cast hh

theorem half_second (hh : IsHalfConnected G) (s : Fin n) :
    avg G.edgeSet.toFinset ∅ (fun x => components x ^ 2) < 2^68 :=
  (region_law s).second (A := fun X => components X ≤ 1)
    (fun X hX => le_antisymm hX ((region_law s).unit X)) (half_prob hh s).ge

theorem half_boundary (hh : IsHalfConnected G) (s : Fin n) (t : ℝ) (w : ℕ) :
    let F := avg G.edgeSet.toFinset ∅ (level components t)
    F*(1-F) <
      2^(3*w)*avg G.edgeSet.toFinset ∅ (strip components t) + 3*2^85/(2:ℝ)^w :=
  (region_law s).boundary (A := fun X => components X ≤ 1)
    (fun X hX => le_antisymm hX ((region_law s).unit X)) (half_prob hh s).ge drop_values t w

set_option exponentiation.threshold 400 in
theorem half_positive (hh : IsHalfConnected G) (s : Fin n) :
    2^G.edgeSet.ncard < 2^271 * (allTwo G s).ncard := by
  have he := (region_law s).beyond_half drop_values (half_prob hh s)
  rw [two_prob G s,← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul] at he
  exact_mod_cast he

#print axioms half_second
#print axioms half_boundary
#print axioms half_positive
end OMA.S_half_connected_spanning_subgraphs.CutFlower
