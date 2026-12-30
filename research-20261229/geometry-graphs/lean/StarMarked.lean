import StarCut
import MarkedPowers

/-! Quantitative necessary condition on the joint reliability of all
neighbours of a newly added vertex. The constants are independent of n. -/
noncomputable section
open SimpleGraph Finset BitEntropy FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {G : Graph n} {A : Finset (Fin n)} {s : Fin n}

theorem star_two (hn : 3 ≤ n) (h : IsHalfConnected G)
    (hA : IsHalfConnected (addVertex G A)) (hs : s ∈ A) :
    ((2:ℝ)^A.card-2)*avg G.edgeSet.toFinset ∅ (mark (exactly_split s A)) ≤ 1 := by
  have he (X : Edges n) (hh : exactly_split s A X) :
      ∃ u ∈ A, ∃ v ∈ A, sep u v X := by
    obtain ⟨⟨v,hv,hr⟩,hc⟩ := hh
    have ht : two s (g X) := (two_regions s X).mp (by norm_num [components,hc])
    exact ⟨s,hs,v,hv,two_split ht hr,hr⟩
  have hi := star_price h hA _ s he
  have ht := star_degree hn h hA
  have hz : (2:ℝ)^A.card = 2^(A.card-1)*2 := by
    conv_lhs => rw [show A.card = A.card-1+1 by omega]
    rw [pow_succ]
  rw [success_count] at hi
  have hp : (2:ℝ)*connectingCount G = 2^G.edgeSet.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card']
    exact_mod_cast (show 2*connectingCount G = 2^G.edgeSet.ncard from h)
  rw [hz,avg_mark,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hi,hp]

theorem star_all (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 3 ≤ n → ∀ (G : Graph n) (A : Finset (Fin n)),
      IsHalfConnected G → IsHalfConnected (addVertex G A) → ∀ s ∈ A,
      ((2:ℝ)^A.card-2)^j*(avg G.edgeSet.toFinset ∅ (mark (misses s A)))^(j+1) ≤ C := by
  obtain ⟨C,hc,hh⟩ := half_marked j
  refine ⟨C,hc,?_⟩
  intro n hn G A h hA s hs
  have ht := star_degree hn h hA
  have hu : 0 ≤ (2:ℝ)^A.card-2 := sub_nonneg.mpr (by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ A.card by omega))
  have hh' := mul_le_mul_of_nonneg_left (hh G h s A) (pow_nonneg hu j)
  rw [← mul_assoc,← mul_pow] at hh'
  have hp := pow_le_pow_left₀ (mul_nonneg hu (lower fun _ _ => by
    unfold mark; split <;> norm_num)) (star_two hn h hA hs) j
  rw [one_pow] at hp
  exact hh'.trans (mul_le_of_le_one_left hc.le hp)

#print axioms star_two
#print axioms star_all
end OMA.S_half_connected_spanning_subgraphs.CutFlower
