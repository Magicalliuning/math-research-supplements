import PairedCells
import Mathlib.Algebra.BigOperators.Fin

/-! Specialize the simultaneous partition bounds to the two induced
graphs on the sides of a cut. This includes singleton sides. -/
namespace OMA.S_half_connected_spanning_subgraphs.Opposite
open SimpleGraph Join FairStates Finset Structure
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}

noncomputable def sides (A : Finset (Fin n)) (x : Fin n) : Fin 2 := if x∈A then 0 else 1

lemma onto_sides (ha : A.Nonempty) (hb : (Aᶜ).Nonempty) :
    Function.Surjective (sides A) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  intro i
  have hi : i=0 ∨ i=1 := by omega
  rcases hi with rfl|rfl
  · exact ⟨x,if_pos hx⟩
  exact ⟨y,if_neg (mem_compl.mp hy)⟩

lemma side_zero (A : Finset (Fin n)) : cell (sides A) 0 = A := by
  ext x
  simp [cell,sides]

lemma side_one (A : Finset (Fin n)) : cell (sides A) 1 = (Aᶜ : Finset (Fin n)) := by
  ext x
  simp [cell,sides]

lemma crosses (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (outside G (sides A)).edgeSet = cutEdges G A := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hm (B : Finset (Fin n)) : (∃ i∈B, i∈s(x,y)) ↔ x∈B ∨ y∈B := by
      constructor
      · rintro ⟨i,hi,he⟩
        rcases Sym2.mem_iff.mp he with rfl|rfl
        · exact Or.inl hi
        exact Or.inr hi
      rintro (hx|hy)
      · exact ⟨x,hx,Sym2.mem_mk_left _ _⟩
      exact ⟨y,hy,Sym2.mem_mk_right _ _⟩
    rw [mem_edgeSet]
    change (G.Adj x y ∧ sides A x≠sides A y) ↔
      (s(x,y)∈G.edgeSet ∧ (∃ i∈A, i∈s(x,y)) ∧ (∃ i∈Aᶜ, i∈s(x,y)))
    rw [mem_edgeSet,hm,hm]
    by_cases hx : x∈A <;> by_cases hy : y∈A <;> simp [sides,hx,hy]

theorem small_cut_sum (hn : 4≤n) (hg : IsHalfConnected G) (ha : A.Nonempty) (hb : (Aᶜ).Nonempty)
    (ht : (cutEdges G A).ncard≤3) :
    1 < localRel G A + localRel G (Aᶜ : Finset (Fin n)) := by
  have h := two_cell_sum hn hg (by decide : 2≤2) (onto_sides ha hb)
    (by rw [crosses];omega) (by decide : (0:Fin 2)≠1)
  rwa [side_zero,side_one] at h

theorem two_cut_product (hn : 4≤n) (hg : IsHalfConnected G) (ha : A.Nonempty) (hb : (Aᶜ).Nonempty)
    (ht : (cutEdges G A).ncard=2) :
    1/2 < localRel G A * localRel G (Aᶜ : Finset (Fin n)) := by
  have h := tight_product hn hg (by decide : 2≤2) (onto_sides ha hb) (by rw [crosses,ht])
  rwa [Fin.prod_univ_two,side_zero,side_one] at h

theorem small_cut_counts (hn : 4≤n) (hg : IsHalfConnected G) (ha : A.Nonempty) (hb : (Aᶜ).Nonempty)
    (ht : (cutEdges G A).ncard≤3) :
    let X := G.induce (A : Set (Fin n))
    let Y := G.induce ((Aᶜ : Finset (Fin n)) : Set (Fin n))
    2^X.edgeSet.ncard * 2^Y.edgeSet.ncard <
      connCount X * 2^Y.edgeSet.ncard + 2^X.edgeSet.ncard * connCount Y := by
  have h := small_cut_sum hn hg ha hb ht
  unfold localRel at h
  rw [div_add_div _ _ (by positivity) (by positivity),lt_div_iff₀ (by positivity),one_mul] at h
  dsimp only
  exact_mod_cast h

theorem two_cut_counts (hn : 4≤n) (hg : IsHalfConnected G) (ha : A.Nonempty) (hb : (Aᶜ).Nonempty)
    (ht : (cutEdges G A).ncard=2) :
    let X := G.induce (A : Set (Fin n))
    let Y := G.induce ((Aᶜ : Finset (Fin n)) : Set (Fin n))
    2^X.edgeSet.ncard * 2^Y.edgeSet.ncard < 2 * (connCount X * connCount Y) := by
  have h := two_cut_product hn hg ha hb ht
  unfold localRel at h
  rw [div_mul_div_comm,div_lt_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm _ (2:ℝ)] at h
  dsimp only
  exact_mod_cast h

#print axioms crosses
#print axioms small_cut_sum
#print axioms two_cut_product
#print axioms small_cut_counts
#print axioms two_cut_counts
end OMA.S_half_connected_spanning_subgraphs.Opposite
