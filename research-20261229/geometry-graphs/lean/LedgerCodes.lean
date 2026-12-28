import LedgerShell

/-! Code a final region by the initial regions in it. Its probability is at most two to the minus its width. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

open BitEntropy
variable {n : ℕ} {R W X : Edges n} {S : Set (Fin n)}

def codes (W : Edges n) :=
  (regions W).powerset.image (fun F => {v : Fin n | side v (g W) ∈ F})

lemma codes_size (W : Edges n) : (codes W).card ≤ 2^(regions W).card :=
  card_image_le.trans_eq (card_powerset _)

lemma code_of (hX : W ⊆ X) (hS : S ∈ regions X) : S ∈ codes W := by
  have hh := stable_of_subset (stable_of hS) hX
  refine mem_image.mpr ⟨(regions W).filter (fun T => T ⊆ S),
    mem_powerset.mpr (filter_subset _ _),?_⟩
  ext v
  simp only [Set.mem_ofPred_eq,mem_filter,here,true_and]
  exact ⟨fun h => h (side_self W v),fun h _ hr => (hh.reach hr).mp h⟩

lemma code_price (R W : Edges n) (S : Set (Fin n)) :
    2^(cut R S).card * prob R W S ≤ 1 := by
  have hx : cells R W (flank S) ⊆ (R \ cut R S).powerset := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    apply mem_powerset.mpr
    intro e he
    exact mem_sdiff.mpr ⟨mem_powerset.mp hx he,fun hb =>
      Finset.disjoint_left.mp (stable_of h.2).away (mem_union_right W he) (mem_inter.mp hb).2⟩
  have hm := card_le_card hx
  rw [card_powerset] at hm
  have ca : (cut R S).card + (R \ cut R S).card = R.card := by
    rw [add_comm,card_sdiff_add_card_eq_card (show cut R S ⊆ R from inter_subset_left)]
  have hh : cnt R W (flank S) ≤ (2:ℝ)^(R \ cut R S).card := by
    unfold cnt
    exact_mod_cast hm
  rw [prob,avg_mark,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  rw [← pow_add,ca]

def bet (R : Edges n) (S : Set (Fin n)) (X : Edges n) : ℝ :=
  if S ∈ regions X then 2^(cut R S).card else 0

lemma bet_nonneg (R : Edges n) (S : Set (Fin n)) (X : Edges n) : 0 ≤ bet R S X := by
  unfold bet
  split <;> positivity

lemma side_paid (R W : Edges n) (S : Set (Fin n)) :
    shell R W (fun X => if S ∈ regions X then 1 else 0) = prob R W S := by
  unfold shell prob
  congr 1
  ext X
  by_cases h : pair X <;> simp [mark,flank,h]

lemma bet_sum (R W : Edges n) (T : Finset (Set (Fin n))) :
    shell R W (fun X => ∑ S ∈ T, bet R S X) ≤ T.card := by
  rw [shell_sum R W T (bet R)]
  have hh (S : Set (Fin n)) (_ : S ∈ T) : shell R W (bet R S) ≤ 1 := by
    have he : bet R S = fun X => 2^(cut R S).card *
        (if S ∈ regions X then (1:ℝ) else 0) := by
      ext X
      unfold bet
      split <;> simp
    rw [he,shell_mul,side_paid]
    exact code_price R W S
  simpa using sum_le_sum hh

#print axioms code_of
#print axioms bet_sum

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
