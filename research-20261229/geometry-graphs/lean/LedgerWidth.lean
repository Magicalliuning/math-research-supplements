import LedgerShell

/-! Relate the total influence to the original edge width across the final two regions. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ} {S T : Set (Fin n)} {X : Edges n}

lemma same_cut (R : Edges n) (hp : pair X) (hs : S ∈ regions X) (ht : T ∈ regions X) :
    cut R S = cut R T := by
  by_cases h : S=T
  · rw [h]
  have hU := (union_pair hs ht h).mp hp
  have hD := missing_of hs ht h
  have he : S = Tᶜ := by
    ext v
    exact ⟨fun h => Set.disjoint_left.mp hD h,fun h => (hU v).resolve_right h⟩
  rw [he,cut_swap]

def breadth (s : Fin n) (R X : Edges n) := (cut R (side s (g X))).card

lemma breadth_total (s : Fin n) (R X : Edges n) (hp : pair X) :
    (breadth s R X:ℝ) = ∑ e ∈ R, drop components X e := by
  have hg := sum_degrees R X
  have hh : (∑ S ∈ regions X, ((cut R S).card:ℝ)) =
      ∑ _ ∈ regions X, (breadth s R X:ℝ) := by
    apply sum_congr rfl
    intro S hs
    rw [breadth,same_cut R hp hs (here X s)]
  unfold pair at hp
  rw [hh,sum_const,hp,nsmul_eq_mul,Nat.cast_ofNat] at hg
  linarith only [hg]

lemma width_bit (R W : Edges n) (e : Sym2 (Fin n)) :
    shell R W (fun X => drop components X e) = -jump R W (level components 1) e := by
  have h (X) : level components 1 X - level components 1 (insert e X) =
      - (if pair X then drop components X e else 0) := by
    rw [pair_iff]
    unfold level mark
    rcases drop_values X e with hd|hd <;> rw [hd] <;> unfold drop at hd <;>
      split_ifs <;> first | linarith | (rename_i hp; exact (hp ⟨by linarith,by linarith⟩).elim)
  rw [jump_value]
  simp only [shell,avg,h,sum_neg_distrib,neg_div,neg_neg]

theorem width_identity (s : Fin n) (R W : Edges n) :
    shell R W (fun X => breadth s R X) = influence R W := by
  rw [shell_eq (g := fun X => ∑ e ∈ R, drop components X e) (breadth_total s R)]
  rw [shell_sum R W R (fun e X => drop components X e)]
  simp_rw [width_bit]
  rw [sum_neg_distrib]
  rfl

#print axioms width_identity

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
