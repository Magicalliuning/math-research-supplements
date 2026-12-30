import LedgerWidth
import LedgerCodes

/-! Bonus of 132 for a surviving low-degree region, with a separate coding bound. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

variable {n : ℕ} {R W X : Edges n}

def surviving (R W X : Edges n) := (light R W) ∩ regions X

def score (s : Fin n) (R W X : Edges n) :=
  breadth s R X + 132*(surviving R W X).card

lemma extra_le (R : Edges n) (hk : 2 < (regions W).card) (hp : pair X) :
    (surviving R W X).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro S T hs ht
  obtain ⟨hs,h₁⟩ := mem_inter.mp hs
  obtain ⟨ht,h₂⟩ := mem_inter.mp ht
  exact lone_flank hk (mem_filter.mp hs).1 (mem_filter.mp ht).1 ⟨hp,h₁⟩ ⟨hp,h₂⟩

lemma extra_identity (R W : Edges n) :
    shell R W (fun X => ((surviving R W X).card:ℝ)) = penalty R W := by
  have h (X : Edges n) : ((surviving R W X).card:ℝ) =
      ∑ S ∈ light R W, if S ∈ regions X then (1:ℝ) else 0 := by
    rw [sum_boole]
    have hh : surviving R W X = (light R W).filter fun S => S ∈ regions X := by
      ext S
      simp [surviving]
    rw [hh]
  simp_rw [h]
  rw [shell_sum R W (light R W) (fun S X => if S ∈ regions X then 1 else 0)]
  simp_rw [side_paid]
  rfl

theorem score_identity (s : Fin n) (R W : Edges n) :
    shell R W (fun X => (score s R W X:ℝ)) = weighted R W := by
  unfold score weighted
  push_cast
  rw [shell_add,shell_mul,width_identity,extra_identity]

lemma sum_covers {T : Finset (Set (Fin n))} {S : Set (Fin n)}
    (s : Fin n) (R : Edges n) (hp : pair X) (hs : S ∈ regions X) (ht : S ∈ T) :
    (2:ℝ)^breadth s R X ≤ ∑ V ∈ T, bet R V X := by
  apply le_trans _ (single_le_sum (f := fun V => bet R V X)
    (fun U _ => bet_nonneg R U X) ht)
  rw [bet,if_pos hs,breadth,same_cut R hp hs (here X s)]

lemma raw_budget (s : Fin n) (R W : Edges n) :
    shell R W (fun X => 2^breadth s R X) ≤ 2^(regions W).card := by
  refine le_trans (shell_mono ?_) ((bet_sum R W (codes W)).trans ?_)
  · intro x _ hp
    exact sum_covers s R hp (here _ s) (code_of subset_union_left (here _ s))
  exact_mod_cast codes_size W

theorem score_budget (s : Fin n) (R W : Edges n) (hk : 2 < (regions W).card) :
    shell R W (fun X => 2^score s R W X) ≤
       2^(regions W).card + 2^132*(regions W).card := by
  let f := fun X => ∑ S ∈ light R W, bet R S X
  have hf : shell R W f ≤ (regions W).card :=
    (bet_sum R W (light R W)).trans (Nat.cast_le.mpr (card_filter_le _ _))
  refine le_trans (b := shell R W (fun X => 2^breadth s R X + 2^132*f X)) (shell_mono ?_) ?_
  · intro x _ hp
    have ho : 0 ≤ f (W ∪ x) := sum_nonneg (fun S _ => bet_nonneg R S _)
    rcases (surviving R W (W ∪ x)).eq_empty_or_nonempty with h|hn
    · rw [score,h,card_empty,mul_zero,add_zero]
      exact le_add_of_nonneg_right (by positivity)
    have h1 : (surviving R W (W ∪ x)).card = 1 := (extra_le R hk hp).antisymm (card_pos.mpr hn)
    obtain ⟨S,hs⟩ := hn
    obtain ⟨hl,hr⟩ := mem_inter.mp hs
    rw [score,h1,mul_one,pow_add,mul_comm]
    apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (sum_covers s R hp hr hl) (by positivity)
  rw [shell_add,shell_mul]
  exact add_le_add (raw_budget s R W) (mul_le_mul_of_nonneg_left hf (by positivity))

#print axioms score_identity
#print axioms raw_budget
#print axioms score_budget

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
