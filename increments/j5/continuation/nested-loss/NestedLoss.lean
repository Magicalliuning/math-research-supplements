import EightRanges

/-! A quantitative remainder for the two-range estimate. This is a
statement about eight ordered real entries, without a matrix premise. -/
noncomputable section
namespace Qutrit.Ranges

def mid (i : Fin 8) : ℕ := if i.val = 3 then 1 else 0

theorem nested_integer : ∀ i j : Fin 8,
    8*overlapN i j ≤ weight i*weight j + 7*(span1 i*span1 j) +
      8*(span2 i*span2 j) + mid i*mid j := by
  decide +kernel

theorem nested_layer {g : Fin 8 → ℝ} (hg : ∀ i, 0 ≤ g i) :
    8*second g ≤ wSum g^2 + 7*lin g (lift span1)^2 +
      8*lin g (lift span2)^2 + lin g (lift mid)^2 := by
  simp only [wSum,second,pow_two,← pair_product,bil,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hh : 8*(overlapN i j : ℝ) ≤ lift weight i*lift weight j +
      7*(lift span1 i*lift span1 j) + 8*(lift span2 i*lift span2 j) +
        lift mid i*lift mid j := by
    unfold lift
    exact_mod_cast nested_integer i j
  linear_combination mul_le_mul_of_nonneg_left hh (mul_nonneg (hg i) (hg j))

theorem nested_loss {x : Spec} (ho : Antitone x) (hx : 0 ≤ x 7) :
    (x 0-x 7)^2-(x 3-x 4)^2 ≤ 8*(spans x-spread x) := by
  have h := nested_layer (diff_nn ho hx)
  have h₁ : lin (differences x) (lift span1) = x 0 - x 7 := by
    norm_num [lin,lift,span1,differences,Fin.sum_univ_succ]
    ring!
  have h₂ : lin (differences x) (lift span2) = x 1 - x 6 := by
    norm_num [lin,lift,span2,differences,Fin.sum_univ_succ]
    ring!
  have h₃ : lin (differences x) (lift mid) = x 3 - x 4 := by
    norm_num [lin,lift,mid,differences,Fin.sum_univ_succ]
    <;> ring!
  rw [wSum_eq,second_eq,h₁,h₂,h₃] at h
  rw [spans,spread_eq]
  linarith only [h]

def lowered (x : Spec) : Spec := fun i => x i - x 7

theorem lowered_mean (x : Spec) : average (lowered x) = average x - x 7 := by
  simp only [lowered,average,firstSum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem lowered_spread (x : Spec) : spread (lowered x) = spread x := by
  simp only [spread,lowered_mean]
  apply Finset.sum_congr rfl
  intro i _
  unfold lowered
  ring

theorem weighted_loss {x : Spec} (ho : Antitone x) (hx : 0 ≤ x 7) :
    (x 3 + x 5)*spread x + x 7*((x 0-x 7)^2-(x 3-x 4)^2)/4 ≤
      2*average x*spans x := by
  have hl : Antitone (lowered x) := fun _ _ h => sub_le_sub (ho h) le_rfl
  have hw := weighted_range hl (show 0 ≤ lowered x 7 by simp [lowered])
  have hr : spans (lowered x) = spans x := by unfold spans lowered; ring
  rw [lowered_spread,lowered_mean,hr] at hw
  unfold lowered at hw
  linear_combination hw + (1/4)*mul_le_mul_of_nonneg_left (nested_loss ho hx) hx

#print axioms nested_integer
#print axioms nested_layer
#print axioms nested_loss
#print axioms weighted_loss
end Qutrit.Ranges
