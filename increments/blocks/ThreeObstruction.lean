import Gap
import Mathlib.Data.Multiset.Powerset
/-! A limit on gapless balancing. This set has nonmonotone counts.
Liuning Peng with OpenAI Codex. -/
open Finset
namespace Hole
def sample : Bag := {2,3,5,6,8}

lemma sample_weight : sample.sum = 24 := by decide

lemma sample_no_half (s : Bag) (h : s ≤ sample) : s.sum ≠ 12 := by
  have t : ∀ a ∈ sample.powerset, a.sum ≠ 12 := by decide
  exact t _ (Multiset.mem_powerset.mpr h)

theorem three_missing :
    ¬ ∃ B : Fin 2 → Bag, (∑ i, B i) = sample ∧
      ∀ i j, (B i).sum < (B j).sum → ∃ k, (B k).sum = (B i).sum+1 := by
  rintro ⟨B,cov,gap⟩
  rw [Fin.sum_univ_two] at cov
  have w := sample_weight
  rw [← cov,Multiset.sum_add] at w
  have ne := sample_no_half (B 0) (by rw [← cov]; simp)
  have reach (i j : Fin 2) (h : (B i).sum < (B j).sum) :
      (B 0).sum = (B i).sum+1 ∨ (B 1).sum = (B i).sum+1 := by
    obtain ⟨k,ek⟩ := gap i j h
    rcases show k=0 ∨ k=1 by omega with rfl|rfl <;> tauto
  have := reach 0 1
  have := reach 1 0
  omega
end Hole
