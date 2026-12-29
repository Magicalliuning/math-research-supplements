import Mathlib

/-!
# Root separation via a first-edge recursion

Liuning Peng, prepared with OpenAI Codex (GPT-6).
Inspired by the incident-edge recurrence in I. O. Bado, Cycle bounds
and the failure of Wagner's formula for random forests, Section 3.
We keep the attachment of a vertex to an old root as a second induction
claim. This avoids enumerating paths or using a polynomial stability theorem.
-/

namespace ForestRoots
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Z counts forests separating the root set, A counts those in which the
test vertex avoids all roots, M counts attachment to a specified root.
L lists edges leaving a fixed component, oriented from that component. -/
structure Recursion (V : Type) [DecidableEq V] where
  Z : Finset V → ℤ
  A : Finset V → V → ℤ
  M : Finset V → V → V → ℤ
  L : V → Finset (V × V)
  nonneg : ∀ S, 0 ≤ Z S
  extend : ∀ S i, Z (insert i S) ≤ Z S
  bounds : ∀ S i, 0 ≤ A S i ∧ A S i ≤ Z S
  fresh : ∀ S i, i ∉ S → A S i = Z (insert i S)
  old : ∀ S i, i ∈ S → A S i = 0
  part : ∀ S i, Z S = A S i + ∑ y ∈ S, M S y i
  weight : ∀ S y i, 0 ≤ M S y i ∧ M S y i ≤ Z S
  forced : ∀ S j y i, y ∈ S → A (insert j S) i = 0 →
    M (insert j S) y i = 0 ∨ M S y i = Z S
  step : ∀ S y i, y ∈ S → 0 < A S i →
    M S y i = ∑ e ∈ L i, M (insert i S) y e.2

namespace Recursion
variable (r : Recursion V)

omit [Fintype V] in
lemma expand (S : Finset V) (i : V) (hi : i ∉ S) (hp : 0 < r.A S i) :
    r.Z S = r.Z (insert i S) + ∑ e ∈ r.L i,
      (r.Z (insert i S) - r.A (insert i S) e.2 - r.M (insert i S) i e.2) := by
  calc
    r.Z S = r.Z (insert i S) + ∑ y ∈ S, ∑ e ∈ r.L i, r.M (insert i S) y e.2 := by
      rw [r.part S i, r.fresh S i hi]
      congr 1
      exact Finset.sum_congr rfl fun y hy => r.step S y i hy hp
    _ = _ := by
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      have h := r.part (insert i S) e.2
      rw [Finset.sum_insert hi] at h
      linarith only [h]

/-- In the uniform law conditioned to separate S, requiring a further
root j reduces both the avoidance probability and the probability of
attachment to each particular old root. All comparisons are cross-multiplied. -/
theorem compare (S : Finset V) (j : V) (hj : j ∉ S) :
    (∀ i, r.Z S * r.A (insert j S) i ≤ r.Z (insert j S) * r.A S i) ∧
    (∀ y ∈ S, ∀ i, r.Z S * r.M (insert j S) y i ≤ r.Z (insert j S) * r.M S y i) := by
  generalize heq : Fintype.card V - S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    have next (i : V) (h : i ∉ S) : Fintype.card V - (insert i S).card < k := by
      have hc := Finset.card_le_univ (insert i S)
      rw [Finset.card_insert_of_notMem h] at hc ⊢
      omega
    have av (i : V) : r.Z S * r.A (insert j S) i ≤ r.Z (insert j S) * r.A S i := by
      rcases (r.bounds (insert j S) i).1.eq_or_lt with hz|hz
      · rw [← hz,mul_zero]
        exact mul_nonneg (r.nonneg _) (r.bounds S i).1
      have hi : i ∉ insert j S := fun h => hz.ne' (r.old _ _ h)
      obtain ⟨hij,his⟩ : i ≠ j ∧ i ∉ S := by simpa using hi
      have hji : j ∉ insert i S := by simp [hij.symm,hj]
      have hpos : 0 < r.A S i := by
        rw [r.fresh S i his]
        have t := hz
        rw [r.fresh _ i hi, Finset.insert_comm] at t
        exact t.trans_le (r.extend _ _)
      obtain ⟨ha,hm⟩ := ih _ (next i his) (insert i S) hji rfl
      rw [r.expand S i his hpos, r.expand (insert j S) i hi hz,
          r.fresh _ i hi,r.fresh S i his,Finset.insert_comm i j]
      rw [add_mul,add_mul, mul_comm (r.Z (insert i S)),Finset.sum_mul,Finset.sum_mul]
      apply add_le_add le_rfl
      refine Finset.sum_le_sum fun e _ => ?_
      linarith only [ha e.2, hm i (Finset.mem_insert_self _ _) e.2]
    refine ⟨av,?_⟩
    intro y hy i
    by_cases hz : r.A (insert j S) i = 0
    · rcases r.forced S j y i hy hz with he|he
      · rw [he,mul_zero]
        exact mul_nonneg (r.nonneg _) (r.weight _ _ _).1
      · rw [he,mul_comm (r.Z (insert j S))]
        exact mul_le_mul_of_nonneg_left (r.weight _ _ _).2 (r.nonneg _)
    have hp := lt_of_le_of_ne (r.bounds (insert j S) i).1 (Ne.symm hz)
    have hi : i ∉ insert j S := fun h => hz (r.old _ _ h)
    obtain ⟨hij,his⟩ : i ≠ j ∧ i ∉ S := by simpa using hi
    have hji : j ∉ insert i S := by simp [hij.symm,hj]
    have ht := hp
    rw [r.fresh _ i hi,Finset.insert_comm] at ht
    have hi' : 0 < r.Z (insert i S) := ht.trans_le (r.extend _ _)
    have ha := av i
    rw [r.fresh _ i hi,r.fresh S i his,Finset.insert_comm i j] at ha
    have h1 : 0 < r.A S i := (r.fresh S i his).symm ▸ hi'
    rw [r.step S y i hy h1,r.step (insert j S) y i (Finset.mem_insert_of_mem hy) hp,
      Finset.insert_comm i j,Finset.mul_sum,Finset.mul_sum]
    obtain ⟨_,hm⟩ := ih _ (next i his) (insert i S) hji rfl
    refine Finset.sum_le_sum fun e _ => ?_
    have hh := hm y (Finset.mem_insert_of_mem hy) e.2
    apply le_of_mul_le_mul_right _ hi'
    linarith only [mul_le_mul_of_nonneg_left hh (r.nonneg S),
      mul_le_mul_of_nonneg_right ha (r.weight (insert i S) y e.2).1]

end Recursion
end ForestRoots
