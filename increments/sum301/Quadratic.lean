import SparseCost
import DigitCount

/-!
# Packing of singleton decimal orders against total word length
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace Sum301.Packing
open Crossings OMA.S_oeis_a301743

theorem quadratic {a v : ℕ → ℕ} (large : ∀ i, v i < (D (a i)).length)
    (m : ℕ) (few : 100*(Bad v (3*m) (3*m)).card ≤ 3*m) :
    m*m ≤ (digitStr a (3*m)).length := by
  classical
  let T := Finset.range (3*m)
  let A := T.filter (fun i => Single v (3*m) i ∧ v i < m)
  let B := T.filter (fun i => m ≤ v i)
  have h : T ⊆ Bad v (3*m) (3*m) ∪ A ∪ B := by
    intro i hi
    by_cases hs : Single v (3*m) i
    · by_cases he : v i < m
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hs,he⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,by omega⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hs⟩))
  have bound : A.card ≤ m := by
    have sub : A.image v ⊆ Finset.range m := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.2
    have inj : Set.InjOn v ↑A := by
      intro i hi j hj e
      exact (Finset.mem_filter.mp hi).2.1 j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) e
    have := Finset.card_le_card sub
    rwa [Finset.card_image_of_injOn inj,Finset.card_range] at this
  have cost := (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
  have size : T.card=3*m := Finset.card_range _
  have rich : m ≤ B.card := by omega
  have eq (n : ℕ) : (digitStr a n).length = ∑ i ∈ Finset.range n, (D (a i)).length := by
    induction n with
    | zero => simp [digitStr]
    | succ j ih => rw [step a,List.length_append,Finset.sum_range_succ,ih]
  rw [eq]
  calc
    _ ≤ B.card*m := Nat.mul_le_mul_right _ rich
    _ = ∑ _i ∈ B, m := by simp
    _ ≤ ∑ i ∈ B, (D (a i)).length := by
      apply Finset.sum_le_sum
      exact fun i hi => (Finset.mem_filter.mp hi).2.trans (large i).le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros;omega)

/-- A threefold step growing at most eightfold is incompatible with a
quadratic lower bound. The factor eight in the rescaling avoids rounding. -/
theorem clash (F : ℕ → ℕ) (L : ℕ)
    (lower : ∀ n ≥ L, n*n ≤ F n) (upper : ∀ n ≥ L, F (3*n) ≤ 8*F n) : False := by
  classical
  have ex : ∃ k : ℕ, ∃ n ≥ L, 8*F n < k*(n*n) := by
    let n := L+1
    exact ⟨8*F n+1,n,by unfold n;omega,lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_mul_of_pos_right _ (by unfold n; positivity))⟩
  let k := Nat.find ex
  obtain ⟨n,hn,hn'⟩ := Nat.find_spec ex
  change 8*F n < k*(n*n) at hn'
  have bound := lower n hn
  have nine : 9 ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul_right (n*n) (by omega : k ≤ 8)
    omega
  have econ : 8*k ≤ 9*(k-1) := by omega
  have lhs := Nat.mul_le_mul_right (n*n) econ
  have step : 8*F (3*n) < (k-1)*(3*n*(3*n)) := by
    calc
      _ ≤ 8*(8*F n) := Nat.mul_le_mul_left _ (upper n hn)
      _ < 8*(k*(n*n)) := Nat.mul_lt_mul_of_pos_left hn' (by decide)
      _ = (8*k)*(n*n) := by ring
      _ ≤ (9*(k-1))*(n*n) := lhs
      _ = _ := by ring
  exact Nat.find_min ex (show k-1 < Nat.find ex from Nat.sub_lt (by omega) (by decide))
    ⟨3*n,by omega,step⟩

end Sum301.Packing
