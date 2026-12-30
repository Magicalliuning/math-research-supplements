import BalanceLengths
import Prescribed

/-!
Exact integer blocks from a zero allowance. Only the multiplicities of
positive labels have to decrease. Liuning Peng with OpenAI Codex.
-/
namespace BlockTrade
open Finset OMA.S_finance_monotone_count_vector_blocks
open PositiveBlocks (band Down band_mem)
variable {K c n m : ℕ}

/-- A sufficient condition independent of the size of the target sum.
Positive multiplicities are monotone. No comparison of y 0 and y 1 is used. -/
theorem enough_zeros (pk : 1 ≤ K) (kc : K ≤ c)
    (y : ℕ → ℕ) (hy : ∀ v, 1 ≤ v → v < K → y (v+1) ≤ y v)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = c*m)
    (room : (K-2)*(m-1) ≤ y 0) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  have down : Down K y := by
    intro i j hi ij
    induction j,ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      exact (hy j (by omega) (by omega)).trans (ih (by omega))
  have w := (PositiveBlocks.weight_total K y).trans wt
  have t := (PositiveBlocks.mass_total K y).trans mass
  have pc : 0<c := by omega
  obtain ⟨F,hF,eF⟩ := ((PositiveBlocks.positive_all c pc).small kc y down
    (dvd_of_mul_right_eq m w.symm)).index pc w
  obtain ⟨G,hG,eG,size⟩ := lengths pk (fun _ hx => band_mem hx) F hF eF t room
  let z := fun i => n-(G i).card
  have total : ∑ i, z i = y 0 := by
    have eq : (∑ i, z i)+(band K y).card = n*m := by
      rw [← eG,Multiset.card_sum,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, n := sum_congr rfl fun i _ => Nat.sub_add_cancel (size i)
        _ = _ := by simp [mul_comm]
    omega
  refine ⟨fun i => G i + Multiset.replicate (z i) 0,fun i => ⟨?_,?_,?_⟩,?_⟩
  · rw [Multiset.card_add,Multiset.card_replicate]
    exact Nat.add_sub_of_le (size i)
  · intro v hv
    rcases Multiset.mem_add.mp hv with hv|hv
    · have vg : v ∈ band K y := by
        rw [← eG];exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
      exact (band_mem vg).2
    · have := (Multiset.mem_replicate.mp hv).2;omega
  · simp [Multiset.sum_replicate,hG]
  · rw [sum_add_distrib,eG,Fill.pool,total,PositiveBlocks.split]

theorem sparse (pk : 1 ≤ K) (kc : K ≤ c) (kn : 2*K ≤ n+2)
    (y : ℕ → ℕ) (hy : ∀ v, 1 ≤ v → v < K → y (v+1) ≤ y v)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = c*m)
    (few : y 1 ≤ m) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  apply enough_zeros pk kc y hy mass wt
  by_cases tiny : K ≤ 2
  · rw [Nat.sub_eq_zero_of_le tiny,zero_mul]
    exact Nat.zero_le _
  have upper (i) (hi : i ∈ range K) : y (i+1) ≤ m := by
    have le := mem_range.mp hi
    clear hi
    induction i with
    | zero => exact few
    | succ i ih => exact (hy (i+1) (by omega) le).trans (ih (by omega))
  have cap := sum_le_sum upper
  rw [sum_const,card_range,smul_eq_mul] at cap
  rw [sum_range_succ'] at mass
  have bd := Nat.mul_le_mul_right m (show K-2+K≤n by omega)
  rw [Nat.add_mul] at bd
  have := Nat.mul_le_mul_left (K-2) (show m-1≤m by omega)
  omega
end BlockTrade
