import Positive
import Fill

/-!
Moving between positive partitions and Denewade's exact multiplicities.
Liuning Peng with OpenAI Codex.
-/
open Finset OMA.S_finance_monotone_count_vector_blocks
namespace PositiveBlocks

variable {n K m c : ℕ}

lemma split (K : ℕ) (y : ℕ → ℕ) :
    countMultiset K y = band K y + Multiset.replicate (y 0) 0 := by
  rw [countMultiset,sum_range_succ']; rfl

lemma mass_total (K : ℕ) (y : ℕ → ℕ) :
    (band K y).card + y 0 = ∑ i ∈ range (K+1), y i := by
  simp only [band,Multiset.card_sum,Multiset.card_replicate,sum_range_succ' y]

lemma weight_total (K : ℕ) (y : ℕ → ℕ) :
    (band K y).sum = ∑ i ∈ range (K+1), i*y i := by
  rw [sum_range_succ']
  simp only [zero_mul, add_zero,band,Multiset.sum_sum,Multiset.sum_replicate,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma band_mem {v : ℕ} {y : ℕ → ℕ} (h : v ∈ band K y) : 1 ≤ v ∧ v ≤ K := by
  obtain ⟨i,hi,e⟩ := Multiset.mem_sum.mp h
  have := mem_range.mp hi
  have := (Multiset.mem_replicate.mp e).2
  omega

lemma row_length (s : Bag) (hs : ∀ v ∈ s, 1 ≤ v) :
    s.card ≤ s.sum ∧ 2*s.card ≤ s.sum + s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons v s ih =>
    have h := hs v (by simp)
    have e := ih (fun i hi => hs i (by simp [hi]))
    rw [Multiset.card_cons,Multiset.sum_cons,Multiset.count_cons]
    split_ifs <;> omega

lemma band_ones (hK : 1 ≤ K) (y : ℕ → ℕ) : (band K y).count 1 = y 1 := by
  let L : Multiset ℕ →+ ℕ :=
    { toFun := Multiset.count 1
      map_zero' := by simp
      map_add' := by intros; simp }
  have rep (i) : L (Multiset.replicate (y (i+1)) (i+1)) =
      if i+1 = 1 then y (i+1) else 0 := Multiset.count_replicate 1 (i+1) _
  change L (band K y) = _
  simp only [band,map_sum,rep,Nat.succ.injEq,sum_ite_eq',mem_range,if_pos (show 0 < K from hK)]

theorem complete (h : All c) (hK : 1 ≤ K) (hk : K ≤ c) (y : ℕ → ℕ)
    (hy : ∀ v, 1 ≤ v → v < K → y (v+1) ≤ y v)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = c*m)
    (room : c ≤ n ∨ c + y 1 ≤ 2*n) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧
      ∑ i, B i = countMultiset K y := by
  have down : Down K y := by
    intro i j hi ij
    induction j,ij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j ij ih =>
      intro hj
      exact (hy j (by omega) (by omega)).trans (ih (by omega))
  have w := (weight_total K y).trans wt
  obtain ⟨f,hf,ef⟩ := (h.small hk y down (dvd_of_mul_right_eq m w.symm)).index (by omega) w
  have entry (i) (v) (hv : v ∈ f i) : 1 ≤ v ∧ v ≤ K := by
    apply band_mem (y:=y)
    rw [← ef]
    exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
  have size (i) : (f i).card ≤ n := by
    have e := row_length (f i) (fun v hv => (entry i v hv).1)
    have hle : f i ≤ band K y := by
      rw [← ef]
      exact single_le_sum (f:=f) (fun _ _ => Multiset.zero_le _) (mem_univ i)
    have h1 := Multiset.count_le_of_le 1 hle
    rw [band_ones hK] at h1
    have := hf i
    omega
  let z := fun i => n-(f i).card
  have total : ∑ i, z i = y 0 := by
    have eq : (∑ i, z i)+(band K y).card = n*m := by
      rw [← ef,Multiset.card_sum,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, n := sum_congr rfl fun i _ => Nat.sub_add_cancel (size i)
        _ = _ := by simp [mul_comm]
    have := (mass_total K y).trans mass
    omega
  refine ⟨fun i => f i + Multiset.replicate (z i) 0,fun i => ⟨?_,?_,?_⟩,?_⟩
  · rw [Multiset.card_add,Multiset.card_replicate]
    exact Nat.add_sub_of_le (size i)
  · intro v hv
    rcases Multiset.mem_add.mp hv with h|h
    · exact (entry i v h).2
    · have := (Multiset.mem_replicate.mp h).2
      omega
  · simp [Multiset.sum_replicate,hf]
  · rw [sum_add_distrib,ef,Fill.pool,total,split]

theorem powers_of_two (j : ℕ) (hK : 1 ≤ K) (hk : K ≤ 2^j) (y : ℕ → ℕ)
    (hy : ∀ v, 1 ≤ v → v < K → y (v+1) ≤ y v)
    (mass : ∑ i ∈ range (K+1), y i = n*m)
    (wt : ∑ i ∈ range (K+1), i*y i = 2^j*m)
    (room : 2^j ≤ n ∨ 2^j + y 1 ≤ 2*n) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K (2^j) (B i)) ∧
      ∑ i, B i = countMultiset K y := complete (dyadic j) hK hk y hy mass wt room

end PositiveBlocks
