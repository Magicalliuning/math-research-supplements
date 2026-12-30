import CutSupply

/-!
A compositional criterion in terms of the two largest labels and the
number of zeros. Liuning Peng with OpenAI Codex.
-/
namespace RunCuts
open Finset PositiveBlocks OMA.S_finance_monotone_count_vector_blocks
variable {n K c m q : ℕ}

lemma lift (y : ℕ → ℕ) (pc : 1≤c)
    (mass : ∑ i ∈ range (K+1), y i=n*m)
    (wt : ∑ i ∈ range (K+1), i*y i=c*m) (short : Short n c (band K y)) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=countMultiset K y := by
  obtain ⟨F,ok,all⟩ := short.index pc ((weight_total K y).trans wt)
  let z i := n-(F i).card
  have total : ∑ i, z i=y 0 := by
    have h : (∑ i, z i)+(band K y).card=n*m := by
      rw [← all,Multiset.card_sum,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, n := sum_congr rfl fun i _ => Nat.sub_add_cancel (ok i).2
        _ = _ := by simp [mul_comm]
    have := (mass_total K y).trans mass;omega
  refine ⟨fun i => F i+Multiset.replicate (z i) 0,fun i => ⟨?_,?_,?_⟩,?_⟩
  · rw [Multiset.card_add,Multiset.card_replicate];exact Nat.add_sub_of_le (ok i).2
  · intro v hv
    rcases Multiset.mem_add.mp hv with hv|hv
    · have he : v ∈ band K y := by rw [← all];exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
      exact (band_mem he).2
    · have := (Multiset.mem_replicate.mp hv).2;omega
  · simp [Multiset.sum_replicate,(ok i).1]
  · rw [sum_add_distrib,all,Fill.pool,total,PositiveBlocks.split]

/-- Counts beyond K are treated as zero, including for the top label c.
Assuming q disjoint double layers below c, the number of long runs is
at most q whenever the final strict inequality holds. -/
theorem upper_stock (hn : 3≤n) (pk : 1≤K) (kc : K≤c) (y : ℕ → ℕ)
    (hy : ∀ i, 1≤i → i<K → y (i+1)≤y i)
    (mass : ∑ i ∈ range (K+1), y i=n*m) (wt : ∑ i ∈ range (K+1), i*y i=c*m)
    (avail : 2*q≤if c-1≤K then y (c-1) else 0)
    (room : n*m+(if c≤K then y c else 0)<2*m+y 0+(n-1)*(q+1)) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=countMultiset K y := by
  let z := fun i => if i≤K then y i else 0
  have down : Down c z := by
    intro i j hi ij jc
    clear jc
    by_cases jk : j≤K
    · rw [show z i=y i by simp [z,show i≤K by omega],show z j=y j by simp [z,jk]]
      induction j,ij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (hy j (by omega) (by omega)).trans (ih (by omega))
    · simp [z,jk]
  have same : band c z=band K y := by
    unfold band
    rw [← sum_subset (range_mono kc) (f:=fun i => Multiset.replicate (z (i+1)) (i+1)) (by
      intro i _ hi
      rw [mem_range] at hi
      simp [z,show ¬i+1≤K by omega])]
    apply sum_congr rfl;intro i hi
    simp [z,show i+1≤K from mem_range.mp hi]
  apply lift y (by omega) mass wt
  rw [← same]
  have act : (band c z).sum=c*m := by rw [same,weight_total,wt]
  apply positive_short hn (by omega) z down act (q:=q) avail
  · rw [same];change (band K y).card+(if c≤K then y c else 0)<_
    have := (mass_total K y).trans mass;omega

/-- If the average number of positive entries per group is at most two,
the original partition exists for every n≥3. -/
theorem two_positive (hn : 3≤n) (pk : 1≤K) (kc : K≤c) (y : ℕ → ℕ)
    (hy : ∀ i, i<K → y (i+1)≤y i)
    (mass : ∑ i ∈ range (K+1), y i=n*m) (wt : ∑ i ∈ range (K+1), i*y i=c*m)
    (room : n*m≤2*m+y 0) :
    ∃ B : Fin m → Bag, (∀ i, IsBlock n K c (B i)) ∧ ∑ i, B i=countMultiset K y := by
  let q := (if c≤K then y c else 0)/2
  apply upper_stock (q:=q) hn pk kc y (fun i _ => hy i) mass wt
  · unfold q;split_ifs
    all_goals first | omega | have le := hy (c-1) (by omega);rw [Nat.sub_add_cancel (by omega)] at le;omega
  · have bd := Nat.mul_le_mul_right (q+1) (show 2≤n-1 by omega)
    have small : (if c≤K then y c else 0) < 2*(q+1) := by unfold q;omega
    omega
end RunCuts
