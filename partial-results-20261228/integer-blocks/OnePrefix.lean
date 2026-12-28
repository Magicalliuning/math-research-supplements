import Interval
import TaggedBounds

/-!
The positive-support multiplicity-one case of Denewade 2.27.
All multiplicities, including padding, are used at the original block count.
The definitions of the block and the input are those in the OMA statement.
Written with OpenAI Codex.
-/
open Finset DenewadePair
namespace OMA.S_finance_monotone_count_vector_blocks

private theorem positive_stretch_count (v H : ℕ) :
    Multiset.count v (stretch 1 H) = if 0<v ∧ v ≤ H then 1 else 0 := by
  induction H with
  | zero => simp [nil];omega
  | succ h ih =>
    rw [← cat,single,Multiset.count_add,ih,Multiset.count_singleton]
    split_ifs <;> omega

private theorem positive_stretch_sum (H : ℕ) :
    2*(stretch 1 H).sum=H*(H+1) := by
  induction H with
  | zero => simp [nil]
  | succ h ih =>
    rw [← cat,single,Multiset.sum_add,Multiset.sum_singleton]
    nlinarith

theorem multiplicity_one (n K m c : ℕ) (_hn : 2 ≤ n) (hK : 1 ≤ K)
    (hm : 1 ≤ m) (hkc : K ≤ c) (y : ℕ → ℕ)
    (hy : ∀ v, v < K → y (v + 1) ≤ y v)
    (hmass : ∑ v ∈ Finset.range (K + 1), y v = n * m)
    (hweight : ∑ v ∈ Finset.range (K + 1), v * y v = c * m)
    (hthin : y 1 ≤ 1) :
    ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
      ∑ i, blocks i = countMultiset K y := by
  let S := (range (K+1)).filter fun v => 0<v ∧ 0<y v
  have hne : S.Nonempty := by
    by_contra hem
    have hzero : ∑ v ∈ range (K+1), v*y v = 0 := by
      refine sum_eq_zero fun v hv => ?_
      by_cases h : 0<v ∧ 0<y v
      · exact (hem ⟨v,mem_filter.mpr ⟨hv,h⟩⟩).elim
      · rcases (show v=0 ∨ y v=0 by omega) with h|h <;> rw [h] <;> simp
    have hpos := Nat.mul_pos (show 0<c by omega) hm
    omega
  let H := S.max' hne
  have hs : H ∈ S := S.max'_mem hne
  obtain ⟨hr,hpos,hval⟩ := mem_filter.mp hs
  have hHK : H ≤ K := Nat.le_of_lt_succ (mem_range.mp hr)
  have mono (a b : ℕ) (ha : a ≤ b) (hb : b ≤ K) : y b ≤ y a := by
    induction b, ha using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact (hy b (by omega)).trans (ih (by omega))
  have hz := mono 0 H (by omega) hHK
  have hY : countMultiset K y = stretch 1 H + Multiset.replicate (y 0) 0 := by
    apply Multiset.ext.mpr
    intro v
    rw [Multiset.count_add,positive_stretch_count,Multiset.count_replicate]
    by_cases hk : v ≤ K
    · rw [Tagged.inventory_count y hk]
      by_cases h0 : v=0
      · simp [h0]
      rw [if_neg (Ne.symm h0)]
      by_cases hv : v ≤ H
      · have h1 := mono 1 v (by omega) hk
        have h2 := mono v H hv hHK
        rw [if_pos ⟨by omega,hv⟩]
        omega
      · have h3 : y v=0 := by
          by_contra! hn
          have hv' : v ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega⟩
          exact hv (le_max' S v hv')
        simp [hv,h3]
    · have ha : v ∉ countMultiset K y := fun h => hk (Tagged.entryBound h)
      rw [Multiset.count_eq_zero.mpr ha,if_neg (by omega : ¬(0<v ∧ v≤H)),
          if_neg (by omega : 0≠v)]
  have hsize := congrArg Multiset.card hY
  rw [Tagged.inventory_card,hmass,Multiset.card_add,Multiset.card_replicate,
    stretch,seq_size] at hsize
  have hw := congrArg Multiset.sum hY
  rw [Tagged.inventory_sum,hweight,Multiset.sum_add,Multiset.sum_replicate,
    smul_eq_mul,Nat.mul_zero,add_zero] at hw
  have wt : H*(H+1)=2*(m*c) := by
    rw [mul_comm m c,hw,positive_stretch_sum]
  have hlow : 2*m ≤ H+1 := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [wt]
    nlinarith
  obtain ⟨f,hf,ht⟩ := interval_fin n H m c hm hlow (by omega) wt
  rw [show n*m-H=y 0 by omega,← hY] at ht
  refine ⟨f,fun i => ⟨(hf i).1,?_,(hf i).2⟩,ht⟩
  intro v hv
  apply Tagged.entryBound (y:=y)
  rw [← ht]
  exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩

end OMA.S_finance_monotone_count_vector_blocks
