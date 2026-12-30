import SevenEight
import Nine
import NineTrade

/-!
All integer targets through nine, for n≥3. A larger ambient support
with zero multiplicity is used internally and removed at the end.
Liuning Peng with OpenAI Codex and the earlier Antigravity drafts.
-/
namespace SmallTargets
open Finset OMA.S_finance_monotone_count_vector_blocks
variable {m K c n : ℕ}

lemma pad_right (kc : K≤c) (y : ℕ → ℕ) (hy : ∀ i, i<K → y (i+1)≤y i)
    (mass : ∑ i ∈ range (K+1), y i=n*m)
    (wt : ∑ i ∈ range (K+1), i*y i=c*m)
    (theoremAtTop : ∀ z : ℕ → ℕ, (∀ i, i<c → z (i+1)≤z i) →
      ∑ i ∈ range (c+1), z i=n*m → ∑ i ∈ range (c+1), i*z i=c*m →
      ∃ G : Fin m → Multiset ℕ, (∀ i, IsBlock n c c (G i)) ∧ ∑ i, G i=countMultiset c z) :
    ∃ F : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (F i)) ∧ ∑ i, F i=countMultiset K y := by
  let z (i : ℕ) := if i≤K then y i else 0
  have sub : range (K+1) ⊆ range (c+1) := range_mono (by omega)
  have down (i) (_hi : i<c) : z (i+1)≤z i := by
    by_cases ik : i<K
    · simpa [z,show i+1≤K by omega,show i≤K by omega] using hy i ik
    · simp [z,show ¬i+1≤K by omega]
  have same {M : Type} [AddCommMonoid M] (g : ℕ → ℕ → M) (gz : ∀ i, g i 0=0) :
      ∑ i ∈ range (c+1), g i (z i)=∑ i ∈ range (K+1), g i (y i) := by
    rw [← sum_subset sub (f:=fun i => g i (z i)) (by
      intro i _ hi
      rw [mem_range] at hi
      rw [show z i=0 by simp [z,show ¬i≤K by omega],gz])]
    exact sum_congr rfl fun i hi => by
      have := mem_range.mp hi
      rw [show z i=y i by simp [z,show i≤K by omega]]
  obtain ⟨F,ok,all⟩ := theoremAtTop z down
    ((same (fun _ j => j) (fun _ => rfl)).trans mass)
    ((same (· * ·) (fun _ => mul_zero _)).trans wt)
  have cover : ∑ i, F i=countMultiset K y :=
    all.trans (same (fun i j => Multiset.replicate j i) (by simp))
  refine ⟨F,fun i => ⟨(ok i).1,?_,(ok i).2.2⟩,cover⟩
  intro v hv
  have h : v ∈ countMultiset K y := by
    rw [← cover];exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hv⟩
  obtain ⟨i,hi,e⟩ := Multiset.mem_sum.mp h
  have := mem_range.mp hi
  have := (Multiset.mem_replicate.mp e).2
  omega

theorem through_nine :
    ∀ n K m c : ℕ, 3 ≤ n → 1 ≤ K → 1 ≤ m → K ≤ c → c ≤ 9 →
    ∀ y : ℕ → ℕ, (∀ i, i<K → y (i+1)≤y i) →
      ∑ i ∈ range (K+1), y i=n*m →
      ∑ i ∈ range (K+1), i*y i=c*m →
      ∃ F : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (F i)) ∧ ∑ i, F i=countMultiset K y := by
  intro n K m c hn hk hm kc cn y hy mass wt
  by_cases lo : c≤2*n
  · exact Savings.twice n K m c (by omega) hk hm kc lo y hy mass wt
  have cases : n=3 ∨ n=4 := by omega
  rcases cases with rfl|rfl
  · apply pad_right kc y hy mass wt
    have r : c=7 ∨ c=8 ∨ c=9 := by omega
    rcases r with rfl|rfl|rfl
    · exact SevenEight.solve_L7_n3 m
    · exact SevenEight.solve_L8_n3 m
    · exact Nine.solve_L9_n3 m
  · have h : c=9 := by omega
    subst c;exact Savings.Nine.size_four hk hm kc y hy mass wt
end SmallTargets
