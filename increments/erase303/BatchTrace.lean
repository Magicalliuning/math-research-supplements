import Batch
import CrossTrace
/-! A genuine two-window certificate with one shared blocker.
Liuning Peng (Magicalliuning), with OpenAI Codex. -/
open OMA.S_oeis_a303462 Erasure Suffix303
namespace Trace303

theorem two_opportunities :
    Chance 41 14 ∧ Chance 50 20 ∧ phase 14 = 0 ∧ phase 20 = 1 ∧
    pending 41 12 (phase 14) = {40} ∧ pending 50 12 (phase 20) = {40} ∧
    41 ∉ stock 12 ∧ 50 ∉ stock 12 := by
  have c1 : Chance 41 14 := by
    have l : (word 41).length < cut 14 := by
      unfold cut stream;rw [known_prefix (by decide)];decide +kernel
    refine ⟨l,(slot_iff (good _).1.2.2 l).mp ?_⟩
    rw [←fits_iff (good _).1.2.2,known_prefix (by decide)]
    decide +kernel
  have c2 : Chance 50 20 := by
    have l : (word 50).length < cut 20 := by
      unfold cut stream;rw [known_prefix (by decide)];decide +kernel
    refine ⟨l,(slot_iff (good _).1.2.2 l).mp ?_⟩
    rw [←fits_iff (good _).1.2.2,known_prefix (by decide)]
    decide +kernel
  refine ⟨c1,c2,?_,?_,?_,?_,?_,?_⟩
  · unfold phase cut stream;rw [known_prefix (by decide)];decide +kernel
  · unfold phase cut stream;rw [known_prefix (by decide)];decide +kernel
  · rw [read_ok c1 rfl,known_prefix (by decide),known_prefix (by decide)]
    decide +kernel
  · rw [read_ok c2 rfl,known_prefix (by decide),known_prefix (by decide)]
    decide +kernel
  · unfold stock;rw [known_prefix (by decide)];decide +kernel
  · unfold stock;rw [known_prefix (by decide)];decide +kernel

/-- Only two windows and the inventory at 12 are used in this deduction.
No term at either tested cut is prescribed. -/
theorem pair_test {i k B N m n x : ℕ} (order : B ≤ i ∧ i < k ∧ k < N)
    (hm : 0 < m) (hn : 0 < n) (cm : Chance m i) (cn : Chance n k)
    (pm : pending m B (phase i) = {x}) (pn : pending n B (phase k) = {x}) :
    ∃ j < N, a (j+1) = m ∨ a (j+1) = n := by
  refine batch_hit (T:=fun t => t=m ∨ t=n) (B:=B) (C:={i,k}) (R:={x}) ?_
  constructor
  · simp [show i ≠ k by omega]
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl
  · refine ⟨by omega,by omega,m,.inl rfl,hm,cm,?_⟩
    intro y hy
    by_cases used : y ∈ stock B
    · exact .inl used
    · exact .inr (.inr (pm ▸ (show y ∈ pending m B (phase j) from Finset.mem_sdiff.mpr ⟨hy,used⟩)))
  · refine ⟨by omega,by omega,n,.inr rfl,hn,cn,?_⟩
    intro y hy
    by_cases used : y ∈ stock B
    · exact .inl used
    · exact .inr (.inr (pn ▸ (show y ∈ pending n B (phase j) from Finset.mem_sdiff.mpr ⟨hy,used⟩)))

theorem forced_by_21 : ∃ j < 21, a (j+1) = 41 ∨ a (j+1) = 50 := by
  obtain ⟨c1,c2,_,_,p,q,_⟩ := two_opportunities
  exact pair_test (by decide) (by decide) (by decide) c1 c2 p q
end Trace303
#print axioms Trace303.two_opportunities
#print axioms Trace303.pair_test
#print axioms Trace303.forced_by_21
