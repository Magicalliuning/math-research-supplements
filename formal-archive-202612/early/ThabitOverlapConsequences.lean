import ThabitOverlapCounting
import ThabitGlobalCounting

/-! The overlap savings exceed the finite-wheel upper bound on simultaneous
primality. A positive proportion escapes all whole seeds and has a divisor sum
with a prime factor greater than three. -/
namespace ThabitOverlapConsequences
open Finset Classical ArithmeticFunction
open ThabitSmoothCompleteEscape (Clear)
open ThabitLogarithmicEscape (product)
open ThabitSmoothDivisorSums (Smooth)
open ThabitMixedSeedAllCutoffs (survivors)
open ThabitMixedSeedCounting (bad)
open ThabitIntervalSieve (Triple)

noncomputable def failures (N : ℕ) := (range N).filter fun n => 64 ≤ n ∧ Clear n ∧ ¬Smooth (sigma 1 (product n))

theorem survivors_lower (budget : ThabitMixedSeedEstimate.Budget) (N : ℕ) :
    11*N  ≤  200*(survivors N).card + 3222*N.sqrt + 2939400 := by
  let k := N.sqrt
  have le : k^2 ≤ N := by simpa [k,pow_two] using Nat.sqrt_le N
  have next : N<(k+1)^2 := by simpa [k,pow_two] using Nat.lt_succ_sqrt N
  have sub : range (k^2) ⊆ ({0} ∪ survivors N) ∪ bad (k^2) := by
    intro n mem
    have lt := mem_range.mp mem
    by_cases pos : 0<n
    · by_cases h : Clear n
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),pos,h⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem,pos,h⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr (by omega)))
  have part := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  simp only [card_range,card_singleton] at part
  have pq : (k:ℚ)^2  ≤  1+(survivors N).card+(bad (k^2)).card := by exact_mod_cast part
  have up : N ≤ k^2+2*k := by nlinarith only [next]
  have uq : (N:ℚ) ≤ (k:ℚ)^2+2*k := by exact_mod_cast up
  have count := ThabitOverlapCounting.covered budget k
  exact_mod_cast (show (11:ℚ)*N ≤ 200*(survivors N).card+3222*k+2939400 by linarith only [pq,uq,count])

theorem failures_lower (budget : ThabitMixedSeedEstimate.Budget) : ∃ M, ∀ N ≥ M,
    2*N  ≤  200*(failures N).card+3222*N.sqrt+2952200 := by
  obtain ⟨M,wheel⟩ := ThabitGlobalCounting.eventually_below_nine_over_two_hundred
  refine ⟨M,fun N large => ?_⟩
  let T := (range N).filter fun n => 7<n ∧ Triple n
  have t := wheel N large T (fun _ mem => (mem_range.mp (mem_filter.mp mem).1).le) (fun _ mem => (mem_filter.mp mem).2)
  have sub : survivors N ⊆ (range 64 ∪ T) ∪ failures N := by
    intro n mem
    obtain ⟨lt,_,h⟩ := mem_filter.mp mem
    by_cases early : n<64
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr early))
    by_cases yes : Triple n
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨lt,by omega,yes⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨lt,by omega,h,fun sm => yes ((ThabitSmoothCompleteEscape.pointwise (by omega) h).mpr sm)⟩)
  have card := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  simp only [card_range] at card
  have sc := survivors_lower budget N
  omega

theorem unbounded (budget : ThabitMixedSeedEstimate.Budget) (B : ℕ) :
    ∃ n>B, 64 ≤ n ∧ Clear n ∧ ¬Smooth (sigma 1 (product n)) := by
  obtain ⟨M,bnd⟩ := failures_lower budget
  let k := B+M+3000000
  have sq : M ≤ k^2 := by dsimp [k]; nlinarith only [Nat.zero_le ((B+M)^2),Nat.zero_le B,Nat.zero_le M]
  have bound := bnd (k^2) sq
  rw [Nat.sqrt_eq'] at bound
  by_contra! none
  have sub : failures (k^2) ⊆ range (B+1) := by
    intro n mem
    obtain ⟨_,early,h,miss⟩ := mem_filter.mp mem
    apply mem_range.mpr; by_contra! big
    exact miss (none n (by omega) early h)
  have card := card_le_card sub
  rw [card_range] at card
  dsimp [k] at bound
  nlinarith only [bound,card,Nat.zero_le ((B+M)^2),Nat.zero_le B,Nat.zero_le M]

#print axioms failures_lower
#print axioms unbounded
end ThabitOverlapConsequences
