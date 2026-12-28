import ThabitEarlierDivisors
import ThabitPeriodBound
import ThabitClassCount

/-! Earlier whole Thabit divisors, their applicable indices and the finite union bound. -/
namespace ThabitSieveCount

open ThabitNumber (thabitNumber)
open ThabitEarlierDivisors (period collisions)
open ThabitClassCount (Hit)
open Finset

/-- Only earlier indices giving a proper comparison, excluding the two target indices. -/
def DivisorHit (m n : ℕ) : Prop :=
  0 < m ∧ m+1 < n ∧ (thabitNumber m ∣ thabitNumber (n-1) ∨
  thabitNumber m ∣ thabitNumber n ∨ thabitNumber m ∣ 9*2^(2*n-1)-1)

/-- Any whole-number divisor produces one of three congruences on the global index. -/
theorem residue_hit {m n : ℕ} (h : DivisorHit m n) : Hit m (period m) n := by
  obtain ⟨_, hmn, hd⟩ := h
  let t := n-m
  have he : m+t=n := Nat.add_sub_of_le (by omega)
  have ht : 2 ≤ t := by dsimp [t]; omega
  have hc := collisions m ht
  dsimp only at hc
  rw [he] at hc
  rcases hd with h | h | h
  · right; left
    have e := (Nat.modEq_zero_iff_dvd.mpr (hc.1.mp h)).add_left (m+1)
    simpa only [show m+1+(t-1)=n by omega, Nat.add_zero] using e
  · left
    have e := (Nat.modEq_zero_iff_dvd.mpr (hc.2.1.mp h)).add_left m
    simpa only [he, Nat.add_zero] using e
  · right; right
    have e := (Nat.modEq_zero_iff_dvd.mpr (hc.2.2.mp h)).add_left (2*m+1)
    simpa only [show 2*m+1+(2*t-1)=2*n by omega, Nat.add_zero] using e

/-- Union of the congruence tests for a finite set of possible divisors. -/
noncomputable def hitUnion (X : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion fun m => (range X).filter (Hit m (period m))

/-- The union bound retains the endpoint error once per modulus. -/
theorem card_union_bound (X : ℕ) (S : Finset ℕ) :
    (hitUnion X S).card ≤ ∑ m ∈ S, 3*(X / period m + 1) := by
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m _ =>
    ThabitClassCount.card_three_classes X (period m) m)

/-- For indices below `X`, only `sqrt(4X)` values of `m` can actually hit. -/
theorem relevant_index {m n X : ℕ} (h : DivisorHit m n) (hn : n < X) : m ≤ (4*X).sqrt := by
  obtain ⟨hm,hmn,hd⟩ := h
  apply Nat.le_sqrt.mpr
  have he := ThabitPeriodBound.sq_le_four_mul_of_dvd hm hmn hd
  rw [pow_two] at he
  omega

private theorem fifth_to_first {n : ℕ} (h : Hit 5 36 n) : Hit 1 4 n := by
  rcases h with h|h|h
  · left; exact (h.of_dvd (by decide : 4 ∣ 36)).trans (by decide : 5 ≡ 1 [MOD 4])
  · right; left; exact (h.of_dvd (by decide : 4 ∣ 36)).trans (by decide : 5+1 ≡ 1+1 [MOD 4])
  · have e := h.of_dvd (by decide : 2 ∣ 36)
    change (2*n)%2=11%2 at e; omega

/-- Finite arithmetic input to the covering estimate for the first five indices. -/
def HeadPeriods : Prop := period 1=4 ∧ period 2=10 ∧ period 3=11 ∧ period 4=23 ∧ period 5=36

private theorem initial_hit {m n : ℕ} (h : DivisorHit m n) (hm : m<6) (hh : HeadPeriods) :
    ThabitClassCount.headHit n := by
  have e := residue_hit h
  have hpos := h.1
  obtain ⟨h1,h2,h3,h4,h5⟩ := hh
  unfold ThabitClassCount.headHit
  interval_cases m
  · exact Or.inl (h1 ▸ e)
  · exact Or.inr (Or.inl (h2 ▸ e))
  · exact Or.inr (Or.inr (Or.inl (h3 ▸ e)))
  · exact Or.inr (Or.inr (Or.inr (h4 ▸ e)))
  · exact Or.inl (fifth_to_first (h5 ▸ e))

open Classical in
/-- The first five divisors share a short period. All later divisors contribute an
endpoint error once each, up to the square-root cutoff. -/
theorem card_hits_le (X U : ℕ) (hU : (4*X).sqrt < U) (hh : HeadPeriods) :
    ((range X).filter fun n => ∃ m, DivisorHit m n).card ≤
      (X/5060+1)*3780 + ∑ m ∈ Ico 6 U, 3*(X/period m+1) := by
  let A := (range X).filter ThabitClassCount.headHit
  let B := hitUnion X (Ico 6 U)
  have incl : ((range X).filter fun n => ∃ m, DivisorHit m n) ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hnX,m,hm⟩ := Finset.mem_filter.mp hn
    by_cases he : m<6
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hnX, initial_hit hm he hh⟩))
    · have hc := relevant_index hm (Finset.mem_range.mp hnX)
      apply Finset.mem_union.mpr; right
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Ico.mpr ⟨by omega,by omega⟩,
        Finset.mem_filter.mpr ⟨hnX,residue_hit hm⟩⟩
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le A B).trans
    (Nat.add_le_add (ThabitClassCount.card_initial_classes X) (card_union_bound X (Ico 6 U))))

#print axioms card_hits_le
#print axioms residue_hit
#print axioms card_union_bound
#print axioms relevant_index

end ThabitSieveCount
