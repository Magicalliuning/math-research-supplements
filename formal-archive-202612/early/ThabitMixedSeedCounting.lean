import ThabitSmoothCompleteEscape
import ThabitMixedSeedHead
import ThabitThirdSeedPeriods

/-! Explicit covering count for exponents failing at least one whole-seed test. -/
namespace ThabitMixedSeedCounting
open Finset Classical
open ThabitSieveCount (DivisorHit hitUnion)
open ThabitSmoothCompleteEscape (Clear)
open ThabitThirdSeedPeriods (period)
open ThabitPrimeSieve (third)

noncomputable def bad (X : ℕ) : Finset ℕ := (range X).filter fun n => 0 < n ∧ ¬Clear n
private noncomputable def row (X m : ℕ) : Finset ℕ := (range X).filter fun n => n≡m [MOD period m]

private theorem row_card (X m : ℕ) : (row X m).card ≤ X/period m+1 := by
  have z := ThabitClassCount.card_residue_set X (period m) {m%period m}
  have eq : row X m = (range X).filter (fun n => n%period m∈({m%period m}:Finset ℕ)) := by
    ext n
    change (n ∈ (range X).filter (fun i => i % period m = m % period m)) ↔ _
    simp only [mem_filter,mem_singleton]
  rw [eq]; simpa only [card_singleton,mul_one] using z

theorem count {k U : ℕ} (hu : 4*k+40 ≤ U) : let X:=k^2
    (bad X).card ≤ (X/15180+1)*12620 + (∑ m ∈ Ico 6 U, 3*(X/ThabitEarlierDivisors.period m+1)) +
      (X/period 2+1) + ∑ m ∈ Ico 4 U, (X/period m+1) := by
  let X:=k^2
  let A := (range X).filter ThabitMixedSeedHead.head
  let L := hitUnion X (Ico 6 U)
  let T := (Ico 4 U).biUnion (row X)
  have sub : bad X ⊆ ((A ∪ L) ∪ row X 2) ∪ T := by
    intro n mem
    obtain ⟨nX,npos,notclear⟩ := mem_filter.mp mem
    have nlt : n < X := mem_range.mp nX
    simp only [mem_union]
    by_cases lin : ∃ m, DivisorHit m n
    · obtain ⟨m,hit⟩ := lin
      by_cases head : m  <  6
      · exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨nX,ThabitMixedSeedHead.of_linear hit head⟩)))
      have sq := ThabitPeriodBound.sq_le_four_mul_of_dvd hit.1 hit.2.1 hit.2.2
      have mlt : m < U := by
        by_contra! big
        have ge : 2*k ≤ m := by omega
        have z := Nat.mul_le_mul ge ge
        dsimp [X] at nlt
        nlinarith only [sq,z,nlt]
      exact Or.inl (Or.inl (Or.inr (mem_biUnion.mpr ⟨m,mem_Ico.mpr ⟨by omega,mlt⟩,
        mem_filter.mpr ⟨nX,ThabitSieveCount.residue_hit hit⟩⟩)))
    by_cases seven : 7 ∣ third n
    · exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨nX,ThabitMixedSeedHead.of_seven npos seven⟩)))
    by_cases other : ∃ m, 0 < m ∧ m < n ∧ third m ∣ third n
    · obtain ⟨m,mp,less,hit⟩ := other
      have r : n∈row X m := mem_filter.mpr ⟨nX,(ThabitThirdSeedPeriods.class_iff mp npos).mp hit⟩
      by_cases small : m  <  4
      · interval_cases m
        · exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨nX,ThabitMixedSeedHead.of_first npos hit⟩)))
        · exact Or.inl (Or.inr r)
        · exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨nX,ThabitMixedSeedHead.of_third npos hit⟩)))
      have mb := ThabitThirdSeedPeriods.seed_range mp less hit nlt
      exact Or.inr (mem_biUnion.mpr ⟨m,mem_Ico.mpr ⟨by omega,by omega⟩,r⟩)
    exact (notclear ⟨fun m h => lin ⟨m,h⟩,seven,fun m pos lt hit => other ⟨m,pos,lt,hit⟩⟩).elim
  have atr := ThabitMixedSeedHead.count X
  have lr := ThabitSieveCount.card_union_bound X (Ico 6 U)
  have tr : T.card ≤ ∑ m ∈ Ico 4 U,(X/period m+1) := Finset.card_biUnion_le.trans (sum_le_sum fun m _ => row_card X m)
  have cr := Finset.card_le_card sub
  have s1 := card_union_le A L
  have s2 := card_union_le (A∪L) (row X 2)
  have s3 := card_union_le ((A∪L)∪row X 2) T
  change A.card ≤ _ at atr; change L.card ≤ _ at lr
  have c2 := row_card X 2
  change (bad X).card ≤ (X/15180+1)*12620 + (∑ m ∈ Ico 6 U, 3*(X/ThabitEarlierDivisors.period m+1)) + (X/period 2+1) + ∑ m ∈ Ico 4 U, (X/period m+1)
  omega

#print axioms count
end ThabitMixedSeedCounting
