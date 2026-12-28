import ThabitSeedOverlap

/-! Counting the union of seed exceptions after removing the three head overlaps. -/
namespace ThabitOverlapCounting
open Finset Classical
open ThabitSieveCount (DivisorHit hitUnion)
open ThabitMixedSeedCounting (bad)
open ThabitSmoothCompleteEscape (Clear)
open ThabitSeedOverlap (small)
open ThabitPrimeSieve (third)
local notation "linPeriod" => ThabitEarlierDivisors.period
local notation "thirdPeriod" => ThabitThirdSeedPeriods.period

private noncomputable def thirdRows (X m : ℕ) := (range X).filter fun n => n%thirdPeriod m∈({m%thirdPeriod m}:Finset ℕ)

private theorem count {k U : ℕ} (hu : 4*k+40 ≤ U) : let X:=k^2
    (bad X).card  ≤  (small X).card + (∑ m ∈ Ico 8 U, 3*(X/linPeriod m+1)) + ∑ m ∈ Ico 4 U, (X/thirdPeriod m+1) := by
  let X := k^2
  let L := hitUnion X (Ico 8 U)
  let T := (Ico 4 U).biUnion (thirdRows X)
  have sub : bad X ⊆ (small X ∪ L) ∪ T := by
    intro n mem
    obtain ⟨nX,npos,no⟩ := mem_filter.mp mem
    have lt := mem_range.mp nX
    simp only [mem_union]
    by_cases lin : ∃ m, DivisorHit m n
    · obtain ⟨m,hit⟩ := lin
      by_cases early : m<8
      · exact Or.inl (Or.inl (ThabitSeedOverlap.linear_mem lt early hit))
      have sq := ThabitPeriodBound.sq_le_four_mul_of_dvd hit.1 hit.2.1 hit.2.2
      have upper : m<U := by
        by_contra! ge
        have big : 2*k ≤ m := by omega
        have z := Nat.mul_le_mul big big
        dsimp [X] at lt; nlinarith only [sq,z,lt]
      exact Or.inl (Or.inr (mem_biUnion.mpr ⟨m,mem_Ico.mpr ⟨by omega,upper⟩,mem_filter.mpr ⟨nX,ThabitSieveCount.residue_hit hit⟩⟩))
    by_cases seven : 7∣third n
    · exact Or.inl (Or.inl (ThabitSeedOverlap.head_mem_of lt (ThabitMixedSeedHead.of_seven npos seven)))
    by_cases other : ∃ m, 0 < m ∧ m<n ∧ third m∣third n
    · obtain ⟨m,mp,less,hit⟩ := other
      by_cases early : m<4
      · interval_cases m
        · exact Or.inl (Or.inl (ThabitSeedOverlap.head_mem_of lt (ThabitMixedSeedHead.of_first npos hit)))
        · exact Or.inl (Or.inl (ThabitSeedOverlap.third_mem lt npos hit))
        · exact Or.inl (Or.inl (ThabitSeedOverlap.head_mem_of lt (ThabitMixedSeedHead.of_third npos hit)))
      have mb := ThabitThirdSeedPeriods.seed_range mp less hit lt
      have eq := (ThabitThirdSeedPeriods.class_iff mp npos).mp hit
      exact Or.inr (mem_biUnion.mpr ⟨m,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨nX,mem_singleton.mpr eq⟩⟩)
    exact (no ⟨fun m hit => lin ⟨m,hit⟩,seven,fun m mp sm hit => other ⟨m,mp,sm,hit⟩⟩).elim
  have lbound := ThabitSieveCount.card_union_bound X (Ico 8 U)
  have tbound : T.card  ≤  ∑ m ∈ Ico 4 U, (X/thirdPeriod m+1) := by
    apply card_biUnion_le.trans; apply sum_le_sum; intro m _
    simpa only [thirdRows,card_singleton,mul_one] using ThabitClassCount.card_residue_set X (thirdPeriod m) {m%thirdPeriod m}
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left lbound _)) tbound))

private theorem quotient (X p : ℕ) (a : ℚ) (ha : 0  ≤  a) :
    (↑(X/p)+1:ℚ)*a  ≤  (a/p)*X+a := calc
  _  ≤  ((X:ℚ)/p+1)*a := by gcongr; exact Nat.cast_div_le
  _ = _ := by ring

private theorem sum_quotient (X a lo U : ℕ) (d : ℕ → ℕ) :
    (∑ j ∈ Ico lo U, ((a*(X/d j+1):ℕ):ℚ))  ≤  (∑ j ∈ Ico lo U, (a:ℚ)/d j)*X + (a:ℚ)*U := by
  let s := Ico lo U
  have card : (s.card:ℚ)  ≤  U := by exact_mod_cast (show s.card  ≤  U by simp only [s,Nat.card_Ico]; omega)
  calc
    _  ≤  ∑ j ∈ s, ((a:ℚ)/d j*X+a) := by
      apply sum_le_sum; intro j _
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm (a:ℚ) _] using quotient X (d j) (a:ℚ) (by positivity)
    _ = (∑ j ∈ s, (a:ℚ)/d j)*X+(s.card:ℚ)*a := by rw [sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul]
    _  ≤  _ := by rw [mul_comm (a:ℚ) (U:ℚ)]; gcongr

private theorem tail {U : ℕ} (budget : ThabitMixedSeedEstimate.Budget) (ub : 512 ≤ U) :
    (12620:ℚ)/15180+12/1140+12/2292+4/420+(∑ m ∈ Ico 8 U, (3:ℚ)/linPeriod m)+(∑ m ∈ Ico 4 U, (1:ℚ)/thirdPeriod m)  ≤  189/200 := by
  have older := budget U ub
  have split := sum_Ico_consecutive (fun m => (3:ℚ)/linPeriod m) (by decide : 6 ≤ 8) (by omega : 8 ≤ U)
  have finite : (∑ m ∈ Ico 6 8, (3:ℚ)/linPeriod m)=3/linPeriod 6+3/linPeriod 7 := by
    rw [show Ico 6 8=({6,7}:Finset ℕ) by decide]; simp
  rw [finite] at split
  linarith only [split,older,ThabitSeedOverlap.frequency_gain]

set_option maxRecDepth 12000 in
theorem covered (budget : ThabitMixedSeedEstimate.Budget) (k : ℕ) :
    ((bad (k^2)).card:ℚ)  ≤  (189/200:ℚ)*k^2 + 12648 + 4*(4*k+512) := by
  let U := 4*k+512
  let X := k^2
  have c := count (k:=k) (U:=U) (by dsimp [U]; omega)
  have shrunk := ThabitSeedOverlap.small_card X
  have cap : ((bad X).card:ℚ)  ≤  (((X/15180+1)*12620+(X/1140+1)*12+(X/2292+1)*12+(X/420+1)*4 + (∑ m ∈ Ico 8 U, 3*(X/linPeriod m+1)) + ∑ m ∈ Ico 4 U,(X/thirdPeriod m+1):ℕ):ℚ) := by exact_mod_cast (show (bad X).card  ≤  _ from by dsimp only at c; dsimp only [X] at shrunk ⊢; omega)
  have l := sum_quotient X 3 8 U linPeriod
  have r := sum_quotient X 1 4 U thirdPeriod
  have h := quotient X 15180 12620 (by norm_num)
  have h6 := quotient X 1140 12 (by norm_num)
  have h7 := quotient X 2292 12 (by norm_num)
  have h2 := quotient X 420 4 (by norm_num)
  have main := mul_le_mul_of_nonneg_right (tail budget (show 512 ≤ U by dsimp [U]; omega)) (Nat.cast_nonneg X : (0:ℚ) ≤ X)
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,one_mul] at cap l r h h6 h7 h2
  have lim : ((bad X).card:ℚ)  ≤  (189/200:ℚ)*X+12648+4*U := by linarith only [cap,l,r,h,h6,h7,h2,main]
  simpa only [X,U,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using lim

#print axioms covered
end ThabitOverlapCounting
