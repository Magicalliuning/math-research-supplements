import ThabitMixedSeedCounting

/-! A positive lower density along square cutoffs survives every smaller whole
linear and third seed simultaneously. It supplies unbounded candidates for the
unrestricted smooth divisor-sum reformulation. -/
namespace ThabitMixedSeedEstimate
open Finset Classical
open ThabitMixedSeedCounting (bad)
local notation "thirdPeriod" => ThabitThirdSeedPeriods.period
open ThabitEarlierDivisors (period)
open ThabitSmoothCompleteEscape (Clear)
open ThabitSmoothDivisorSums (Smooth)
open ThabitLogarithmicEscape (product)
open ThabitIntervalSieve (Triple)
open ArithmeticFunction

def Budget : Prop := ∀ U ≥ 512,
    (12620:ℚ)/15180 + (∑ m ∈ Ico 6 U, (3:ℚ)/period m) + 1/thirdPeriod 2 +
    (∑ m ∈ Ico 4 U, (1:ℚ)/thirdPeriod m) < 199/200

private theorem quotient (X p : ℕ) (a : ℚ) (ha : 0 ≤ a) :
    (↑(X/p)+1:ℚ)*a ≤ (a/p)*X+a := calc
  _ ≤ ((X:ℚ)/p+1)*a := by gcongr; exact Nat.cast_div_le
  _ = _ := by ring

private theorem sum_quotient (X a lo U : ℕ) (d : ℕ → ℕ) :
    (∑ j ∈ Ico lo U, ((a*(X/d j+1):ℕ):ℚ)) ≤ (∑ j ∈ Ico lo U, (a:ℚ)/d j)*X + (a:ℚ)*U := by
  let s := Ico lo U
  have card : (s.card:ℚ) ≤ U := by exact_mod_cast (show s.card ≤ U by simp only [s,Nat.card_Ico]; omega)
  calc
    _ ≤ ∑ j ∈ s, ((a:ℚ)/d j*X+a) := by
      apply sum_le_sum; intro j _
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm (a:ℚ) _] using quotient X (d j) (a:ℚ) (by positivity)
    _ = (∑ j ∈ s, (a:ℚ)/d j)*X+(s.card:ℚ)*a := by rw [sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul]
    _ ≤ _ := by rw [mul_comm (a:ℚ) (U:ℚ)]; gcongr

set_option maxRecDepth 12000 in
theorem covered (budget : Budget) (k : ℕ) : ((bad (k^2)).card:ℚ) ≤ (199/200:ℚ)*k^2+12621+4*(4*k+512) := by
  let U := 4*k+512
  let X := k^2
  have c := ThabitMixedSeedCounting.count (k:=k) (U:=U) (by dsimp [U]; omega)
  have cc : ((bad X).card:ℚ) ≤ (((X/15180+1)*12620 + (∑ m ∈ Ico 6 U, 3*(X/period m+1)) +
    (X/thirdPeriod 2+1) + ∑ m ∈ Ico 4 U, (X/thirdPeriod m+1) : ℕ):ℚ) := by exact_mod_cast c
  have h := quotient X 15180 12620 (by norm_num)
  have l := sum_quotient X 3 6 U period
  have h2 := quotient X (thirdPeriod 2) 1 (by norm_num)
  have r := sum_quotient X 1 4 U thirdPeriod
  have main := budget U (by dsimp [U]; omega)
  have z := mul_le_mul_of_nonneg_right main.le (Nat.cast_nonneg X : (0:ℚ) ≤ X)
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,one_mul,mul_one] at cc l r h2
  have lim : ((bad X).card:ℚ) ≤ (199/200:ℚ)*X+12621+4*U := by
    linarith only [cc,l,r,h,h2,z]
  simpa only [X,U,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using lim

theorem unbounded (budget : Budget) (B : ℕ) : ∃ n>B, Clear n ∧ (Triple n ↔ Smooth (sigma 1 (product n))) := by
  let k := B+20000
  let X := k^2
  by_contra none
  have sub : range X ⊆ range (B+65) ∪ bad X := by
    intro n hn
    by_cases early : n<B+65
    · exact mem_union.mpr (Or.inl (mem_range.mpr early))
    apply Finset.mem_union.mpr
    right
    apply mem_filter.mpr; refine ⟨hn,by omega,?_⟩
    intro c; exact none ⟨n,by omega,c,ThabitSmoothCompleteEscape.pointwise (by omega) c⟩
  have lower : X ≤ B+65+(bad X).card := by simpa only [card_range] using (card_le_card sub).trans (card_union_le _ _)
  have lowerQ : (X:ℚ) ≤ B+65+(bad X).card := by exact_mod_cast lower
  have size : 200*(B+65+12621+4*(4*k+512)) < X := by dsimp [X,k]; ring_nf; omega
  have sizeQ : (200:ℚ)*(B+65+12621+4*(4*k+512)) < X := by exact_mod_cast size
  have cap := covered budget k
  change ((bad X).card:ℚ) ≤ (199/200:ℚ)*(k:ℚ)^2+12621+4*(4*k+512) at cap
  have xx : (X:ℚ)=(k:ℚ)^2 := by simp [X]
  linarith only [lowerQ,sizeQ,cap,xx]

#print axioms covered
#print axioms unbounded
end ThabitMixedSeedEstimate
