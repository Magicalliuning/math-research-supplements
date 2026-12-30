import ThabitSieveFrequencies
import ThabitPeriodTail

/-! A rational upper bound on both families of exceptional residue classes. -/
namespace ThabitMixedSeedBudget
open Finset

def linearLower (m : ℕ) := if m < 36 then ThabitSieveFrequencies.orderTable m else 100000

def thirdLower (m : ℕ) : ℕ := if m=2 then 35 else if m=4 then 575 else if m=5 then 540 else
  if m=6 then 1974 else if m < 10 then 5000 else 50000

private theorem finite_sum {a b U : ℕ} {f g : ℕ → ℚ} (ab : a ≤ b) (bu : b ≤ U)
    (first : ∀ m ∈ Ico a b, f m ≤ g m) (tail : ∑ m ∈ Ico b U, f m ≤ 8/512) :
    ∑ m ∈ Ico a U, f m ≤ (∑ m ∈ Ico a b, g m) + 8/512 := by
  rw [← sum_Ico_consecutive f ab bu]
  exact add_le_add (sum_le_sum first) tail

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem numbers : (12620:ℚ)/15180 + (∑ m ∈ Ico 6 512, (3:ℚ)/linearLower m) + 6/512 +
    1/35 + (∑ m ∈ Ico 4 512, (1:ℚ)/thirdLower m) + 8/512 < 199/200 := by decide +kernel

theorem bound {d s : ℕ → ℕ} {U : ℕ} (large : 512 ≤ U)
    (dl : ∀ m ∈ Ico 6 512, linearLower m ≤ d m)
    (sl : ∀ m ∈ Ico 4 512, thirdLower m ≤ s m) (s2 : 35 ≤ s 2)
    (dt : ∀ m ≥ 512, m*(m/2+1) ≤ d m) (st : ∀ m ≥ 512, m*(m/2+1) ≤ 4*s m) :
    (12620:ℚ)/15180 + (∑ m ∈ Ico 6 U, (3:ℚ)/d m) + 1/s 2 + (∑ m ∈ Ico 4 U, (1:ℚ)/s m) < 199/200 := by
  have linearPos : ∀ m ∈ Ico 6 512, 0 < linearLower m := by decide +kernel
  have thirdPos : ∀ m ∈ Ico 4 512, 0 < thirdLower m := by decide +kernel
  have first : (∑ m ∈ Ico 6 U, (3:ℚ)/d m) ≤ (∑ m ∈ Ico 6 512, (3:ℚ)/linearLower m)+6/512 := by
    rw [← sum_Ico_consecutive (fun j => (3:ℚ)/d j) (by decide : 6≤512) large]
    apply add_le_add _ (ThabitPeriodTail.tail_le_six_div d 512 U (by decide) dt)
    apply sum_le_sum; intro m mem
    exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast linearPos m mem) (by exact_mod_cast dl m mem)
  have secondTail := ThabitPeriodTail.tail_le_six_div (fun m => 4*s m) 512 U (by decide) st
  have second : ∑ m ∈ Ico 512 U, (1:ℚ)/s m ≤ 8/512 := by
    have eq : (∑ m ∈ Ico 512 U, (3:ℚ)/((4*s m:ℕ):ℚ)) = (3/4:ℚ)*(∑ m ∈ Ico 512 U, (1:ℚ)/s m) := by
      rw [mul_sum]; apply sum_congr rfl; intro m _; push_cast; ring
    rw [eq] at secondTail; linarith
  have both := finite_sum (a:=4) (b:=512) (U:=U) (f:=fun m => (1:ℚ)/s m) (g:=fun m => (1:ℚ)/thirdLower m)
    (by decide) large (fun m mem => div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast thirdPos m mem) (by exact_mod_cast sl m mem)) second
  have one : (1:ℚ)/s 2 ≤ 1/35 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast s2)
  linarith only [numbers,first,both,one]

#print axioms bound
end ThabitMixedSeedBudget
