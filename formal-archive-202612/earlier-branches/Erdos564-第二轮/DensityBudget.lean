import Mathlib.Tactic

/-! Density inside a column is at least 1/w. At least a 1/(2w)
fraction of children have density at least 1/(2w). -/
namespace DensityBudget
open Finset

theorem many {V : Type*} (X : Finset V) (a : V → ℕ) (d w : ℕ) (pos : 0 < d)
    (within : ∀ i ∈ X, a i ≤ d) (density : X.card*d ≤ w * ∑ i ∈ X, a i) :
    X.card ≤ 2*w * (X.filter (fun i => d ≤ 2*w * a i)).card := by
  let Y := X.filter (fun i => d ≤ 2*w * a i)
  have total : 2*w * (∑ i ∈ X, a i) ≤ X.card * d + Y.card * (2*w*d) := by
    calc
      _ = ∑ i ∈ X, 2*w * a i := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ X, (d + if d ≤ 2*w * a i then 2*w*d else 0) := by
        apply sum_le_sum
        intro i hi
        split
        · exact le_trans (Nat.mul_le_mul_left _ (within i hi)) (Nat.le_add_left _ _)
        · omega
      _ = _ := by
        rw [sum_add_distrib,← sum_filter]
        simp [Y]
  change X.card ≤ 2*w * Y.card
  apply le_of_mul_le_mul_right _ pos
  nlinarith only [total,density]

theorem keep (d w a H s : ℕ) (good : d ≤ 2*w*a) (retained : a ≤ H*s) :
    d ≤ (w*(2*H))*s := by
  calc
    _ ≤ _ := good
    _ ≤ 2*w*(H*s) := Nat.mul_le_mul_left _ retained
    _ = _ := by ring

def M (m : ℕ) := 2^(20*m)
def H (m : ℕ) := (M m)^m * 2^m

theorem budget (m n : ℕ) (pm : 1 ≤ m) (steps : n ≤ m) :
    (2*(2*H m)^n) * 2^(M m * M m) ≤ 2^(2^(41*m)) := by
  have poly : 1 + n*(1+20*m*m+m) ≤ 2^(40*m) := by
    have cube : m^3 ≤ 2^(m*3) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m)).le _
    calc
      _ ≤ 1 + m*(1+20*m*m+m) := Nat.add_le_add_left (Nat.mul_le_mul_right _ steps) _
      _ ≤ 32*m^3 := by
        have h1 : m ≤ m*m := Nat.le_mul_of_pos_right m pm
        have h2 : m*m ≤ m*m*m := Nat.le_mul_of_pos_right (m*m) pm
        nlinarith
      _ ≤ 2^5 * 2^(m*3) := Nat.mul_le_mul_left 32 cube
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have eqM : M m * M m = 2^(40*m) := by
    unfold M
    rw [← pow_add]
    congr 1
    omega
  have eqH : 2*H m = 2^(1+20*m*m+m) := by
    unfold H M
    rw [← pow_mul,pow_add 2 (1+20*m*m),pow_add 2 1,pow_one,mul_assoc 2]
  have sum : 1+(1+20*m*m+m)*n + 2^(40*m) ≤ 2^(41*m) := by
    rw [mul_comm (1+20*m*m+m)]
    calc
      _ ≤ 2^(40*m) + 2^(40*m) := Nat.add_le_add_right poly _
      _ = 2^(40*m+1) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  rw [eqH,eqM,← pow_mul,← pow_succ',← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rwa [add_comm _ 1]

#print axioms many
#print axioms keep
#print axioms budget
end DensityBudget
