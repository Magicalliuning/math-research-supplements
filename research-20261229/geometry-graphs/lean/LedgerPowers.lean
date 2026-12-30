import LedgerStep

/-! Integer exponential estimates for widths and for the number of singleton codes. -/
noncomputable section
open SimpleGraph Finset FairCube Real
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger

def ell (k : ℕ) := max (k+1) 144

lemma power_line (k m : ℕ) :
    (m:ℝ) ≤ (k+4) + (1/(32*2^k))*2^m := by
  by_cases h : k+5 ≤ m
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    have hh : (j:ℝ)+1 ≤ 2^j := by exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
    rw [pow_add,pow_add]
    push_cast
    field_simp
    linarith only [hh]
  have hh : (m:ℝ) ≤ k+4 := by exact_mod_cast (show m ≤ k+4 by omega)
  exact hh.trans (le_add_of_nonneg_right (by positivity))

lemma enough (k : ℕ) (h : 144 ≤ k) : (2:ℝ)^132*k ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    rw [pow_succ _ k,Nat.cast_succ]
    have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith only [ih,mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2^132)]

lemma code_room (k : ℕ) :
    (2:ℝ)^k+2^132*k ≤ 2^(ell k) := by
  unfold ell
  by_cases h : k ≤ 143
  · rw [max_eq_right (by omega)]
    have hh : (2:ℝ)^k ≤ 2^143 := pow_le_pow_right₀ (by norm_num) h
    have ht : (k:ℝ) ≤ 143 := by exact_mod_cast h
    linarith only [hh,ht]
  rw [max_eq_left (by omega),pow_succ _ k]
  linarith only [enough k (by omega)]

#print axioms power_line
#print axioms code_room

end OMA.S_half_connected_spanning_subgraphs.CutFlower.Ledger
