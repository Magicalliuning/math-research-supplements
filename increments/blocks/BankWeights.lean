import ExchangeBank
/-! Complete sequences with small jumps followed by linearly increasing
jumps. The small jumps use binary place values. Liuning Peng with
OpenAI Codex. -/

namespace ExchangeBank
open Finset
variable {a r i : ℕ}

def jumps (a i : ℕ) : ℕ := if i < a then 2^i else 2^a*(i-a+1)

lemma at_tail (a i : ℕ) : jumps a (a+i) = 2^a*(i+1) := by
  simp [jumps]

lemma ordered_jumps (a : ℕ) : Monotone (jumps a) := by
  intro i j h
  unfold jumps
  by_cases b : i < a
  · rw [if_pos b]
    split
    · exact Nat.pow_le_pow_right (by decide) h
    · exact (Nat.pow_le_pow_right (by decide : 0 < 2) b.le).trans
        (Nat.le_mul_of_pos_right _ (by omega))
  · rw [if_neg b,if_neg (by omega)]
    exact Nat.mul_le_mul_left _ (by omega)

lemma binary (i : ℕ) (bound : i ≤ a) :
    (∑ j ∈ range i, jumps a j)+1 = 2^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,jumps,if_pos (show i < a by omega),pow_succ]
    have := ih (by omega)
    omega

theorem complete_jumps (a i : ℕ) :
    jumps a i ≤ (∑ j ∈ range i, jumps a j)+1 := by
  by_cases small : i<a
  · rw [binary _ small.le,jumps,if_pos small]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
    rw [at_tail,sum_range_add]
    have h := binary a (le_refl a)
    have t : d*(2^a) ≤ ∑ j ∈ range d, jumps a (a+j) := by
      calc
        _ = ∑ _ ∈ range d, 2^a := by simp
        _ ≤ _ := sum_le_sum fun j _ => by
          rw [at_tail];exact Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_add,mul_one,mul_comm (2^a) d]
    omega

theorem capacity (a r : ℕ) :
    2*((∑ i ∈ range (a+r), jumps a i)+1)=2^a*(2+r*(r+1)) := by
  induction r with
  | zero => rw [add_zero,binary _ le_rfl];ring
  | succ r ih =>
    rw [← add_assoc,sum_range_succ,at_tail]
    nlinarith only [ih]

theorem last_bound (pos : 0 < r) (hi : i < a+r) :
    (i+1)*2^a + jumps a i ≤ (a+2*r)*2^a := by
  have h := ordered_jumps a (show i ≤ a+(r-1) by omega)
  rw [at_tail,show r-1+1 = r by omega,mul_comm (2^a)] at h
  have e := Nat.add_le_add (Nat.mul_le_mul_right (2^a) (show i+1 ≤ a+r by omega)) h
  rw [← Nat.add_mul,show a+r+r=a+2*r by omega] at e
  exact e
end ExchangeBank
