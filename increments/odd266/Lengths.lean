import OddSupply

/-!
# A266191. A sufficient condition in terms of the total binary length
of the exceptional odd values
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).

No distribution of valuations, pairs or residue classes is stipulated.
The length condition itself is open.
-/

namespace Odd266.Trace
open OMA.S_oeis_a266191

def digits (u : ℕ) := Nat.log 2 u + 1
noncomputable def bits (n M : ℕ) := ∑ u ∈ large n M, digits u

lemma span_length {u d : ℕ} (hu : 0 < u) (h : digits u ≤ 11^d) :
    cost u ≤ 4096 * (d+1) * digits u := by
  let L := Nat.log 4 (u*u) + 2
  have hp : 1 ≤ digits u := Nat.succ_pos _
  have hl : L ≤ 3 * digits u := by
    have ht : u < 2^digits u := Nat.lt_pow_succ_log_self (by decide) _
    have hn : u*u < 4^digits u := by
      rw [show (4 : ℕ) = 2*2 by decide,mul_pow]
      exact Nat.mul_lt_mul_of_lt_of_lt ht ht
    have hlog := Nat.log_lt_of_lt_pow (Nat.mul_pos hu hu).ne' hn
    unfold L
    omega
  have hL : L ≤ 2^(4*d+2) := by
    rw [pow_add,pow_mul]
    have ht : 11^d ≤ 16^d := Nat.pow_le_pow_left (by decide) _
    change L ≤ 16^d * 4
    omega
  have hh := Nat.log_mono_right (b := 2) hL
  rw [Nat.log_pow (by decide)] at hh
  unfold L at hh
  have hspan : span (u*u) ≤ 3 * digits u * (630 * (d+1)) :=
    Nat.mul_le_mul hl (by omega)
  have hx : 4 + 2 * Nat.log 2 u ≤ 6 * digits u := by unfold digits; omega
  unfold cost
  nlinarith [Nat.zero_le (d * digits u)]

lemma weight_length {u d : ℕ} (M : ℕ) (hu : 0 < u) (h : digits u ≤ 11^d) :
    weight M u ≤ 262144 * (d+1)^2 * digits u := by
  have hcost := span_length hu h
  have hsize : cost u ≤ 2^(12+d+4*d) := by
    rw [pow_add,pow_add,pow_mul]
    exact hcost.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left 4096 (show d+1 ≤ 2^d from Nat.lt_two_pow_self))
      (h.trans (Nat.pow_le_pow_left (by decide) _)))
  have hdep : depth u ≤ 12+d+4*d := by
    have he := Nat.log_mono_right (b := 2) hsize
    rwa [Nat.log_pow (by decide)] at he
  have h1 : 1 ≤ (d+1) * digits u := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h2 : 2 * cost u + 2 ≤ 8194 * (d+1) * digits u := by
    rw [mul_assoc] at hcost ⊢
    omega
  have h3 : 2 * (depth u - depth M) + 1 ≤ 25 * (d+1) := by omega
  calc
    weight M u ≤ (8194 * (d+1) * digits u) * (25 * (d+1)) := Nat.mul_le_mul h2 h3
    _ = 204850 * (d+1)^2 * digits u := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem mass_of_bits {n M d : ℕ} (h : bits n M ≤ 11^d) :
    mass n M ≤ 262144 * (d+1)^2 * bits n M := by
  unfold bits at h ⊢
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun u hu => weight_length M (Finset.mem_filter.mp hu).2.1.pos ?_)
  exact (Finset.single_le_sum (f := digits) (fun _ _ => Nat.zero_le _) hu).trans h

/-- In particular, failure of the old small-product hypothesis forces
at least a constant times 11^d/(d+1)^2 exceptional bits at every
sufficiently large scale. -/
theorem small_pairs_of_bits
    (h : ∀ B : ℕ, ∃ d : ℕ, B ≤ d ∧ 3145728 * (d+1)^2 * bits (11^d) (16^d) ≤ 11^d) :
    OMA.R_oeis_a266191_R1_H1_R1.H1 := by
  apply small_pairs
  intro B
  obtain ⟨d,hd,hb⟩ := h B
  have hle : bits (11^d) (16^d) ≤ 11^d :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans hb
  refine ⟨d,hd,(Nat.mul_le_mul_left 12 (mass_of_bits hle)).trans ?_⟩
  rw [← mul_assoc,← mul_assoc]
  exact hb

end Odd266.Trace
