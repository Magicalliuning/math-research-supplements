import PrefixCounts

/-!
# Logarithmically few quiet widths in any counterexample

Liuning Peng (Magicalliuning), with OpenAI Codex.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Count cutoffs, not term indices. -/
def countQuiet (k n : ℕ) := ((Finset.range n).filter (Quiet k)).card

theorem count_mono (k : ℕ) : Monotone (countQuiet k) := by
  intro i j h
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem count_add (k n t : ℕ) : countQuiet k (n+t) ≤ countQuiet k n+t := by
  unfold countQuiet
  rw [Finset.range_add,Finset.filter_union]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem step_no (k n : ℕ) (h : ¬Quiet k n) : countQuiet k (n+1) = countQuiet k n := by
  unfold countQuiet
  rw [Finset.range_add,Finset.filter_union]
  have e : (Finset.filter (Quiet k) ({n} : Finset ℕ)) = ∅ := by
    ext x; simp; rintro rfl;exact h
  simp only [Finset.range_one,Finset.map_singleton,addLeftEmbedding_apply,Nat.add_zero,e,Finset.union_empty]

def growthFactor (k : ℕ) : ℝ := 1+1/(10:ℝ)^(k+1)

theorem one_le_factor (k : ℕ) : 1 ≤ growthFactor k := by
  exact le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 1/10^(k+1))

theorem double_factor (k : ℕ) : 2 ≤ growthFactor k ^ (10^(k+1)) := by
  have e := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(10:ℝ)^(k+1) by
    exact (by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)) (10^(k+1))
  unfold growthFactor
  apply le_trans _ e
  push_cast
  rw [mul_one_div,div_self (by positivity)]
  norm_num

/-- Overlapping bad intervals are paid for at most once per k+1 indices. -/
theorem account {k : ℕ}
    (cost : ∀ n, Quiet k (n+k) → (dictionary (n+k+1)).card +
       (dictionary n).card ≤ 10^(k+1)*(dictionary n).card)
    (N : ℕ) :
    growthFactor k ^ (countQuiet k N/(k+1)) * (dictionary N).card ≤ (10:ℝ)^N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases tiny : N ≤ k
    · have c := Finset.card_filter_le (Finset.range N) (Quiet k)
      rw [Finset.card_range] at c
      have h : countQuiet k N < k+1 := lt_of_le_of_lt c (by omega)
      rw [Nat.div_eq_of_lt h,pow_zero,one_mul]
      have upper : (dictionary N).card ≤ 10^N := by
        simpa [dictionary] using Finset.card_filter_le (Finset.range (10^N)) PrefixValue
      exact_mod_cast upper
    let t := N-(k+1)
    have eq : N = t+k+1 := by unfold t;omega
    by_cases h : Quiet k (t+k)
    · have price : ((dictionary N).card:ℝ) + (dictionary t).card ≤
          (10:ℝ)^(k+1)*(dictionary t).card := by
        rw [eq]; exact_mod_cast cost t h
      have decrease : growthFactor k * (dictionary N).card ≤
          (10:ℝ)^(k+1)*(dictionary t).card := by
        have a : (1/(10:ℝ)^(k+1)) * (dictionary N).card ≤ (dictionary t).card := by
          rw [one_div,inv_mul_le_iff₀ (by positivity)]
          linarith
        unfold growthFactor
        rw [add_mul,one_mul]
        linarith
      have c : countQuiet k N ≤ countQuiet k t + (k+1) := by
        rw [eq,Nat.add_assoc];exact count_add _ _ _
      have step : countQuiet k N/(k+1) ≤ countQuiet k t/(k+1)+1 := by
        have hdiv := Nat.div_le_div_right (c:=k+1) c
        rwa [Nat.add_div_right _ (by omega)] at hdiv
      calc
        _ ≤ growthFactor k ^ (countQuiet k t/(k+1)+1) * (dictionary N).card :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_factor k) step) (Nat.cast_nonneg _)
        _ = growthFactor k ^ (countQuiet k t/(k+1)) * (growthFactor k * (dictionary N).card) := by
          rw [pow_succ,mul_assoc]
        _ ≤ growthFactor k ^ (countQuiet k t/(k+1)) *
            (10^(k+1)*(dictionary t).card) :=
          mul_le_mul_of_nonneg_left decrease (pow_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans (one_le_factor k)) _)
        _ = (growthFactor k ^ (countQuiet k t/(k+1)) * (dictionary t).card) * 10^(k+1) := by ring
        _ ≤ 10^t*10^(k+1) := mul_le_mul_of_nonneg_right (ih t (by omega)) (by positivity)
        _ = 10^N := by rw [←pow_add,←Nat.add_assoc,←eq]
    · have bound : ((dictionary (t+k+1)).card:ℝ) ≤ 10*(dictionary (t+k)).card := by
        exact_mod_cast (show (dictionary (t+k+1)).card ≤ 10*(dictionary (t+k)).card by
          simpa using prefix_cap (t+k) 1)
      rw [eq,step_no k _ h,pow_succ]
      calc
        _ ≤ growthFactor k ^ (countQuiet k (t+k)/(k+1)) * (10*(dictionary (t+k)).card) :=
          mul_le_mul_of_nonneg_left bound (pow_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans (one_le_factor k)) _)
        _ = growthFactor k ^ (countQuiet k (t+k)/(k+1)) * (dictionary (t+k)).card * 10 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (ih (t+k) (by omega)) (by norm_num)

theorem log_limit {m : ℕ} (hm : 0 < m) (miss : ∀ i, 1 ≤ i → a i ≠ m) (N : ℕ) :
    let k := guardWidth m
    countQuiet k N < (Nat.log 2 (300*(2*N+3)^2)+1)*10^(k+1)*(k+1) := by
  let k := guardWidth m
  let q := 2*N+3
  have s : 10^(2*q) ≤ 300*q^2*(dictionary (2*q)).card :=
    (size_bound (by unfold q;omega : 2 ≤ q) (show Odd q from ⟨N+1,by unfold q;omega⟩)).trans
      (Nat.mul_le_mul_left _ (Finset.card_le_card (level_in_dict _)))
  have lower : (10:ℝ)^(2*q) ≤ (300:ℝ)*q^2*(dictionary (2*q)).card := by exact_mod_cast s
  let a := countQuiet k (2*q)/(k+1)
  let b := a/10^(k+1)
  have div : b*10^(k+1) ≤ a := Nat.div_mul_le_self _ _
  have pow : (2:ℝ)^b ≤ growthFactor k ^ a := by
    refine (pow_le_pow_left₀ (by norm_num) (double_factor k) b).trans ?_
    rw [←pow_mul,mul_comm]
    exact pow_le_pow_right₀ (one_le_factor k) div
  have both : (2:ℝ)^b ≤ (300:ℝ)*q^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (10:ℝ)^(2*q) by positivity)
    calc
      _ ≤ 2^b * (300*q^2*(dictionary (2*q)).card : ℝ) :=
        mul_le_mul_of_nonneg_left lower (by positivity)
      _ = 300*q^2*((2:ℝ)^b*(dictionary (2*q)).card) := by ring
      _ ≤ 300*q^2*(growthFactor k^a*(dictionary (2*q)).card) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pow (by positivity)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (account (penalty hm miss) (2*q)) (by positivity)
  have blog : b ≤ Nat.log 2 (300*q^2) :=
    Nat.le_log_of_pow_le (by decide) (by exact_mod_cast both)
  have small : a < (Nat.log 2 (300*q^2)+1)*10^(k+1) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (show b < _ from Nat.lt_succ_of_le blog)
  have last := (Nat.div_lt_iff_lt_mul (show 0 < k+1 by omega)).mp small
  exact lt_of_le_of_lt (count_mono k (show N ≤ 2*q by unfold q;omega)) last

end
end Suffix303
#print axioms Suffix303.log_limit

namespace Suffix303

/-- One cutoff per guard width suffices, with a bound independent of
which number of that width one wants to hit. -/
theorem width_cover {k N : ℕ}
    (many : (Nat.log 2 (300*(2*N+3)^2)+1)*10^(k+1)*(k+1) ≤ countQuiet k N)
    (m : ℕ) (hm : 0 < m) (hw : guardWidth m = k) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  by_contra! miss
  have e := log_limit hm miss N
  dsimp only at e
  rw [hw] at e
  exact e.not_ge many

theorem one_cutoff_suffices
    (test : ∀ k ≥ 2, ∃ N : ℕ,
      (Nat.log 2 (300*(2*N+3)^2)+1)*10^(k+1)*(k+1) ≤ countQuiet k N) :
    OMA.S_oeis_a303462.Target := by
  apply OMA.R_oeis_a303462_R1.main OMA.solution
  intro m hm
  have big : 2 ≤ guardWidth m := by
    by_contra! small
    have e := (Nat.digits_length_le_iff (by decide : 1 < 10) (1+10*m)).mp
      (show guardWidth m ≤ 1 by omega)
    norm_num at e
    omega
  obtain ⟨N,h⟩ := test _ big
  exact width_cover h m hm rfl
end Suffix303
#print axioms Suffix303.width_cover
#print axioms Suffix303.one_cutoff_suffices
