import Fill
import Threshold

/-!
One value at least three per row, without assuming that smaller values
can be split monotonically. Liuning Peng with OpenAI Codex.
-/
open Finset
open OMA.S_finance_monotone_count_vector_blocks
namespace Fill

def high (k : ℕ) (y : ℕ → ℕ) : Multiset ℕ :=
  ∑ i ∈ range k, Multiset.replicate (y (3+i)) (3+i)

lemma expand (k : ℕ) (y : ℕ → ℕ) :
    low (y 0) (y 1) (y 2) + high k y = countMultiset (k+2) y := by
  unfold high low countMultiset
  rw [show k+2+1 = 3+k by omega, sum_range_add]
  simp [sum_range_succ]

lemma high_card (k : ℕ) (y : ℕ → ℕ) :
    (high k y).card = ∑ i ∈ range k, y (3+i) := by simp [high,Multiset.card_sum]

lemma high_sum (k : ℕ) (y : ℕ → ℕ) :
    (high k y).sum = ∑ i ∈ range k, (3+i)*y (3+i) := by
  simp only [high, Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
  exact sum_congr rfl fun _ _ => Nat.mul_comm _ _

lemma high_mem {k v : ℕ} {y : ℕ → ℕ} (h : v ∈ high k y) : 3 ≤ v ∧ v ≤ k+2 := by
  obtain ⟨i,hi,he⟩ := Multiset.mem_sum.mp h
  have := mem_range.mp hi
  have := (Multiset.mem_replicate.mp he).2
  omega

lemma weighted {k : ℕ} {f : ℕ → ℕ} (mono : ∀ i j, i ≤ j → j < k → f j ≤ f i) :
    2 * (∑ i ∈ range k, (3+i)*f i) ≤ (k+5) * (∑ i ∈ range k, f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have sub := ih (fun i j hij hj => mono i j hij (by omega))
    have much : k * f k ≤ ∑ i ∈ range k, f i := by
      calc
        _ = ∑ _i ∈ range k, f k := by simp
        _ ≤ _ := sum_le_sum fun i hi => mono i k (mem_range.mp hi).le (by omega)
    rw [sum_range_succ,sum_range_succ f]
    nlinarith only [sub,much]

lemma high_avg {k c : ℕ} {y : ℕ → ℕ} (hk : k+2 ≤ c)
    (hy : ∀ i, i < k+2 → y (i+1) ≤ y i) :
    2 * (high k y).sum ≤ (c+3)*(high k y).card := by
  rw [high_sum,high_card]
  refine le_trans (weighted (k:=k) (f:=fun i => y (3+i)) ?_)
    (Nat.mul_le_mul_right _ (by omega))
  intro i j ij
  induction j,ij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j _ ih =>
    intro hj
    exact (hy (3+j) (by omega)).trans (ih (by omega))

def excess (z : ℕ) : Multiset ℕ →+ ℕ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (fun v => v-z))

lemma excess_high (k z : ℕ) (y : ℕ → ℕ) :
    excess z (high k y) = ∑ i ∈ range k, y (3+i)*(3+i-z) := by
  unfold high
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change ((Multiset.replicate (y (3+i)) (3+i)).map (fun v => v-z)).sum = _
  simp [Multiset.sum_replicate,smul_eq_mul]

lemma zero_budget {k n m c : ℕ} (y : ℕ → ℕ)
    (hn : 2 ≤ n) (hk : k+2 ≤ c) (nc : n < c)
    (hy : ∀ i, i < k+2 → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (k+2+1), y i = n*m)
    (wt : ∑ i ∈ range (k+2+1), i*y i = c*m) :
    excess (c-n+1) (high k y) ≤ y 0 := by
  have h := DenewadeThreshold.threshold (d:=1) y hn hk (by omega) hy mass wt
  rw [show k+2+1 = 3+k by omega, sum_range_add] at h
  let B : ℤ := (c:ℤ)-((n:ℤ)-1)
  have b : 2 ≤ B := by dsimp [B]; omega
  have h0 : DenewadeThreshold.hinge 1 B 0 = 1 := by unfold DenewadeThreshold.hinge; omega
  have h1 : DenewadeThreshold.hinge 1 B 1 = 0 := by unfold DenewadeThreshold.hinge; omega
  have h2 : DenewadeThreshold.hinge 1 B 2 = 0 := by unfold DenewadeThreshold.hinge; omega
  have ht (i : ℕ) : DenewadeThreshold.hinge 1 B (↑(3+i : ℕ)) =
      -((↑(3+i-(c-n+1) : ℕ)):ℤ) := by
    unfold DenewadeThreshold.hinge B; omega
  simp only [Nat.cast_one, mul_one] at h
  change 0 ≤ (∑ i ∈ range 3, (y i : ℤ) * DenewadeThreshold.hinge 1 B i) +
    (∑ i ∈ range k, (y (3+i) : ℤ) * DenewadeThreshold.hinge 1 B (↑(3+i : ℕ))) at h
  have init : (∑ i ∈ range 3, (y i : ℤ) * DenewadeThreshold.hinge 1 B i) = y 0 := by
    simp [sum_range_succ,h0,h1,h2]
  rw [init] at h
  simp only [ht,mul_neg,sum_neg_distrib] at h
  rw [excess_high]
  exact_mod_cast (show (∑ i ∈ range k, (y (3+i) : ℤ) * (↑(3+i-(c-n+1) : ℕ))) ≤ (y 0 : ℤ) by omega)

lemma zero_total {k m n c : ℕ} {y : ℕ → ℕ} (t : Fin m → Multiset ℕ)
    (ht : ∑ i, t i = high k y) (hs : ∀ i, t i = 0 ∨ ∃ v ∈ high k y, t i = {v})
    (hn : 2 ≤ n) (hk : k+2 ≤ c) (hy : ∀ i, i < k+2 → y (i+1) ≤ y i)
    (mass : ∑ i ∈ range (k+2+1), y i = n*m)
    (wt : ∑ i ∈ range (k+2+1), i*y i = c*m) :
    ∑ i, ((n-(t i).card) - (c-(t i).sum)) ≤ y 0 := by
  by_cases nc : n < c
  · have hz := zero_budget y hn hk nc hy mass wt
    rw [← ht,map_sum] at hz
    refine le_trans (sum_le_sum ?_) hz
    intro i _
    rcases hs i with e|⟨v,hv,e⟩
    · rw [e]; simp; omega
    · have := high_mem hv
      rw [e,Multiset.card_singleton,Multiset.sum_singleton]
      have ev : excess (c-n+1) {v} = v-(c-n+1) := by
        change (({v} : Multiset ℕ).map (fun v => v-(c-n+1))).sum = _
        simp
      rw [ev]; omega
  · have le (i) : c-(t i).sum ≤ n-(t i).card := by
      rcases hs i with e|⟨v,hv,e⟩
      · rw [e]; simp; omega
      · have := high_mem hv
        rw [e,Multiset.card_singleton,Multiset.sum_singleton]
        omega
    have N : (∑ i, (n-(t i).card)) + (high k y).card = n*m := by
      rw [← ht,Multiset.card_sum,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, n := by
          apply sum_congr rfl
          intro i _
          apply Nat.sub_add_cancel
          rcases hs i with e|⟨v,_,e⟩ <;> simp [e]; omega
        _ = _ := by simp [mul_comm]
    have W : (∑ i, (c-(t i).sum)) + (high k y).sum = c*m := by
      rw [← ht,Multiset.sum_sum,← sum_add_distrib]
      calc
        _ = ∑ _i : Fin m, c := by
          apply sum_congr rfl
          intro i _
          apply Nat.sub_add_cancel
          rcases hs i with e|⟨v,hv,e⟩
          · simp [e]
          · have := high_mem hv
            simp [e]; omega
        _ = _ := by simp [mul_comm]
    have eq : (∑ i, ((n-(t i).card) - (c-(t i).sum))) + (∑ i, (c-(t i).sum)) =
        ∑ i, (n-(t i).card) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (le i)
    rw [show k+2+1 = 3+k by omega,sum_range_add] at mass wt
    rw [← high_card] at mass
    rw [← high_sum] at wt
    simp only [sum_range_succ,sum_range_zero,zero_add,zero_mul,one_mul] at mass wt
    omega
end Fill
