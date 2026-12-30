import Narrow
-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- First-failure comparisons originate in @JasonZhu314's note 3251680 and
-- TommyMaHaoKun's Posterior comparisons for Berry's two-armed bandit conjecture.
-- This module uses the signed comparison on the all-success histories and
-- keeps the contribution from the difference in predictive probabilities.
namespace BerryAllowance
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

abbrev run (p s : ℝ) (i : ℕ) := post p s i 0
abbrev posGap (h : ℕ) (A B : Arm) := max (gap h A B) 0
abbrev debit (h : ℕ) (A B : Arm) := posGap h (fail A) B
abbrev credit (h : ℕ) (A B : Arm) := posGap h (win A) B

def Earlier (n : ℕ) : Prop :=
  ∀ h < n, ∀ A B : Arm, valid A → valid B → mass A ≤ mass B → mean B ≤ mean A →
    0 ≤ gap h A B

lemma scaled {h : ℕ} {A B C D : Arm}
    (ha : valid A) (hb : valid B) (hc : valid C)
    (haC : mean A ≤ mean C) (win_cmp : gap h (win A) B ≤ gap h (win C) D)
    (drop : bonus h C D < bonus h A B) :
    (mean C-mean A) * (credit h A B - debit h A B) <
      (1-mean C) * (debit h A B - debit h C D) ∧
    0 < gap h (fail A) B := by
  have m : credit h A B ≤ credit h C D := max_le_max_right _ win_cmp
  have eq : (mean C-mean A) * (credit h A B - debit h A B) <
      (1-mean C) * (debit h A B - debit h C D) := by
    change mean C * credit h C D + (1-mean C)*debit h C D <
        mean A * credit h A B + (1-mean A)*debit h A B at drop
    linarith only [drop,mul_le_mul_of_nonneg_left m hc.mean_pos.le]
  have hl : 0 ≤ (mean C-mean A) * (credit h A B - debit h A B) :=
    mul_nonneg (sub_nonneg.mpr haC) (sub_nonneg.mpr (own_bonus_order h ha hb))
  have hf : debit h C D < debit h A B :=
    sub_pos.mp (pos_of_mul_pos_right (hl.trans_lt eq) (sub_nonneg.mpr hc.mean_lt.le))
  have hdg : 0 < debit h A B := (le_max_right _ _).trans_lt hf
  exact ⟨eq,lt_of_not_ge (fun he => hdg.not_ge (max_le he le_rfl))⟩

lemma after_failure {p s t : ℝ} {i j h n : ℕ}
    (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) (hst : s ≤ t)
    (ih : Earlier n) (hn : h < n)
    (hg : 0 < gap h (fail (run p t i)) (run p s j)) :
    mean (run p s j) < mean (fail (run p t i)) ∧
    1+(j:ℝ)/s < ((i:ℝ)+1-j)*(1-p) ∧ j < i := by
  have ht := hs.trans_le hst
  have hu := sub_pos.mpr hp'
  have ha : valid (fail (run p t i)) := (post_ok hp hp' ht (Nat.zero_le _)).fail_ok
  have hb : valid (run p s j) := post_ok hp hp' hs (Nat.zero_le _)
  have ord : mass (run p s j) ≤ mass (fail (run p t i)) := by
    by_contra! hm
    have e : (run p s j).2 ≤ (fail (run p t i)).2 := by
      simp only [run,post,fail,Nat.cast_zero, add_zero]
      linarith [mul_le_mul_of_nonneg_left hst hu.le]
    have lose := aligned h ha hb hb hm.le (mul_le_mul e (by linarith)
      (by have := ha.mass_pos; positivity) ha.2.le)
    rw [gap_self] at lose
    exact hg.not_ge lose
  have hi : mean (run p s j) < mean (fail (run p t i)) := by
    by_contra! hge
    have lose := ih h hn _ _ hb ha ord hge
    rw [gap_neg] at lose
    linarith
  have cross := hi
  rw [mean_complement hb,mean_complement ha] at cross
  have ef : (fail (run p t i)).2 / mass (fail (run p t i)) <
      (run p s j).2 / mass (run p s j) := by linarith
  rw [div_lt_div_iff₀ ha.mass_pos hb.mass_pos,fail_mass] at ef
  simp only [run,post_mass] at ef
  simp only [post,fail,Nat.cast_zero,add_zero] at ef
  have hj : 1+(j:ℝ)/s < ((i:ℝ)+1-j)*(1-p) := by
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ hs]
    linarith only [ef,mul_nonneg (mul_nonneg (sub_nonneg.mpr hst) hu.le)
      (Nat.cast_nonneg (α:=ℝ) j)]
  have hj' : j < i := by
    by_contra! hle
    have hle' : (i:ℝ) ≤ j := by exact_mod_cast hle
    linarith only [hp,hj,mul_le_mul_of_nonneg_right hle' hu.le,
      show 0 ≤ (j:ℝ)/s by positivity]
  exact ⟨hi,hj,hj'⟩

def Defect (h i j : ℕ) (p s t : ℝ) : Prop :=
  let A := run p t i
  let B := run p s j
  let C := run p s i
  let D := run p t j
  mean B < mean (fail A) ∧ 1+(j:ℝ)/s < ((i:ℝ)+1-j)*(1-p) ∧ j < i ∧
  0 < gap h (fail A) B ∧
  (mean C-mean A)*(credit h A B-debit h A B) < (1-mean C)*(debit h A B-debit h C D)

lemma no_step (n : ℕ) (p s t : ℝ)
    (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) (hst : s ≤ t) (early : Earlier n)
    (ok : ∀ h i j : ℕ, h+1+i+j = n → ¬ Defect h i j p s t)
    (k i j : ℕ) (hk : k+i+j = n) :
    gap k (run p t i) (run p s j) ≤ gap k (run p s i) (run p t j) := by
  have ht := hs.trans_le hst
  have hu := sub_pos.mpr hp'
  have order (l : ℕ) : mean (run p t l) ≤ mean (run p s l) :=
    post_shift hs hst (by simp; positivity)
  have left (l : ℕ) : valid (run p s l) := post_ok hp hp' hs (Nat.zero_le _)
  have right (l : ℕ) : valid (run p t l) := post_ok hp hp' ht (Nat.zero_le _)
  induction k generalizing i j with
  | zero =>
    rw [gap_zero,gap_zero]
    exact sub_le_sub (order i) (order j)
  | succ k ih =>
    have bon (l r : ℕ) (he : k+1+l+r = n) :
        bonus k (run p t l) (run p s r) ≤ bonus k (run p s l) (run p t r) := by
      by_contra! failcmp
      have hwin : gap k (win (run p t l)) (run p s r) ≤
          gap k (win (run p s l)) (run p t r) := by
        unfold run
        rw [post_win,post_win]
        exact ih (l+1) r (by omega)
      have ⟨loss,positive⟩ := scaled (right l) (left r) (left l) (order l) hwin failcmp
      obtain ⟨hm,hq,hj⟩ := after_failure hp hp' hs hst early (by omega) positive
      exact ok k l r he ⟨hm,hq,hj,positive,loss⟩
    rw [step k (right i) (left j),step k (left i) (right j)]
    exact sub_le_sub (bon i j hk) (bon j i (by omega))

theorem failure_witness (n : ℕ) (p s t : ℝ)
    (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) (hst : s ≤ t) (early : Earlier n)
    (bad : gap n (prior p s) (prior p t) < 0) :
    ∃ h i j : ℕ, h+1+i+j = n ∧ Defect h i j p s t := by
  by_contra! no
  have result := no_step n p s t hp hp' hs hst early no n 0 0 (by omega)
  have zero (r : ℝ) : run p r 0 = prior p r := by simp [run,post,prior]
  rw [zero,zero,gap_neg n (prior p s) (prior p t)] at result
  linarith

end
end BerryAllowance
#print axioms BerryAllowance.failure_witness
