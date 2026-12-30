import Perturb
import Solo
-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryCrossing
open BerryInformation
open BerryAllowance (run)
noncomputable section

theorem right_change (n : ℕ) (p s t : ℝ) (i : ℕ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t)
    {B : Arm} (hb : valid B) :
    reserve n (fail (run p t i)) B - reserve n (fail (run p s i)) B ≤
      n*(p*(t-s)) := by
  have ht := hs.trans hst
  have hu := sub_pos.mpr hp1
  let Z : Arm := (p*t+i,(1-p)*s+1)
  let A := fail (run p t i)
  let C := fail (run p s i)
  have az : valid Z := ⟨by dsimp [Z]; positivity,by dsimp [Z]; positivity⟩
  have aa : valid A := (post_ok hp hp1 ht (Nat.zero_le i)).fail_ok
  have ac : valid C := (post_ok hp hp1 hs (Nat.zero_le i)).fail_ok
  have x : improves A Z := by
    simp only [improves,A,Z,run,post,fail,Nat.cast_zero,add_zero,sub_zero]
    have m := mul_lt_mul_of_pos_left hst hu
    exact ⟨le_rfl,by linarith,Or.inr (by linarith)⟩
  have y : improves C Z := by
    simp only [improves,C,Z,run,post,fail,Nat.cast_zero,add_zero,sub_zero]
    have m := mul_lt_mul_of_pos_left hst hp
    exact ⟨by linarith,le_rfl,Or.inl (by linarith)⟩
  have hz : mean Z-mean C ≤ p*(t-s) := by
    have eq : mass Z = mass C+p*(t-s) := by
      simp only [C,Z,fail,run,post,mass,Nat.cast_zero]
      ring
    have eq' : Z.1 = C.1 + p*(t-s) := by simp only [C,Z,fail,run,post,Nat.cast_zero];ring
    have hc : 1 ≤ mass C := by
      unfold C run
      rw [fail_mass,post_mass]
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    have hdiff := mul_pos hp (sub_pos.mpr hst)
    change Z.1/mass Z-C.1/mass C ≤ _
    rw [sub_le_iff_le_add,div_le_iff₀ az.mass_pos]
    have h₁ := mul_le_mul_of_nonneg_left (show mass C ≤ mass Z by linarith)
      ac.mean_pos.le
    have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ mass Z by linarith) hdiff.le
    have eq'' : C.1/mass C * mass C=C.1 := div_mul_cancel₀ _ ac.mass_pos.ne'
    unfold mean at h₁
    linarith only [eq',eq'',h₁,h₂]
  have hr := reserve_mono n aa hb az x
  have hv := V_lip n ac hb az y
  have hl := passive_order n hb ac az y
  have eqz := regret n hb az
  have eqc := regret n hb ac
  rw [V_swap n B Z] at eqz
  rw [V_swap n B C] at eqc
  change reserve n A B-reserve n C B ≤ _
  linarith only [hr,hv,hl,eqz,eqc,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) n)]

lemma margin_shift (n : ℕ) (p s t : ℝ) (i : ℕ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t) :
    reserve n (fail (run p t i)) (prior p s) - reserve n (fail (run p s i)) (prior p t) ≤
      3*n*(p*(t-s)) := by
  have u := right_change n p s t i hp hp1 hs hst (prior_ok hp hp1 hs)
  have a : valid (fail (run p s i)) := (post_ok hp hp1 hs (Nat.zero_le i)).fail_ok
  have v := reserve_fresh n p s t hp hp1 hs hst a
  linarith only [u,v]

lemma lower_wins (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    1-(n:ℝ)*(1-mean A) ≤ score n A B := by
  induction n generalizing A with
  | zero => simp [score]
  | succ n ih =>
    rw [score,Nat.cast_succ]
    have up := (won A).mean_lt ha ha.win_ok
    have d : mean A*(1-mean (win A)) ≤ 1-mean A :=
      (mul_le_mul_of_nonneg_right ha.mean_lt.le (sub_nonneg.mpr ha.win_ok.mean_lt.le)).trans
        (by rw [one_mul];linarith)
    linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_left (ih ha.win_ok) ha.mean_pos.le,
      mul_nonneg (sub_nonneg.mpr ha.mean_lt.le) (reserve_nn n (fail A) hb)]

lemma first_wins (n : ℕ) (p s : ℝ) (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s)
    {B : Arm} (hb : valid B) :
    p*(1-(n:ℝ)*s) ≤ score n (prior p s) B := by
  cases n with
  | zero => simpa [score] using hp1.le
  | succ n =>
    have hi := prior_ok hp hp1 hs
    rw [score,prior_mean p hs,Nat.cast_succ]
    have down : 1-mean (win (prior p s)) ≤ s := by
      rw [mean_complement hi.win_ok,win_mass,prior_mass,sub_sub_cancel]
      change (1-p)*s/(s+1) ≤ s
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h : 1-((n:ℝ)+1)*s ≤ score n (win (prior p s)) B := by
      linarith only [lower_wins n hi.win_ok hb,mul_le_mul_of_nonneg_left down
        (Nat.cast_nonneg (α:=ℝ) n),hs]
    exact (mul_le_mul_of_nonneg_left h hp.le).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp1.le) (reserve_nn _ _ hb)))

lemma score_mono (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : score n A B ≤ score n C B := by
  induction n generalizing A C with
  | zero => exact le_rfl
  | succ n ih =>
    rw [score,score]
    exact OMA.R_finance_berry_two_armed_bandit_R3.avg_le ha.mean_pos.le ha.mean_lt.le
      (h.mean_lt ha hc).le (ih ha.win_ok hc.win_ok h.up)
      (reserve_mono n ha.fail_ok hb hc.fail_ok h.down) (score_win n hc hb)

theorem retained (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B)
    (h : 0 < reserve n (fail A) B) :
    score n B (fail A) ≤ score n (win A) B - reserve n (fail A) B := by
  have hc := clipped n ha.fail_ok hb
  have ord : score n (fail A) B ≤ score n (win A) B := by
    exact score_mono n ha.fail_ok hb ha.win_ok (win_fail A)
  have pos : 0 ≤ score n (fail A) B-score n B (fail A) := by
    by_contra! neg
    rw [max_eq_right neg.le] at hc
    exact h.ne' hc
  rw [max_eq_left pos] at hc
  linarith only [hc,ord]

end
end BerryRuns
#print axioms BerryRuns.margin_shift
#print axioms BerryRuns.retained
