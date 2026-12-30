import LinearLow
-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRecovery
open BerryCrossing
open OMA.S_finance_berry_two_armed_bandit
open BerryInformation (average E)
noncomputable section

/-- No posterior mean of B along at most m observations can exceed q
when even the all-success continuation stays below q. -/
def capped (m : ℕ) (B : Arm) (q : ℝ) : Prop :=
  B.1 + m ≤ q*(mass B + m)

lemma cap_now (m : ℕ) {B : Arm} (hb : valid B) {q : ℝ} (hq : q ≤ 1)
    (h : capped m B q) : mean B ≤ q := by
  unfold capped at h
  apply (div_le_iff₀ hb.mass_pos).mpr
  linarith only [h,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) m)]

lemma cap_prev (m : ℕ) {B : Arm} {q : ℝ} (hq : q ≤ 1)
    (h : capped (m+1) B q) : capped m B q := by
  unfold capped at *
  rw [Nat.cast_succ] at h
  linarith

lemma cap_win (m : ℕ) {B : Arm} {q : ℝ}
    (h : capped (m+1) B q) : capped m (win B) q := by
  unfold capped at *
  rw [win_mass]
  rw [Nat.cast_succ] at h
  change B.1+1+m ≤ _
  linarith

lemma cap_fail (m : ℕ) {B : Arm} {q : ℝ}
    (h : capped (m+1) B q) : capped m (fail B) q := by
  unfold capped at *
  rw [fail_mass]
  rw [Nat.cast_succ] at h
  change B.1+m ≤ _
  linarith

lemma mix_bound {A : Arm} (ha : valid A) {a b r : ℝ} (x : a ≤ r) (y : b ≤ r) :
    mix (mean A) a b ≤ r := by
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left x ha.mean_pos.le,
    mul_le_mul_of_nonneg_left y (sub_nonneg.mpr ha.mean_lt.le)]

lemma beaten_bonus (m : ℕ) {A B : Arm} (_ha : valid A) (hb : valid B)
    {k : ℝ} (h₁ : k ≤ gap m A (win B)) (h₂ : k ≤ gap m A (fail B)) :
    bonus m B A ≤ max (-k) 0 := by
  unfold bonus
  rw [gap_neg m A (win B),gap_neg m A (fail B)]
  exact mix_bound hb (max_le_max_right _ (neg_le_neg h₁))
    (max_le_max_right _ (neg_le_neg h₂))

theorem above_constant (m : ℕ) {A B : Arm} (ha : valid A) (hb : valid B)
    {q : ℝ} (hq : q ≤ 1) (h : capped m B q) : mean A-q ≤ gap m A B := by
  induction m generalizing A B with
  | zero =>
    rw [gap_zero]
    exact sub_le_sub le_rfl (cap_now _ hb hq h)
  | succ m ih =>
    have h' := cap_prev m hq h
    have a := ih ha.win_ok hb h'
    have b := ih ha.fail_ok hb h'
    have u := beaten_bonus m ha hb (ih ha hb.win_ok (cap_win m h))
      (ih ha hb.fail_ok (cap_fail m h))
    have v : max (mean A-q) 0 ≤ bonus m A B := by
      unfold bonus mix
      apply max_le
      · have mart := average A ha
        unfold E at mart
        linarith only [mart,
          mul_le_mul_of_nonneg_left (a.trans (le_max_left _ 0)) ha.mean_pos.le,
          mul_le_mul_of_nonneg_left (b.trans (le_max_left _ 0)) (sub_nonneg.mpr ha.mean_lt.le)]
      exact add_nonneg (mul_nonneg ha.mean_pos.le (le_max_right _ _))
        (mul_nonneg (sub_nonneg.mpr ha.mean_lt.le) (le_max_right _ _))
    rw [step m ha hb]
    apply le_trans _ (sub_le_sub v u)
    rcases le_total (mean A-q) 0 with hn | hn
    · rw [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn)]; linarith
    rw [max_eq_left hn,max_eq_right (neg_nonpos.mpr hn)]; linarith

lemma success_value (m : ℕ) {A B : Arm} (ha : valid A) (hb : valid B)
    {q : ℝ} (hq : q ≤ 1) (h : capped (m+1) B q) :
    mean A*(mean (win A)-q) ≤ bonus m A B := by
  have h' := above_constant m ha.win_ok hb hq (cap_prev m hq h)
  exact le_trans (mul_le_mul_of_nonneg_left (h'.trans (le_max_left _ _)) ha.mean_pos.le)
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha.mean_lt.le) (le_max_right _ _)))

lemma one_more (m : ℕ) {A B : Arm} (ha : valid A) (hb : valid B)
    {q : ℝ} (hq : q ≤ 1) (h : capped (m+1) B q) (hx : mean A ≤ q) :
    mean A*(mean (win A)-q)+(mean A-q) ≤ gap (m+1) A B := by
  have u := beaten_bonus m ha hb (above_constant m ha hb.win_ok hq (cap_win m h))
    (above_constant m ha hb.fail_ok hq (cap_fail m h))
  rw [max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr hx))] at u
  rw [step m ha hb]
  linarith only [u,success_value m ha hb hq h]

theorem recover (m : ℕ) {A B : Arm} (ha : valid A) (hb : valid B)
    {q : ℝ} (hq : q ≤ 1) (h : capped (m+2) B q) (hx : mean A ≤ q)
    (hmargin : 0 < 2*mean A*(mean (win A)-q)+(mean A-q)) :
    0 < gap (m+2) A B := by
  have u := beaten_bonus (m+1) ha hb
    (one_more m ha hb.win_ok hq (cap_win (m+1) h) hx)
    (one_more m ha hb.fail_ok hq (cap_fail (m+1) h) hx)
  have w := success_value (m+1) ha hb hq h
  rw [step (m+1) ha hb]
  apply sub_pos.mpr
  refine lt_of_le_of_lt u ?_
  exact max_lt (by linarith only [w,hmargin]) (by linarith only [w,hmargin,hx])

end
end BerryRecovery
#print axioms BerryRecovery.above_constant
#print axioms BerryRecovery.recover
