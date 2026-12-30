import Bridge
import Gain
import Uniform

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (symmetric_exchange swap_gap monotone_gap finite_range)
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1 (compl_prob)

noncomputable def weight (k : ℕ) (a b c d : ℝ) : ℝ :=
  min 1 (b/(a+b)*(c+d+1+k)/(d+k))

/-- All exclusions here are explicit inequalities, with no Bellman values. -/
def Remaining (k : ℕ) (a b c d : ℝ) : Prop :=
  let n := (k : ℝ)+1
  let p := c/(c+d)
  let s := a+b
  let t := c+d
  t+4 < s+n ∧ t/(t+n) < n*s/(s+1) ∧
  weight k a b c d * (t/(t+1)) < (1+k*p)*(s/(s+1)) ∧
  weight k a b c d * (d/(c+1+d)) < b/(a+1+b)+k*oracle c d (a+1) b ∧
  mu (a+1) b - mu c d < oracle (c+1) d a b + k*oracle c d (a+1) b ∧
  (1 < n*p ∨ 5+p*t+min p (1/7)*(t+1) < n)

def BadStep (k : ℕ) (a b c d : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a+b < c+d ∧ a/(a+b) = c/(c+d) ∧
  Remaining k a b c d ∧ 0 ≤ gap k a b c d ∧
  a*gap k (a+1) b c d + b*max (gap k a (b+1) c d) 0 < a*gap k (c+1) d a b

theorem threshold (k : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a+b < c+d) (he : a/(a+b) = c/(c+d))
    (drop : a*gap k (a+1) b c d + b*max (gap k a (b+1) c d) 0 < a*gap k (c+1) d a b)
    (bad : gap (k+1) a b c d < 0) : Remaining k a b c d := by
  have eq : 0 ≤ weight k a b c d := by unfold weight; positivity
  have eu : weight k a b c d ≤ 1 := min_le_left _ _
  have hu : weight k a b c d*(d+k) ≤ b/(a+b)*(c+d+1+k) :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have nb : ¬ pullSecond (k+1) a b c d ≤ pullFirst (k+1) a b c d := (sub_neg.mp bad).not_ge
  unfold Remaining
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    exact nb (finite_range _ a b c d ha hb hc hd hs.le he.ge (by rwa [Nat.cast_succ]))
  · by_contra! h
    have small := OMA.solution (k+1) a b c d ha hb hc hd he (by omega)
    dsimp only at small
    rw [Nat.cast_succ] at small
    have hp1 : 0 ≤ 1-a/(a+b) := by rw [compl_prob _ _ ha hb]; positivity
    exact bad.not_ge ((mul_nonneg (by positivity) (sub_nonneg.mpr h)).trans small)
  · by_contra! h
    exact nb (OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.region
      _ a b c d _ ha hb hc hd he eq eu hu h)
  · by_contra! h
    exact nb (improved _ a b c d _ ha hb hc hd he eq eu hu h)
  · have hlo := loss k (a+1) b c d (by positivity) hb hc hd
    have hhi : gap k (c+1) d a b ≤ oracle (c+1) d a b :=
      (le_max_left _ _).trans (ceiling k (c+1) d a b (by positivity) hd ha hb)
    have lt : gap k (a+1) b c d < gap k (c+1) d a b :=
      lt_of_mul_lt_mul_left ((le_add_of_nonneg_right
        (mul_nonneg hb.le (le_max_right _ _))).trans_lt drop) ha.le
    linarith only [hlo,hhi,lt]
  · rcases lt_or_ge 1 (((k:ℝ)+1)*(c/(c+d))) with h|h
    · exact Or.inl h
    right
    by_contra! hz
    exact nb (between (k+1) a b c d (c/(c+d)) ha hb hc hd hs.le le_rfl he.ge
      (by rwa [Nat.cast_succ]) (by rwa [Nat.cast_succ]))

theorem flip (k : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a/(a+b) = c/(c+d)) (prev : 0 ≤ gap k a b c d) :
    gap (k+1) a b c d < 0 ↔
    a*gap k (a+1) b c d + b*max (gap k a (b+1) c d) 0 < a*gap k (c+1) d a b := by
  have hu := prev.trans (monotone_gap k a b (a+1) b c d ha hb hc hd (by linarith) le_rfl)
  have hv := monotone_gap k c (d+1) c d a b hc hd ha hb le_rfl (by linarith)
  rw [swap_gap k c d a b] at hv
  have hd0 := hv.trans (neg_nonpos.mpr prev)
  unfold gap
  rw [symmetric_exchange k a b c d (by positivity) (by positivity)]
  dsimp only
  rw [max_eq_left hu,max_eq_right hd0,mul_zero,add_zero,← he]
  rw [compl_prob a b ha hb,sub_neg,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_mul_eq_mul_div,← add_div,div_lt_div_iff_of_pos_right (by positivity)]
  constructor
  · intro h
    rcases le_total (pullFirst k (c+1) d a b - pullSecond k (c+1) d a b) 0 with neg|pos
    · rw [max_eq_right neg,mul_zero] at h
      exact (h.not_ge (add_nonneg (mul_nonneg ha.le hu) (mul_nonneg hb.le (le_max_right _ _)))).elim
    rwa [max_eq_left pos] at h
  exact fun h => h.trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)

theorem first_flip (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a+b < c+d) (he : a/(a+b) = c/(c+d)) (bad : gap n a b c d < 0) :
    ∃ k < n, BadStep k a b c d := by
  induction n with
  | zero =>
    simp [gap,pullFirst,pullSecond,value,he] at bad
  | succ n ih =>
    rcases lt_or_ge (gap n a b c d) 0 with sm | pos
    · obtain ⟨k,hk,q⟩ := ih sm
      exact ⟨k,by omega,q⟩
    have drop := (flip n a b c d ha hb hc hd he pos).mp bad
    exact ⟨n,by omega,ha,hb,hc,hd,hs,he,threshold n a b c d ha hb hc hd hs he drop bad,
      pos,drop⟩

theorem frontier_iff :
    (∀ (N : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → a + b ≤ c + d →
    c / (c + d) ≤ a / (a + b) → pullSecond N a b c d ≤ pullFirst N a b c d) ↔
    ¬ ∃ (k : ℕ) (a b c d : ℝ), BadStep k a b c d := by
  constructor
  · rintro full ⟨k,a,b,c,d,ha,hb,hc,hd,hs,he,_,prev,drop⟩
    have bad := (flip k a b c d ha hb hc hd he prev).mpr drop
    exact (sub_neg.mp bad).not_ge (full (k+1) a b c d ha hb hc hd hs.le he.ge)
  · intro h
    apply original_iff.mpr
    constructor <;> intro k a b c d ha hb hc hd he hs _ _ _ _ <;> by_contra! bad
    all_goals
      obtain ⟨i,_,q⟩ := first_flip (k+1) a b c d ha hb hc hd hs he (sub_neg.mpr bad)
      exact h ⟨i,a,b,c,d,q⟩

end BerryShift
#print axioms BerryShift.threshold
#print axioms BerryShift.flip
#print axioms BerryShift.first_flip
#print axioms BerryShift.frontier_iff
