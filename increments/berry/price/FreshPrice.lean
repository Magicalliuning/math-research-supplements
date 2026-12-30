import MassGap
import Price
-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- The time available to the two terminal coordinates is reduced by the
-- difference in initial masses. It decreases by at least two at a restart.
namespace BerryDrift
open BerryLow BerryBuffer
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

def Surplus (n : ℕ) (X Y : Arm) := (n:ℝ)+s X-s Y

lemma price_test (n : ℕ) (X Y : Arm)
    (cap : 1 < Y.a → Paid Y.a (Surplus n X Y-2) (Y.b+Surplus n X Y-1)) :
    Test n X Y := by
  intro m B mass cmp bound pos
  have inc : Y.a ≤ B.a := by
    rw [← ps Y,← ps B]
    exact mul_le_mul cmp (by rw [sD] at mass;linarith) (s_pos Y).le (p_nonneg B)
  have sep : Y.b+1 < B.b := lt_of_not_ge fun v =>
    pos.not_ge (G_bad m (A:=D Y) (B:=B) inc v)
  rcases le_or_gt Y.a 1 with unit|big
  · exact gain_cost (unit_gain m unit inc) pos
  have s : B.a-Y.a+(m:ℝ) ≤ Surplus n X Y-2 := by
    unfold Surplus
    unfold BerryLow.s at bound ⊢
    linarith only [bound,sep]
  exact gain_cost (paid_gain m big.le inc sep.le
    ((cap big).cut s (by linarith only [s]))).2 pos

theorem drift_price (n : ℕ) (X Y : Arm) (ord : s X ≤ s Y) (mean : p Y ≤ p X)
    (range : Reach n X Y (p Y))
    (cap : 1 < Y.a → Paid Y.a (Surplus n X Y-2) (Y.b+Surplus n X Y-1)) :
    0 ≤ G n X Y := by
  induction n using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    obtain ⟨U,eq,me,ua,ub⟩ := lower_arm mean
    have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
    have reach : Reach n U Y (p Y) := by unfold Reach; rw [eq];exact range
    have t : Surplus n U Y=Surplus n X Y := by rw [Surplus,Surplus,eq]
    apply le_trans _ (G_mono n Y ua ub)
    apply history_step o reach (price_test n U Y (by rw [t];exact cap))
    intro m i k B b before good low
    apply ih m (by omega) B (D Y) low ((pD_lt Y).le.trans (b.ge me good))
      (after_failure b before reach)
    intro big
    have d : Surplus m B (D Y)+2 ≤ Surplus n X Y := by
      have u : (m:ℝ)+1+i ≤ n := by exact_mod_cast before
      rw [Surplus,Surplus,sD,b.mass]
      linarith only [u,eq]
    exact (cap big).cut (by linarith only [d])
      (by change Y.b+1+Surplus m B (D Y)-1 ≤ _;linarith only [d])

theorem real_drift_price (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ord : a+b ≤ c+d) (mean : c/(c+d) ≤ a/(a+b))
    (time : a+b+n ≤ c+d+max 7 (2*(⌊1/(c/(c+d))⌋₊:ℝ)+4))
    (cap : let N := (n:ℝ)+(a+b)-(c+d)
           1 < c → Paid c (N-2) (d+N-1)) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  let X : Arm := ⟨a,b,ha,hb⟩
  let Y : Arm := ⟨c,d,hc,hd⟩
  obtain ⟨U,eq,me,ua,ub⟩ := lower_arm (A:=X) (B:=Y) mean
  have o : Assignment U Y (p Y) := ⟨eq.le.trans ord,me,rfl⟩
  have reach : Reach n U Y (p Y) := (reach_floor o).mpr (by rw [eq];exact time)
  exact sub_nonneg.mp ((drift_price n U Y o.order me.ge reach
    (by unfold Surplus;rw [eq];exact cap)).trans (G_mono n Y ua ub))

theorem real_drift_scalar (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ord : a+b ≤ c+d) (mean : c/(c+d) ≤ a/(a+b))
    (time : a+b+n ≤ c+d+max 7 (2*(⌊1/(c/(c+d))⌋₊:ℝ)+4))
    (cap : let N := (n:ℝ)+(a+b)-(c+d)
           let L := d+N-1
           let z := min (N-2) (L/2)
           2 ≤ N → (c-1)*z*(L-z) ≤ 2*c*(c+L)) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  rcases le_or_gt 2 ((n:ℝ)+(a+b)-(c+d)) with long|short
  · apply real_drift_price n a b c d ha hb hc hd ord mean time
    dsimp only
    intro big
    exact (exact_paid big.le (sub_nonneg.mpr long)
      (show 0 ≤ d+((n:ℝ)+(a+b)-(c+d))-1 by linarith)).mpr (cap long)
  exact OMA.R_finance_berry_two_armed_bandit_R3.finite_range n a b c d ha hb hc hd
    ord mean (by linarith only [short])

theorem easy_drift (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ord : a+b ≤ c+d) (mean : c/(c+d) ≤ a/(a+b))
    (time : a+b+n ≤ c+d+max 7 (2*(⌊1/(c/(c+d))⌋₊:ℝ)+4))
    (cap : (c-1)*((n:ℝ)+(a+b)-(c+d)-4) ≤ 2) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  apply real_drift_price n a b c d ha hb hc hd ord mean time
  dsimp only
  exact fun big => simple_paid big.le (by linarith only [cap])

theorem shifted_example :
    let a : ℝ := 1/4
    let b : ℝ := 39*a
    let c : ℝ := 41/40
    let d : ℝ := 39*c
    let n : ℕ := 114
    a/(a+b)=c/(c+d) ∧ a+b<c+d ∧ c+d+4<a+b+n ∧ (n:ℝ)*(c/(c+d))>5/2 ∧
    1<c ∧ 2 < (c-1)*(d+n-2) ∧ 2*c+8<n ∧
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,easy_drift 114 _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

end
end BerryDrift
#print axioms BerryDrift.price_test
#print axioms BerryDrift.drift_price
#print axioms BerryDrift.real_drift_scalar
#print axioms BerryDrift.easy_drift
#print axioms BerryDrift.shifted_example
