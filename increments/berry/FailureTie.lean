import SinglePrior
-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- A continuous boundary in the opponent's mean at a fixed integer mass gap.
-- Compare the indifference method in @TommyMaHaoKun's R1.H1.R1 reduction.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap exchange swap_gap)
open OMA.R_finance_berry_two_armed_bandit_R3_H2_R1 (H1)

lemma upper_tie (m : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (_hc : 0 < c) (hd : 0 < d)
    (ht : a+b ≤ c+d) (win : 0 < gap m a b c d) :
    ∃ C D : ℝ, c < C ∧ 0 < D ∧ D < d ∧ C+D=c+d ∧ gap m a b C D = 0 := by
  let v := min b d / 2
  have hpos : 0 < min b d := lt_min hb hd
  have hv : 0 < v := half_pos hpos
  have hvb : v < b := (half_lt_self hpos).trans_le (min_le_left _ _)
  have hvd : v < d := (half_lt_self hpos).trans_le (min_le_right _ _)
  let f := fun u => gap m a b (c+d-u) u
  have cont : Continuous f :=
    gap_continuous m (fun _ => a) (fun _ => b) (fun u => c+d-u) (fun u => u)
      continuous_const continuous_const (continuous_const.sub continuous_id) continuous_id
      (fun _ => by positivity) (fun _ => by linarith)
  have bottom : f v ≤ 0 := by
    by_contra! h
    have hq := reach m a b (c+d-v) v ha hb (by linarith) hv (by linarith) h
    have hh := mul_le_mul hvb.le (show a+b+(m:ℝ) ≤ c+d-v+v+m by linarith)
      (by positivity) hb.le
    linarith
  have top : 0 < f d := by simpa [f] using win
  obtain ⟨D,j,e⟩ := intermediate_value_Icc hvd.le cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f v) (f d) from ⟨bottom,top.le⟩)
  have hl : D < d := lt_of_le_of_ne j.2 (by intro eq; rw [eq] at e; exact top.ne' e)
  exact ⟨c+d-D,D,by linarith,hv.trans_le j.1,hl,by ring,e⟩

lemma unique_tie (m : ℕ) (a b c d C D : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hC : 0 < C) (hD : 0 < D)
    (ht : c+d=C+D) (e : gap m a b c d = 0) (E : gap m a b C D = 0) :
    c = C ∧ d = D := by
  have x : BerryCrossing.valid (a,b) := ⟨ha,hb⟩
  have y : BerryCrossing.valid (c,d) := ⟨hc,hd⟩
  have z : BerryCrossing.valid (C,D) := ⟨hC,hD⟩
  have f : BerryCrossing.gap m (c,d) (a,b) = 0 := by
    rw [BerryCrossing.gap_neg m (a,b) (c,d)]
    exact neg_eq_zero.mpr e
  have g : BerryCrossing.gap m (C,D) (a,b) = 0 := by
    rw [BerryCrossing.gap_neg m (a,b) (C,D)]
    exact neg_eq_zero.mpr E
  rcases lt_trichotomy c C with h|h|h
  · have imp : BerryCrossing.improves (c,d) (C,D) := ⟨h.le,by dsimp; linarith,Or.inl h⟩
    exact ((BerryCrossing.gap_strict m y x z imp).ne (f.trans g.symm)).elim
  · exact ⟨h,by linarith⟩
  have imp : BerryCrossing.improves (C,D) (c,d) := ⟨h.le,by dsimp; linarith,Or.inl h⟩
  exact ((BerryCrossing.gap_strict m z x y imp).ne (g.trans f.symm)).elim

lemma reversal_at_tie {m j l : ℕ} {p t : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (ht : 0 < t) (w : Duel m j l p t) :
    ∃ C D : ℝ, p*t+l < C ∧ 0 < D ∧ C+D=t+j ∧
      gap m (p*t) ((1-p)*t+1) C D = 0 ∧
      0 < fresh m p t C D ∧ fresh (m+1) p t C D < 0 := by
  obtain ⟨hj,hl,hlj,_,_,win,_,loss⟩ := w
  have hf := sub_pos.mpr hp1
  let c := p*t+l
  let d := (1-p)*t+((j:ℝ)-l)
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := add_pos_of_pos_of_nonneg (by positivity)
    (sub_nonneg.mpr (by exact_mod_cast hlj))
  have he : c+d = t+j := by unfold c d;ring
  have j3 : (3:ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨C,D,hcC,hD,hDd,tot,tie⟩ :=
    upper_tie m (p*t) ((1-p)*t+1) c d (by positivity) (by positivity) hc hd
      (by linarith) win
  have hC := hc.trans hcC
  have hA : BerryCrossing.valid (p*t,(1-p)*t) := ⟨by positivity,by positivity⟩
  have hB : BerryCrossing.valid (C,D) := ⟨hC,hD⟩
  have pos : 0 < fresh m p t C D := by
    have himp : BerryCrossing.improves (p*t,(1-p)*t+1) (p*t,(1-p)*t) :=
      ⟨le_rfl,le_add_of_nonneg_right zero_le_one,Or.inr (lt_add_of_pos_right _ one_pos)⟩
    exact tie.ge.trans_lt (BerryCrossing.gap_strict m hA.fail_ok hB hA himp)
  refine ⟨C,D,hcC,hD,tot.trans he,tie,pos,?_⟩
  have m₁ := monotone_gap m c d C D (p*t+1) ((1-p)*t) hc hD
    (by positivity) (by positivity) hcC.le hDd.le
  rw [swap_gap m c d _ _,swap_gap m C D _ _] at m₁
  have new : gap m (p*t+1) ((1-p)*t) C D ≤ gap m (p*t+1) ((1-p)*t) c d :=
    neg_le_neg_iff.mp m₁
  have gain : 0 < gap m (p*t+1) ((1-p)*t) C D :=
    pos.trans_le (monotone_gap m _ _ _ _ C D (by positivity) (by positivity)
      hC hD (by linarith) le_rfl)
  have m₂ := monotone_gap m (c+1) d (C+1) D (p*t) ((1-p)*t)
    (by positivity) hD (by positivity) (by positivity) (by linarith) hDd.le
  rw [swap_gap m (c+1) d _ _,swap_gap m (C+1) D _ _] at m₂
  have e₂ : -fresh m p t (c+1) d ≤ max (-fresh m p t (C+1) D) 0 :=
    m₂.trans (le_max_left _ _)
  have cmp : c/(c+d) ≤ C/(C+D) := by
    rw [tot]; exact div_le_div_of_nonneg_right hcC.le (by positivity)
  have old : p*gap m (p*t+1) ((1-p)*t) c d < c/(c+d)*(-fresh m p t (c+1) d) := loss
  have u := ((mul_le_mul_of_nonneg_left new hp.le).trans_lt old).trans_le
    ((mul_le_mul_of_nonneg_left e₂ (show 0 ≤ c/(c+d) by positivity)).trans
      (mul_le_mul_of_nonneg_right cmp (le_max_right _ _)))
  unfold fresh gap
  rw [exchange m _ _ _ _ (by positivity) (by positivity)]
  dsimp only
  unfold gap at tie gain
  rw [mass, mul_div_cancel_right₀ _ ht.ne', max_eq_left gain.le,tie,max_self,
    mul_zero,add_zero,sub_neg]
  exact u.trans_le (le_add_of_nonneg_right (mul_nonneg (by positivity) (le_max_right _ _)))

def TieTest : Prop :=
  ∀ (m j : ℕ) (p t C D : ℝ), 3 ≤ j → j+3 ≤ m → 0 < p → 0 < t →
    ((m:ℝ)+1+j)*p ≤ 1 → p*t+1 < C → 0 < D → C+D=t+j →
    gap m (p*t) ((1-p)*t+1) C D = 0 → 0 ≤ fresh (m+1) p t C D

theorem tie_suffices (test : TieTest) : H1 := by
  apply one_prior
  intro m j l p t hp hp1 ht hn _ duel
  obtain ⟨C,D,hC,hD,he,tie,_,neg⟩ := reversal_at_tie hp hp1 ht duel
  obtain ⟨hj,hl,_,hm,_⟩ := duel
  exact neg.not_ge (test m j p t C D hj hm hp ht hn
    (by linarith [show (1:ℝ) ≤ l by exact_mod_cast hl]) hD he tie)

end BerryShift
#print axioms BerryShift.unique_tie
#print axioms BerryShift.reversal_at_tie
#print axioms BerryShift.tie_suffices
