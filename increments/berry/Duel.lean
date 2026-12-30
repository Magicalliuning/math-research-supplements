import LinearLow

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- In the remaining low-mean comparison both arms now start from the
-- same beta prior, with an integer history on only one of them.
namespace BerryShift
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange monotone_gap swap_gap equal_actions)

lemma fail_rival (m : ℕ) (p t c d : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) (hc : 0 < c) (hd : 0 < d)
    (win : 0 < gap m (p*t) ((1-p)*t+1) c d) :
    0 < gap m (p*t+1) ((1-p)*t) c d ∧ 0 < fresh m p t c (d+1) := by
  have hu := sub_pos.mpr hp1
  have h := win.trans_le (monotone_gap m _ _ (p*t) ((1-p)*t) c d
    (by positivity) (by positivity) hc hd le_rfl (by linarith))
  have g := monotone_gap m c (d+1) c d (p*t) ((1-p)*t) hc hd (by positivity)
    (by positivity) le_rfl (by linarith)
  rw [swap_gap m c (d+1) _ _, swap_gap m c d _ _] at g
  exact ⟨h.trans_le (monotone_gap m _ _ _ _ c d (by positivity) (by positivity) hc hd
    (by linarith) le_rfl), h.trans_le (neg_le_neg_iff.mp g)⟩

/-- A smaller shortfall at the larger fresh-arm concentration can arise
only if the two success contributions are in the opposite strict order. -/
lemma duel_step (m : ℕ) (p s t c d : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s ≤ t) (hc : 0 < c) (hd : 0 < d)
    (h : ((m:ℝ)+1)*p ≤ 1)
    (succ : max (-fresh m p s (c+1) d) 0 ≤ max (-fresh m p t (c+1) d) 0)
    (fail : max (-fresh m p s c (d+1)) 0 ≤ max (-fresh m p t c (d+1)) 0)
    (bad : max (-fresh (m+1) p t c d) 0 < max (-fresh (m+1) p s c d) 0) :
    0 < gap m (p*t) ((1-p)*t+1) c d ∧
    0 < p*gap m (p*t+1) ((1-p)*t) c d ∧
    p*gap m (p*t+1) ((1-p)*t) c d < c/(c+d)*(-fresh m p t (c+1) d) := by
  have ht := hs.trans_le hst
  have hu := sub_pos.mpr hp1
  have active : 0 < gap m (p*t) ((1-p)*t+1) c d := by
    by_contra! no
    exact bad.not_ge (max_le_max_right _ (neg_le_neg
      (compare_negative m p s t c d hp hp1 hs hst hc hd h succ fail (sub_nonpos.mp no))))
  obtain ⟨a,b⟩ := fail_rival m p t c d hp hp1 ht hc hd active
  have hzero : max (-fresh m p s c (d+1)) 0 = 0 :=
    le_antisymm (fail.trans (max_le (neg_nonpos.mpr b.le) le_rfl)) (le_max_right _ _)
  have neg : fresh (m+1) p s c d < 0 := by
    by_contra! pos
    exact bad.not_ge (max_le ((neg_nonpos.mpr pos).trans (le_max_right _ _)) (le_max_right _ _))
  have expansion :
      fresh (m+1) p s c d =
        p * max (gap m (p*s+1) ((1-p)*s) c d) 0 +
          (1-p)*max (gap m (p*s) ((1-p)*s+1) c d) 0 -
        (c/(c+d)*max (-fresh m p s (c+1) d) 0 +
          d/(c+d)*max (-fresh m p s c (d+1)) 0) := by
    unfold fresh gap
    rw [exchange m _ _ _ _ (by positivity) (by positivity)]
    dsimp only
    rw [mass,mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ hs.ne']
  rw [expansion,hzero,mul_zero,add_zero,sub_neg] at neg
  have g : p*gap m (p*t+1) ((1-p)*t) c d < c/(c+d)*max (-fresh m p t (c+1) d) 0 := by
    have le := mul_le_mul_of_nonneg_left
      ((success_shift m p s t c d hp hp1 hs hst hc hd h).trans (le_max_left _ 0)) hp.le
    exact (le.trans (le_add_of_nonneg_right
      (mul_nonneg hu.le (le_max_right _ _)))).trans_lt
      (neg.trans_le (mul_le_mul_of_nonneg_left succ (by positivity)))
  have up := mul_pos hp a
  rcases le_total 0 (-fresh m p t (c+1) d) with e|e
  · rw [max_eq_left e] at g
    exact ⟨active,up,g⟩
  rw [max_eq_right e,mul_zero] at g
  exact (up.not_ge g.le).elim

def Duel (m j l : ℕ) (p t : ℝ) : Prop :=
  let c := p*t+l
  let d := (1-p)*t+((j:ℝ)-l)
  3 ≤ j ∧ 1 ≤ l ∧ l ≤ j ∧ j+3 ≤ m ∧
    t+j+2+min p (1/7)*(t+j) < (1-p)*t+m ∧
    0 < gap m (p*t) ((1-p)*t+1) c d ∧
    0 < p*gap m (p*t+1) ((1-p)*t) c d ∧
    p*gap m (p*t+1) ((1-p)*t) c d < c/(c+d)*(-fresh m p t (c+1) d)

lemma lattice_path (n : ℕ) (p s t : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s ≤ t)
    (hl : (n:ℝ)*p ≤ 1)
    (none : ∀ m j l : ℕ, m+1+j = n → ¬ Duel m j l p t)
    (h j l : ℕ) (hjl : 1 ≤ l) (hlj : l ≤ j) (hn : h+j = n) :
    let c := p*t+l
    let d := (1-p)*t+((j:ℝ)-l)
    max (-fresh h p s c d) 0 ≤ max (-fresh h p t c d) 0 := by
  have ht := hs.trans_le hst
  have hu := sub_pos.mpr hp1
  induction h generalizing j l with
  | zero =>
    simp only [fresh,gap,pullFirst,pullSecond,value,add_zero,mul_zero,mul_one,mass,
      mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ ht.ne',le_refl]
  | succ m ih =>
    let c := p*t+l
    let d := (1-p)*t+((j:ℝ)-l)
    have hll : (1:ℝ) ≤ l := by exact_mod_cast hjl
    have hj : 1 ≤ j := by omega
    have hc : 0 < c := by unfold c; positivity
    have hd : 0 < d := add_pos_of_pos_of_nonneg (by positivity)
      (sub_nonneg.mpr (by exact_mod_cast hlj))
    have hw : p*t+1 ≤ c := by unfold c; linarith
    have he : c+d = t+j := by unfold c d; ring
    have lim : (m:ℝ)+1+j = n := by exact_mod_cast hn
    have time : ((m:ℝ)+1+1)*p ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith [show (1:ℝ) ≤ j by exact_mod_cast hj]) hp.le).trans hl
    have suc : max (-fresh m p s (c+1) d) 0 ≤ max (-fresh m p t (c+1) d) 0 := by
      have r := ih (j+1) (l+1) (by omega) (by omega) (by omega)
      dsimp only at r
      rw [Nat.cast_succ,Nat.cast_succ,show p*t+((l:ℝ)+1)=c+1 by unfold c;ring,
        show (1-p)*t+((j:ℝ)+1-((l:ℝ)+1))=d by unfold d;ring] at r
      exact r
    have fai : max (-fresh m p s c (d+1)) 0 ≤ max (-fresh m p t c (d+1)) 0 := by
      have r := ih (j+1) l hjl (by omega) (by omega)
      dsimp only at r
      rw [Nat.cast_succ,show (1-p)*t+((j:ℝ)+1-l)=d+1 by unfold d;ring] at r
      exact r
    change max (-fresh (m+1) p s c d) 0 ≤ max (-fresh (m+1) p t c d) 0
    by_contra! bad
    obtain ⟨g,a,b⟩ := duel_step m p s t c d hp hp1 hs hst hc hd (by linarith) suc fai bad
    have j3 := (reach_count m j n p t c d hp hp1 ht hc hd hj he hw hn.le hl g).1
    have opp : t+j+2+min p (1/7)*(t+j) < (1-p)*t+m := by
      by_contra! large
      exact bad.not_ge (restricted (m+1) p s t c d hp hp1 hs hst hc hd
        (by linarith [show (3:ℝ) ≤ j by exact_mod_cast j3])
        (by rw [he,Nat.cast_succ];linarith only [hw,hl,congrArg (fun z => z*p) lim])
        (by rwa [Nat.cast_succ]) (by rw [he,Nat.cast_succ]; linarith only [large]))
    have m3 : (j:ℝ)+2 < m := by
      linarith only [opp,mul_pos hp ht,
        mul_nonneg (le_min hp.le (by norm_num : (0:ℝ) ≤ 1/7)) (show 0 ≤ t+j by positivity)]
    have hv : j+2 < m := by exact_mod_cast m3
    exact none m j l hn ⟨j3,hjl,hlj,hv,opp,g,a,b⟩

end BerryShift
#print axioms BerryShift.duel_step
#print axioms BerryShift.lattice_path
