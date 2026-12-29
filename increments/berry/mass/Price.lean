import ConvexValue

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryCrossing BerryInformation BerryKernel
open BerryAllowance (run)
noncomputable section

lemma reserve_fresh_sharp (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) {B : Arm} (hb : valid B) :
    reserve n B (prior p s) - reserve n B (prior p t) ≤ n*(p*(t-s)) := by
  rw [regret n (prior_ok hp hp1 hs) hb,regret n (prior_ok hp hp1 (hs.trans hst)) hb]
  have e : commit n (prior p t) B ≤ commit n (prior p s) B :=
    forced_mass n hs hst.le ⟨hp,hp1⟩ hb
  linarith only [fresh_V n p s t hp hp1 hs hst hb,e]

lemma quarter {A Z : Arm} {d : ℝ} (ha : valid A) (hz : valid Z)
    (h : 1 ≤ A.1) (hZ : Z.1=A.1+d) (hz2 : Z.2=A.2) (hd : 0 ≤ d) :
    mean Z-mean A ≤ d/4 := by
  have h1 := ha.mass_pos
  have h2 := hz.mass_pos
  have eq : (mean Z-mean A)*(mass Z*mass A) = d*A.2 := by
    rw [sub_mul,mean,mean,← mul_assoc,div_mul_cancel₀ _ h2.ne',
      mul_comm (mass Z),← mul_assoc,div_mul_cancel₀ _ h1.ne']
    unfold mass
    rw [hZ,hz2]
    ring
  have e : mass A ≤ mass Z := by unfold mass;rw [hZ,hz2];linarith
  have u : 4*A.2 ≤ mass A*mass A := by
    unfold mass
    linarith only [sq_nonneg (A.1-A.2),mul_le_mul_of_nonneg_right h ha.2.le]
  apply le_of_mul_le_mul_right _ (mul_pos h2 h1)
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_right e h1.le)) hd]

theorem right_quarter (n : ℕ) (p s t : ℝ) (i : ℕ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t) (hi : 0 < i)
    {B : Arm} (hb : valid B) :
    reserve n (fail (run p t i)) B - reserve n (fail (run p s i)) B ≤
      n*(p*(t-s)/4) := by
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
  have hz : mean Z-mean C ≤ p*(t-s)/4 := by
    refine quarter ac az ?_ ?_ ?_ (mul_nonneg hp.le (sub_nonneg.mpr hst.le))
    · simp only [C,fail,run,post,Nat.cast_zero,sub_zero]
      have e : (1:ℝ) ≤ i := by exact_mod_cast hi
      linarith [mul_pos hp hs]
    · simp only [Z,C,fail,run,post,Nat.cast_zero]
      ring
    simp [C,Z,post]
  have hr := reserve_mono n aa hb az x
  have hv := V_lip n ac hb az y
  have hl := passive_order n hb ac az y
  have eqz := regret n hb az
  have eqc := regret n hb ac
  rw [V_swap n B Z] at eqz
  rw [V_swap n B C] at eqc
  change reserve n A B-reserve n C B ≤ _
  linarith only [hr,hv,hl,eqz,eqc,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) n)]

lemma price (n : ℕ) (p s t : ℝ) (i : ℕ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t) (hi : 0 < i) :
    reserve n (fail (run p t i)) (prior p s) - reserve n (fail (run p s i)) (prior p t) ≤
      5/4*n*(p*(t-s)) := by
  have u := right_quarter n p s t i hp hp1 hs hst hi (prior_ok hp hp1 hs)
  have a : valid (fail (run p s i)) := (post_ok hp hp1 hs (Nat.zero_le i)).fail_ok
  have v := reserve_fresh_sharp n p s t hp hp1 hs hst a
  linarith only [u,v]

/-- After two successes the remaining per-draw failure probability is at most s/2. -/
lemma strong_first (n : ℕ) (p s : ℝ) (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s)
    {B : Arm} (hb : valid B) :
    p*(1-(n:ℝ)*s/2) ≤ score n (prior p s) B := by
  match n with
  | 0 => simpa [score] using hp1.le
  | 1 =>
    rw [score,prior_mean p hs]
    simp [score,reserve]
    nlinarith
  | m+2 =>
    have a := prior_ok hp hp1 hs
    have f : 1-mean (win (prior p s)) ≤ s := by
      rw [mean_complement a.win_ok,win_mass,prior_mass,sub_sub_cancel]
      change (1-p)*s/(s+1) ≤ s
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have g : 1-mean (win (win (prior p s))) ≤ s/2 := by
      rw [mean_complement a.win_ok.win_ok,win_mass,win_mass,prior_mass,sub_sub_cancel]
      change (1-p)*s/(s+1+1) ≤ s/2
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have e : 1-((m:ℝ)+2)*s/2 ≤ score (m+1) (win (prior p s)) B := by
      rw [score]
      have m0 := Nat.cast_nonneg (α:=ℝ) m
      have u := lower_wins m a.win_ok.win_ok hb
      have v := mul_le_mul_of_nonneg_left g m0
      have w := mul_le_mul_of_nonneg_right a.win_ok.mean_lt.le
        (show 0 ≤ (m:ℝ)*(s/2) by positivity)
      linarith only [f,w,mul_le_mul_of_nonneg_left
        (show 1-(m:ℝ)*(s/2) ≤ score m (win (win (prior p s))) B by linarith only [u,v])
        a.win_ok.mean_pos.le, mul_nonneg (sub_nonneg.mpr a.win_ok.mean_lt.le)
          (reserve_nn m (fail (win (prior p s))) hb)]
    rw [score,prior_mean p hs]
    push_cast
    exact (mul_le_mul_of_nonneg_left e hp.le).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp1.le) (reserve_nn _ _ hb)))

end
end BerryRuns
#print axioms BerryRuns.price
#print axioms BerryRuns.strong_first
