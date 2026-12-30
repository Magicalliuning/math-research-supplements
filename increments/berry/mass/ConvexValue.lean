import ConvexKernel
import Anti

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- For optimal value see Yaming Yu, doi:10.3150/16-BEJ862.
namespace BerryRuns
open BerryCrossing BerryInformation BerryKernel
noncomputable section

abbrev curve (n : ℕ) (s : ℝ) (B : Arm) (p : ℝ) := V n (prior p s) B
abbrev forced (n : ℕ) (s : ℝ) (B : Arm) (p : ℝ) := commit n (prior p s) B

lemma posterior_win (p : ℝ) {s : ℝ} (hs : 0 < s) :
    win (prior p s) = prior (rise p s) (s+1) := by
  unfold win prior rise
  congr 1
  · rw [div_mul_cancel₀ _ (by positivity)]
  simp only [sub_mul,div_mul_cancel₀ _ (show s+1 ≠ 0 by positivity)]
  ring

lemma posterior_fail (p : ℝ) {s : ℝ} (hs : 0 < s) :
    fail (prior p s) = prior (fall p s) (s+1) := by
  unfold fail prior fall
  congr 1
  · rw [div_mul_cancel₀ _ (by positivity)]
  simp only [sub_mul,div_mul_cancel₀ _ (show s+1 ≠ 0 by positivity)]
  ring

lemma one_forced (n : ℕ) (B : Arm) (p : ℝ) {s : ℝ} (hs : 0 < s) :
    forced (n+1) s B p =
      p + fork s (forced n (s+1) B) (curve n (s+1) B) p := by
  unfold forced curve fork blend
  rw [commit,prior_mean p hs,posterior_win p hs,posterior_fail p hs]
  ring

lemma one_active (n : ℕ) (B : Arm) (p : ℝ) {s : ℝ} (hs : 0 < s) :
    first n (prior p s) B = p + update s (curve n (s+1) B) p := by
  unfold first E curve update blend
  rw [prior_mean p hs,posterior_win p hs,posterior_fail p hs]

lemma one_passive (n : ℕ) (B : Arm) (p s : ℝ) :
    second n (prior p s) B = mean B + blend (mean B)
      (curve n s (win B) p) (curve n s (fail B) p) := rfl

lemma forced_steeper (n : ℕ) {s : ℝ} (hs : 0 < s) {B : Arm} (hb : valid B) :
    steeper (forced n s B) (curve n s B) :=
  fun _ _ hx hy h => slopes n hx.1 hy.2 hs h hb

lemma heaviest {f g : ℝ → ℝ} (hf : Jensen f) (hg : Jensen g) :
    Jensen (fun x => max (f x) (g x)) := by
  intro x y a hx hy ha ha'
  exact max_le ((hf _ _ _ hx hy ha ha').trans (blend_order ha ha' (le_max_left _ _) (le_max_left _ _)))
    ((hg _ _ _ hx hy ha ha').trans (blend_order ha ha' (le_max_right _ _) (le_max_right _ _)))

lemma add_mean {f : ℝ → ℝ} (hf : Jensen f) : Jensen (fun p => p+f p) := by
  intro x y a hx hy ha ha'
  have h := hf x y a hx hy ha ha'
  unfold blend at *
  linarith only [h]

lemma add_passive {f g : ℝ → ℝ} (hf : Jensen f) (hg : Jensen g)
    {u : ℝ} (hu : unit u) : Jensen (fun p => u+blend u (f p) (g p)) := by
  intro x y a hx hy ha ha'
  have h := blend_order hu.1.le hu.2.le (hf _ _ _ hx hy ha ha') (hg _ _ _ hx hy ha ha')
  unfold blend at *
  linarith only [h]

theorem curve_jensen (n : ℕ) {s : ℝ} (hs : 0 < s) {B : Arm} (hb : valid B) :
    Jensen (curve n s B) := by
  induction n generalizing s B with
  | zero => intro x y a _ _ _ _; simp [curve,V,OMA.S_finance_berry_two_armed_bandit.value,blend]
  | succ n ih =>
    have x1 := add_mean (update_jensen (ih (show 0 < s+1 by positivity) hb) hs)
    have x2 := add_passive (ih hs hb.win_ok) (ih hs hb.fail_ok)
        (show unit (mean B) from ⟨hb.mean_pos,hb.mean_lt⟩)
    intro x y a hx hy ha ha'
    have h (p : ℝ) (hp : unit p) :
        curve (n+1) s B p = max (p + update s (curve n (s+1) B) p)
          (mean B + blend (mean B) (curve n s (win B) p) (curve n s (fail B) p)) := by
      rw [curve,bellman _ (prior_ok hp.1 hp.2 hs) hb,one_active _ _ _ hs,one_passive]
    rw [h _ hx,h _ hy,h _ (between hx hy ha ha')]
    exact heaviest x1 x2 _ _ _ hx hy ha ha'

theorem forced_jensen (n : ℕ) {s : ℝ} (hs : 0 < s) {B : Arm} (hb : valid B) :
    Jensen (forced n s B) := by
  induction n generalizing s with
  | zero => intro x y a _ _ _ _; simp [forced,commit,blend]
  | succ n ih =>
    have h : 0 < s+1 := by positivity
    intro x y a hx hy ha ha'
    rw [one_forced _ _ x hs,one_forced _ _ y hs,one_forced _ _ _ hs]
    exact add_mean (fork_jensen (ih h) (curve_jensen n h hb)
      (forced_steeper n h hb) hs) _ _ _ hx hy ha ha'

theorem curve_mass (n : ℕ) {s t p : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hp : unit p) {B : Arm} (hb : valid B) : curve n t B p ≤ curve n s B p := by
  induction n generalizing s t p B with
  | zero => exact le_rfl
  | succ n ih =>
    have ht := hs.trans_le hst
    have h : 0 < s+1 := by positivity
    have e : s+1 ≤ t+1 := by linarith
    have hm := wider (curve_jensen n h hb) hp hs hst
    unfold curve
    rw [bellman n (prior_ok hp.1 hp.2 ht) hb,bellman n (prior_ok hp.1 hp.2 hs) hb,
      one_active _ _ _ ht,one_active _ _ _ hs,one_passive,one_passive]
    exact max_le_max (add_le_add le_rfl ((blend_order hp.1.le hp.2.le
      (ih h e (up hp ht) hb) (ih h e (down hp ht) hb)).trans hm))
      (add_le_add le_rfl (blend_order hb.mean_pos.le hb.mean_lt.le
        (ih hs hst hp hb.win_ok) (ih hs hst hp hb.fail_ok)))

theorem forced_mass (n : ℕ) {s t p : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hp : unit p) {B : Arm} (hb : valid B) : forced n t B p ≤ forced n s B p := by
  induction n generalizing s t p with
  | zero => exact le_rfl
  | succ n ih =>
    have ht := hs.trans_le hst
    have h : 0 < s+1 := by positivity
    have e : s+1 ≤ t+1 := by linarith
    have hm := fork_wider (forced_jensen n h hb) (curve_jensen n h hb)
      (forced_steeper n h hb) hp hs hst
    rw [one_forced _ _ _ ht,one_forced _ _ _ hs]
    exact add_le_add le_rfl ((blend_order hp.1.le hp.2.le
      (ih h e (up hp ht)) (curve_mass n h e (down hp ht) hb)).trans hm)

end
end BerryRuns
#print axioms BerryRuns.curve_jensen
#print axioms BerryRuns.forced_jensen
#print axioms BerryRuns.curve_mass
#print axioms BerryRuns.forced_mass
