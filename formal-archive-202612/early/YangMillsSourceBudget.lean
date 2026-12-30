import YangMillsInfrared

/-! A logarithmic estimate for a sequence of source normalizations and the
fixed action gain needed for a word's rare-event contribution to disappear. -/
namespace YangMillsSourceBudget
open Filter
open scoped Topology

theorem sublinear_budget (x b : ℕ → ℝ) (hx : Tendsto x atTop atTop)
    (step : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      b (n+1)-b n ≤ ε*(x (n+1)-x n)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, b n ≤ δ*x n := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp (step (δ/2) (half_pos hδ))
  have hsum : ∀ n, j ≤ n → b n ≤ b j+(δ/2)*(x n-x j) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => linarith [hj n hn]
  let C := b j - (δ/2)*x j
  filter_upwards [eventually_ge_atTop j, hx.eventually_ge_atTop (C/(δ/2))] with n hn hC
  have h := (div_le_iff₀ (half_pos hδ)).mp hC
  dsimp only [C] at h
  linarith [hsum n hn]

/-- h is a fixed gain in the bare action, s the limiting inverse-coupling
slope, d the total engineering dimension including any catalogue exponent. -/
theorem vanishing_of_fixed_gain (x β w : ℕ → ℝ) (hx : Tendsto x atTop atTop)
    {s d h : ℝ} (hh : 0 < h) (hd : d < s*h) (hw : ∀ n, 0 ≤ w n)
    (running : Tendsto (fun n => β n / x n) atTop (𝓝 s))
    (cost : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      w n ≤ Real.exp ((d+ε)*x n - β n*h)) :
    Tendsto w atTop (𝓝 0) := by
  let ε := (s*h-d)/(2*(1+h))
  have hε : 0 < ε := div_pos (sub_pos.mpr hd) (by positivity)
  have hneg : d+ε-(s-ε)*h < 0 := by
    have he : ε*(2*(1+h)) = s*h-d := by
      dsimp only [ε]
      field_simp
    nlinarith
  have he := Real.tendsto_exp_atBot.comp (hx.const_mul_atTop_of_neg hneg)
  apply squeeze_zero' (Filter.Eventually.of_forall hw) _ he
  filter_upwards [cost ε hε, running.eventually (lt_mem_nhds (show s-ε < s by linarith)),
    hx.eventually_gt_atTop 0] with n hn hr hp
  apply hn.trans
  apply Real.exp_le_exp.mpr
  have hβ := (lt_div_iff₀ hp).mp hr
  nlinarith [mul_le_mul_of_nonneg_right hβ.le hh.le]

end YangMillsSourceBudget
