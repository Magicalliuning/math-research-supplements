import YangMillsOrderedHeat

/-! Ordered cutoff limits for fixed reflected stacks and sector estimates. -/
namespace YangMillsSectorLimit
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsPhaseInfrared YangMillsOrderedHeat Filter
open scoped Topology
noncomputable section

/-- A fixed stack represented by a separated Wilson test has bounded normalized
moment on the same mesh-then-volume filter used in the reconstruction. -/
theorem stack_bounded {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    {T : Hierarchy C} (P : T.Properties order) (a : WilsonProbe C)
    (M : ℕ × ℕ → ℝ) (rep : ∀ᶠ z in cutoffs, M z = a.finiteReading z.2 (order z.1)) :
    ∃ B : ℝ, ∀ᶠ z in cutoffs, M z ≤ B := by
  refine ⟨a.limitReading T + 1, ?_⟩
  filter_upwards [rep,(probe_limit P a).eventually_le_const (lt_add_one _)] with z hz hb
  exact hz.trans_le hb

/-- Removing a fixed-threshold initial exceptional set after the final
exceptional contribution has been made small. No rate on p is required. -/
theorem vanish_by_threshold {ι : Type*} {l : Filter ι} {p e w : ι → ℝ} {B : ℝ}
    (hp : Tendsto p l (𝓝 0)) (he : Tendsto e l (𝓝 0))
    (pos : ∀ᶠ i in l, 0 ≤ w i)
    (cap : ∀ t : ℝ, 1 ≤ t → ∀ᶠ i in l, w i ≤ t*p i+B/t+e i) :
    Tendsto w l (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact pos.mono fun _ hi => ha.trans_le hi
  · intro a ha
    let t := max 1 (2*|B|/a+1)
    have ht : 1 ≤ t := le_max_left _ _
    have ht0 : 0 < t := by linarith
    have ht' : 2*|B|/a+1 ≤ t := le_max_right _ _
    have hB : B/t < a := by
      apply (div_lt_iff₀ ht0).2
      have h := (div_le_iff₀ ha).1 (show 2*|B|/a ≤ t-1 by linarith)
      nlinarith [le_abs_self B,abs_nonneg B]
    have hlim : Tendsto (fun i => t*p i+B/t+e i) l (𝓝 (B/t)) := by
      simpa using ((hp.const_mul t).add_const (B/t)).add he
    filter_upwards [cap t ht,hlim.eventually_lt_const hB] with i hi hi'
    exact hi.trans_lt hi'
end
end YangMillsSectorLimit
