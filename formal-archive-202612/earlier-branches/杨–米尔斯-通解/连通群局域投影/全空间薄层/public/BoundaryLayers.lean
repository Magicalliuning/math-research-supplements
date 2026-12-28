import Mathlib

open Filter Topology

namespace BoundaryLayers

/-- Unit coefficient directions range over a compact set. Local window
norms converge along those directions. If every limit direction has
unbounded window norms, globally normalized coefficients tend to zero. -/
theorem coefficient_escape {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} (compact : IsCompact K)
    (v : ℕ → X) (direction : ∀ n, v n ∈ K)
    (b : ℕ → ℝ) (pos : ∀ n, 0 ≤ b n)
    (window : ℕ → ℕ → ℝ) (limit : ℕ → X → ℝ)
    (normalized : ∀ n r, b n * window r n ≤ 1)
    (local_limit : ∀ (p : ℕ → ℕ), Tendsto p atTop atTop →
      ∀ x ∈ K, Tendsto (v ∘ p) atTop (𝓝 x) →
        ∀ r, Tendsto (window r ∘ p) atTop (𝓝 (limit r x)))
    (infinite_norm : ∀ x ∈ K, ∀ M : ℝ, ∃ r, M < limit r x) :
    Tendsto b atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall
    (fun n => ha.trans_le (pos n)), ?_⟩
  intro e he
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose p hp hlarge using h
  have htop : Tendsto p atTop atTop :=
    tendsto_atTop_mono hp tendsto_id
  obtain ⟨x, hx, f, hf, hconv⟩ :=
    compact.tendsto_subseq (x := v ∘ p) (fun n => direction (p n))
  obtain ⟨r, hr⟩ := infinite_norm x hx (1 / e)
  have hw := local_limit (p ∘ f) (htop.comp hf.tendsto_atTop) x hx hconv r
  obtain ⟨j, hj⟩ := ((tendsto_order.mp hw).1 (1 / e) hr).exists
  change 1 / e < window r (p (f j)) at hj
  have ht := (div_lt_iff₀ he).mp hj
  have hpos : 0 < window r (p (f j)) := lt_trans (by positivity) hj
  have ha := mul_le_mul_of_nonneg_right (hlarge (f j)) hpos.le
  linarith only [ht, ha, normalized (p (f j)) r]

/-- The bounded window contributes at most C times the coefficient
size. The unit target controls the residual window uniformly. -/
theorem vanishing_overlap (b a : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0))
    (split : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ᶠ n in atTop, |a n| ≤ e + C * b n) :
    Tendsto a atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro e he
  obtain ⟨C, hc⟩ := split (e / 2) (half_pos he)
  have hz : Tendsto (fun n => C * b n) atTop (𝓝 0) := by
    simpa using hb.const_mul C
  filter_upwards [hc, (tendsto_order.mp hz).2 (e / 2) (half_pos he)] with n h1 h2
  rw [Real.dist_eq, sub_zero]
  linarith only [h1, h2]

end BoundaryLayers
#print axioms BoundaryLayers.coefficient_escape
#print axioms BoundaryLayers.vanishing_overlap
