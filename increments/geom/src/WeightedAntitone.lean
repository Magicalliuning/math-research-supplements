import MixClosure

/-!
# Weighted 1D Antitone Density Coupling (Wang–Wang Theorem 3.2) and Full `MixBody` Closure

This module proves a self-contained duality formulation of **Wang–Wang (2016)
Theorem 3.2** for arbitrary continuous, nonnegative, antitone densities on `[0, 1]`,
and uses it to upgrade frusta and general-dimension monotone concave fiber bodies
(`D ≥ 3`) to full `MixBody` objects (closed under arbitrary products, pyramids,
iterated frusta, and invertible affine maps):

* `Wang.WeightedAntitone.antitone_density_weighted`:
  For every continuous, nonnegative, antitone `p : ℝ → ℝ` on `[0, 1]` with
  `0 < area p` and mean `μ = mean p`, and every `m : ℕ` with `2 ≤ m` and
  `1 ≤ m * μ`, **`Weighted (law p) m μ`** holds (arbitrary nonnegative weights
  `w i ∈ [0, T]` summing to `m * T`).
  The proof requires zero discretization or weak limits of measures: it maximizes
  the sum of tilted prefix-average minima `Φ(a) = ∑_i min_t (F_i(t) - a λ_i (t - 2μ))`,
  extracts compactly convergent left/right contact points `s_i, t_i`, greedily
  switches coordinates to bracket `[mμ, 2mμ]`, applies `choose_lengths` +
  `weighted_test (m := 2)` + `avg_contact`, and concludes by `balance_mono`.
* `Wang.WeightedAntitone.MixBody.frustum`:
  For ANY `MixBody M K` (no symmetry required) and ANY taper `a ∈ [0, 1]`,
  **`MixBody (volume.prod M) (frustum a K)`** holds — closing the `MixBody`
  algebra under arbitrary iterated frusta, products, pyramids, and affine maps.
* `Wang.WeightedAntitone.MixBody.monotone_fiber`:
  For ANY `Weighted (uniform M B) 2 0` base `B ⊆ E` with `0 ∈ B` and
  `2 ≤ finrank ℝ E` (total dimension `D ≥ 3`), and ANY continuous, concave,
  antitone `g : [0, 1] → ℝ≥0` with `g 0 > 0`, the monotone fiber body
  `band [0, 1] B g 0` is a full **`MixBody`**.
* Explicit new `MixBody` corollaries in all dimensions `D ≥ 3`:
  - `hemisphere_mix`: every closed unit hemisphere `H_D` (`D ≥ 3`) is a `MixBody`;
  - `spherical_cap_mix`: every closed spherical cap `C_{D,h}` (`D ≥ 3, h ∈ [0, 1)`) is a `MixBody`;
  - `curved_box_mix`: every curved hyperbox over `[-1, 1]^d` (`d ≥ 2`) is a `MixBody`;
  - `hemisphere_product`: Cartesian products `H_p × H_q` (`p, q ≥ 3`) are `MixBody` and `Exact n` for all `n ≥ p + q + 1`;
  - `hemisphere_pyramid`: cones/pyramids over hemispheres `H_d` (`d ≥ 3`) are `MixBody`, strictly asymmetric, not `2`-mixable, and `Exact n` for all `n ≥ d + 2`.
-/

noncomputable section
open MeasureTheory Set Filter Topology SimplexCone Wang Wang.Strip Wang.MonotoneFiber
open scoped ENNReal
open OMA.S_finance_convex_body_complete_mixability

namespace Wang.WeightedAntitone

/-! ## Section 1: Heterogeneous Weighted Interval Mixing and Contact Extraction -/

section WeightedInterval

/-- Weighted heterogeneous interval mixing via `weighted_test (m := 2)`:
if `∑_i f_i(x_i) ≥ 0` on `{x ∈ [0, 1]^n | ∑_i lam_i x_i = T0}` and
`W_i ∈ [0, min(lam_i v_i, e)]` satisfy `∑ lam_i v_i = T0 + e` and `∑ W_i = 2e`,
then the corresponding averages over `[v_i - w_i, v_i]` (`w_i = W_i / lam_i`)
have nonnegative sum. -/
private lemma weighted_interval_mix {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {T0 e : ℝ} (he : 0 ≤ e)
    {f : Fin n → ℝ → ℝ} (hf : ∀ i, Continuous (f i))
    (ht : ∀ x : Fin n → ℝ, (∀ i, x i ∈ Icc (0:ℝ) 1) → ∑ i, lam i * x i = T0 →
      0 ≤ ∑ i, f i (x i))
    (v W : Fin n → ℝ) (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
    (hW : ∀ i, W i ∈ Icc (0:ℝ) (min (lam i * v i) e))
    (hs : ∑ i, lam i * v i = T0 + e) (hl : ∑ i, W i = 2 * e) :
    let w : Fin n → ℝ := fun i => if lam i = 0 then 0 else W i / lam i
    (∀ i, w i ∈ Icc (0:ℝ) (v i)) ∧ 0 ≤ ∑ i, average (f i) (v i) (w i) := by
  intro w
  have hw_mem (i : Fin n) : w i ∈ Icc (0:ℝ) (v i) := by
    by_cases h0 : lam i = 0
    · simp only [w, h0, ↓reduceIte]; exact ⟨le_rfl, (hv i).1⟩
    · have hp : 0 < lam i := lt_of_le_of_ne (hlam i) (Ne.symm h0)
      simp only [w, h0, ↓reduceIte]
      exact ⟨div_nonneg (hW i).1 hp.le,
        (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact (hW i).2.trans (min_le_left _ _))⟩
  have hlw (i : Fin n) : lam i * w i = W i := by
    by_cases h0 : lam i = 0
    · have hW0 : W i = 0 :=
        le_antisymm ((hW i).2.trans ((min_le_left _ _).trans (by simp [h0]))) (hW i).1
      simp [w, h0, hW0]
    · simp only [w, h0, ↓reduceIte]
      exact mul_div_cancel₀ _ h0
  refine ⟨hw_mem, ?_⟩
  rcases he.eq_or_lt with h0 | hp
  · have hW0 (i : Fin n) : W i = 0 :=
      le_antisymm ((hW i).2.trans ((min_le_right _ e).trans_eq h0.symm)) (hW i).1
    have hw0 (i : Fin n) : w i = 0 := by
      by_cases hl0 : lam i = 0
      · simp [w, hl0]
      · simp [w, hl0, hW0 i]
    simp only [hw0, avg_zero]
    exact ht v hv (by rw [hs, ← h0, add_zero])
  · let g : Fin n → Vec 2 → ℝ := fun i x => f i (v i - w i + w i * x 0)
    have hg (i : Fin n) : Continuous (g i) := (hf i).comp (by fun_prop)
    have hc (i : Fin n) : W i ∈ Icc (0:ℝ) e := ⟨(hW i).1, (hW i).2.trans (min_le_right _ e)⟩
    have hi (i : Fin n) : (∫ x, g i x ∂simple 2) = average (f i) (v i) (w i) :=
      avg_via_simple (hf i) (v i) (w i)
    simp_rw [← hi]
    refine weighted_test (m := 2) le_rfl W hp hc (by simpa using hl) g hg ?_
    intro z hz hz'
    apply ht (fun i => v i - w i + w i * z i 0)
    · intro i
      obtain ⟨h₁, h₂⟩ := mem_unit (hz i) 0
      exact ⟨add_nonneg (sub_nonneg.mpr (hw_mem i).2) (mul_nonneg (hw_mem i).1 h₁),
        by linarith [mul_le_mul_of_nonneg_left h₂ (hw_mem i).1, (hv i).2]⟩
    · calc ∑ i, lam i * (v i - w i + w i * z i 0)
          = ∑ i, (lam i * v i - lam i * w i + (lam i * w i) * z i 0) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i, lam i * v i) - (∑ i, W i) + ∑ i, W i * z i 0 := by
            simp_rw [hlw, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = T0 := by rw [hs, hl, hz']; ring

/-- Maximizing `Φ(a) = ∑_i min_{t ∈ [0, 1]} (F_i(t) - a lam_i (t - 2u))` yields a
common slope `a*` and contact minimizers `s_i, t_i ∈ [0, 1]` bracketing `2 m u`. -/
private lemma weighted_contact_points {n : ℕ} {lam : Fin n → ℝ} (_hlam : ∀ i, 0 ≤ lam i)
    {M u : ℝ} (hM : 0 < M) (hsum : ∑ i, lam i = M) (hu : 2 * u ∈ Ioo (0:ℝ) 1)
    (F : Fin n → ℝ → ℝ) (hF : ∀ i, Continuous (F i)) :
    ∃ (a : ℝ) (b s t : Fin n → ℝ),
      (∀ i, s i ∈ Icc (0:ℝ) 1 ∧ t i ∈ Icc (0:ℝ) 1) ∧
      (∀ i, F i (s i) - a * lam i * (s i - 2 * u) = b i) ∧
      (∀ i, F i (t i) - a * lam i * (t i - 2 * u) = b i) ∧
      (∀ i, ∀ x ∈ Icc (0:ℝ) 1, b i ≤ F i x - a * lam i * (x - 2 * u)) ∧
      ∑ i, lam i * s i ≤ 2 * M * u ∧ 2 * M * u ≤ ∑ i, lam i * t i := by
  let G : Fin n → ℝ → ℝ → ℝ := fun i a x => F i x - a * lam i * (x - 2 * u)
  have hG_cont (i : Fin n) : Continuous (Function.uncurry (G i)) := by
    unfold G Function.uncurry
    exact (hF i).comp continuous_snd |>.sub
      ((continuous_fst.mul continuous_const).mul (continuous_snd.sub continuous_const))
  let bi : Fin n → ℝ → ℝ := fun i a => sInf (G i a '' Icc (0:ℝ) 1)
  have hbi_cont (i : Fin n) : Continuous (bi i) :=
    isCompact_Icc.continuous_sInf (f := G i) (hG_cont i)
  have hmin (i : Fin n) (a : ℝ) :
      ∃ x ∈ Icc (0:ℝ) 1, bi i a = G i a x ∧ ∀ z ∈ Icc (0:ℝ) 1, G i a x ≤ G i a z :=
    isCompact_Icc.exists_sInf_image_eq_and_le ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (show Continuous (G i a) by unfold G; exact (hF i).sub (by fun_prop)).continuousOn
  let Φ : ℝ → ℝ := fun a => ∑ i, bi i a
  have hΦ_cont : Continuous Φ := continuous_finsetSum _ fun i _ => hbi_cont i
  -- Coercivity: `Φ a ≤ Φ 0` outside `[-R, R]`.
  have h1m2u : 0 < 1 - 2 * u := sub_pos.mpr hu.2
  have h2u : 0 < 2 * u := hu.1
  have hΦ_pos (a : ℝ) : Φ a ≤ (∑ i, F i 1) - a * M * (1 - 2 * u) := by
    have hle (i : Fin n) : bi i a ≤ F i 1 - a * lam i * (1 - 2 * u) := by
      obtain ⟨x, _, ex, hx⟩ := hmin i a
      rw [ex]; exact hx 1 (right_mem_Icc.mpr zero_le_one)
    calc Φ a ≤ ∑ i, (F i 1 - a * lam i * (1 - 2 * u)) := Finset.sum_le_sum fun i _ => hle i
      _ = (∑ i, F i 1) - ∑ i, (a * (1 - 2 * u)) * lam i := by
          rw [Finset.sum_sub_distrib]; congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, F i 1) - (a * (1 - 2 * u)) * ∑ i, lam i := by rw [← Finset.mul_sum]
      _ = (∑ i, F i 1) - a * M * (1 - 2 * u) := by rw [hsum]; ring
  have hΦ_neg (a : ℝ) : Φ a ≤ (∑ i, F i 0) + a * M * (2 * u) := by
    have hle (i : Fin n) : bi i a ≤ F i 0 + a * lam i * (2 * u) := by
      obtain ⟨x, _, ex, hx⟩ := hmin i a
      rw [ex]
      have h0 := hx 0 (left_mem_Icc.mpr zero_le_one)
      dsimp only [G] at h0
      linarith
    calc Φ a ≤ ∑ i, (F i 0 + a * lam i * (2 * u)) := Finset.sum_le_sum fun i _ => hle i
      _ = (∑ i, F i 0) + ∑ i, (a * (2 * u)) * lam i := by
          rw [Finset.sum_add_distrib]; congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, F i 0) + (a * (2 * u)) * ∑ i, lam i := by rw [← Finset.mul_sum]
      _ = (∑ i, F i 0) + a * M * (2 * u) := by rw [hsum]; ring
  let R : ℝ := max 1 (max (((∑ i, F i 1) - Φ 0) / (M * (1 - 2 * u)) + 1)
    (((∑ i, F i 0) - Φ 0) / (M * (2 * u)) + 1))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨astar, ha_mem, ha_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -R ≤ R)) hΦ_cont.continuousOn
  have ha_global (a : ℝ) : Φ a ≤ Φ astar := by
    have h0_le : Φ 0 ≤ Φ astar := ha_max ⟨by linarith, hR_pos.le⟩
    by_cases hhi : R < a
    · have hR_ge1 : ((∑ i, F i 1) - Φ 0) / (M * (1 - 2 * u)) + 1 ≤ R :=
        (le_max_left _ _).trans (le_max_right (1 : ℝ) _)
      have hR1 : ((∑ i, F i 1) - Φ 0) / (M * (1 - 2 * u)) < a := by linarith
      have hmul := (div_lt_iff₀ (mul_pos hM h1m2u)).mp hR1
      have h1 := hΦ_pos a
      nlinarith
    · by_cases hlo : a < -R
      · have hR_ge2 : ((∑ i, F i 0) - Φ 0) / (M * (2 * u)) + 1 ≤ R :=
          (le_max_right _ _).trans (le_max_right (1 : ℝ) _)
        have hR2 : ((∑ i, F i 0) - Φ 0) / (M * (2 * u)) < -a := by linarith
        have hmul := (div_lt_iff₀ (mul_pos hM h2u)).mp hR2
        have h2 := hΦ_neg a
        nlinarith
      · exact ha_max ⟨by linarith, by linarith⟩
  -- Compact box `[0, 1]^n`
  have hbox_comp : IsCompact {y : Fin n → ℝ | ∀ i, y i ∈ Icc (0:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  -- Right perturbation `a* + ε_k` → contact minimizer `t` with `2 M u ≤ ∑ lam_i t_i`.
  have hε_pos (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hε_tend : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht_seq : ∀ k : ℕ, ∃ y : Fin n → ℝ, (∀ i, y i ∈ Icc (0:ℝ) 1) ∧
      (∀ i, G i (astar + 1 / ((k : ℝ) + 1)) (y i) = bi i (astar + 1 / ((k : ℝ) + 1))) ∧
      2 * M * u ≤ ∑ i, lam i * y i := by
    intro k
    let ε := (1 : ℝ) / ((k : ℝ) + 1)
    choose y hy_mem hy_eq _ using fun i => hmin i (astar + ε)
    refine ⟨y, hy_mem, fun i => (hy_eq i).symm, ?_⟩
    have hopt : Φ (astar + ε) ≤ Φ astar := ha_global (astar + ε)
    have hstep (i : Fin n) : bi i astar ≤ bi i (astar + ε) + ε * lam i * (y i - 2 * u) := by
      obtain ⟨x, _, ex, hx⟩ := hmin i astar
      have h1 : bi i astar ≤ G i astar (y i) := by rw [ex]; exact hx (y i) (hy_mem i)
      have h2 : G i astar (y i) = G i (astar + ε) (y i) + ε * lam i * (y i - 2 * u) := by
        dsimp only [G]; ring
      rw [← hy_eq i] at h2
      linarith
    have hsum_step : Φ astar ≤ Φ (astar + ε) + ε * (∑ i, lam i * y i - 2 * M * u) := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
      have hlin : ∑ i, ε * lam i * (y i - 2 * u) = ε * (∑ i, lam i * y i - 2 * M * u) := by
        calc ∑ i, ε * lam i * (y i - 2 * u)
            = ∑ i, (ε * (lam i * y i) - ε * (2 * u) * lam i) :=
              Finset.sum_congr rfl fun i _ => by ring
          _ = ε * (∑ i, lam i * y i) - ε * (2 * u) * (∑ i, lam i) := by
              simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = ε * (∑ i, lam i * y i - 2 * M * u) := by rw [hsum]; ring
      rw [Finset.sum_add_distrib, hlin] at this
      exact this
    have hnn : 0 ≤ ε * (∑ i, lam i * y i - 2 * M * u) := by linarith
    have hsub := nonneg_of_mul_nonneg_right hnn (hε_pos k)
    linarith
  choose tk htk_mem htk_eq htk_sum using ht_seq
  obtain ⟨t, ht_box, φt, hφt_mono, hφt_tend⟩ :=
    hbox_comp.tendsto_subseq (x := tk) (fun k => htk_mem k)
  have ht_mem (i : Fin n) : t i ∈ Icc (0:ℝ) 1 := ht_box i
  have ht_eq (i : Fin n) : G i astar (t i) = bi i astar := by
    have h1 : Tendsto (fun k => G i (astar + 1 / ((φt k : ℝ) + 1)) (tk (φt k) i)) atTop
        (𝓝 (G i astar (t i))) := by
      have ha_t : Tendsto (fun k => astar + 1 / ((φt k : ℝ) + 1)) atTop (𝓝 astar) := by
        simpa using tendsto_const_nhds.add (hε_tend.comp hφt_mono.tendsto_atTop)
      have hy_t : Tendsto (fun k => tk (φt k) i) atTop (𝓝 (t i)) :=
        (continuous_apply i).continuousAt.tendsto.comp hφt_tend
      exact (hG_cont i).continuousAt.tendsto.comp (ha_t.prodMk_nhds hy_t)
    have h2 : Tendsto (fun k => bi i (astar + 1 / ((φt k : ℝ) + 1))) atTop (𝓝 (bi i astar)) := by
      have ha_t : Tendsto (fun k => astar + 1 / ((φt k : ℝ) + 1)) atTop (𝓝 astar) := by
        simpa using tendsto_const_nhds.add (hε_tend.comp hφt_mono.tendsto_atTop)
      exact (hbi_cont i).continuousAt.tendsto.comp ha_t
    have h1' : Tendsto (fun k => bi i (astar + 1 / ((φt k : ℝ) + 1))) atTop (𝓝 (G i astar (t i))) :=
      h1.congr fun k => htk_eq (φt k) i
    exact tendsto_nhds_unique h1' h2
  have ht_sum : 2 * M * u ≤ ∑ i, lam i * t i := by
    have hcont_s : Continuous (fun y : Fin n → ℝ => ∑ i, lam i * y i) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    exact ge_of_tendsto (hcont_s.continuousAt.tendsto.comp hφt_tend)
      (Eventually.of_forall fun k => htk_sum (φt k))
  -- Left perturbation `a* - ε_k` → contact minimizer `s` with `∑ lam_i s_i ≤ 2 M u`.
  have hs_seq : ∀ k : ℕ, ∃ y : Fin n → ℝ, (∀ i, y i ∈ Icc (0:ℝ) 1) ∧
      (∀ i, G i (astar - 1 / ((k : ℝ) + 1)) (y i) = bi i (astar - 1 / ((k : ℝ) + 1))) ∧
      ∑ i, lam i * y i ≤ 2 * M * u := by
    intro k
    let ε := (1 : ℝ) / ((k : ℝ) + 1)
    choose y hy_mem hy_eq _ using fun i => hmin i (astar - ε)
    refine ⟨y, hy_mem, fun i => (hy_eq i).symm, ?_⟩
    have hopt : Φ (astar - ε) ≤ Φ astar := ha_global (astar - ε)
    have hstep (i : Fin n) : bi i astar ≤ bi i (astar - ε) - ε * lam i * (y i - 2 * u) := by
      obtain ⟨x, _, ex, hx⟩ := hmin i astar
      have h1 : bi i astar ≤ G i astar (y i) := by rw [ex]; exact hx (y i) (hy_mem i)
      have h2 : G i astar (y i) = G i (astar - ε) (y i) - ε * lam i * (y i - 2 * u) := by
        dsimp only [G]; ring
      rw [← hy_eq i] at h2
      linarith
    have hsum_step : Φ astar ≤ Φ (astar - ε) + ε * (2 * M * u - ∑ i, lam i * y i) := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
      have hlin : ∑ i, (bi i (astar - ε) - ε * lam i * (y i - 2 * u)) =
          Φ (astar - ε) + ε * (2 * M * u - ∑ i, lam i * y i) := by
        calc ∑ i, (bi i (astar - ε) - ε * lam i * (y i - 2 * u))
            = (∑ i, bi i (astar - ε)) - ∑ i, (ε * (lam i * y i) - ε * (2 * u) * lam i) := by
              rw [Finset.sum_sub_distrib]
              congr 1; exact Finset.sum_congr rfl fun i _ => by ring
          _ = Φ (astar - ε) - (ε * (∑ i, lam i * y i) - ε * (2 * u) * (∑ i, lam i)) := by
              simp only [Φ, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = Φ (astar - ε) + ε * (2 * M * u - ∑ i, lam i * y i) := by rw [hsum]; ring
      rw [hlin] at this
      exact this
    have hnn : 0 ≤ ε * (2 * M * u - ∑ i, lam i * y i) := by linarith
    have hsub := nonneg_of_mul_nonneg_right hnn (hε_pos k)
    linarith
  choose sk hsk_mem hsk_eq hsk_sum using hs_seq
  obtain ⟨s, hs_box, φs, hφs_mono, hφs_tend⟩ :=
    hbox_comp.tendsto_subseq (x := sk) (fun k => hsk_mem k)
  have hs_mem (i : Fin n) : s i ∈ Icc (0:ℝ) 1 := hs_box i
  have hs_eq (i : Fin n) : G i astar (s i) = bi i astar := by
    have h1 : Tendsto (fun k => G i (astar - 1 / ((φs k : ℝ) + 1)) (sk (φs k) i)) atTop
        (𝓝 (G i astar (s i))) := by
      have ha_s : Tendsto (fun k => astar - 1 / ((φs k : ℝ) + 1)) atTop (𝓝 astar) := by
        simpa using tendsto_const_nhds.sub (hε_tend.comp hφs_mono.tendsto_atTop)
      have hy_s : Tendsto (fun k => sk (φs k) i) atTop (𝓝 (s i)) :=
        (continuous_apply i).continuousAt.tendsto.comp hφs_tend
      exact (hG_cont i).continuousAt.tendsto.comp (ha_s.prodMk_nhds hy_s)
    have h2 : Tendsto (fun k => bi i (astar - 1 / ((φs k : ℝ) + 1))) atTop (𝓝 (bi i astar)) := by
      have ha_s : Tendsto (fun k => astar - 1 / ((φs k : ℝ) + 1)) atTop (𝓝 astar) := by
        simpa using tendsto_const_nhds.sub (hε_tend.comp hφs_mono.tendsto_atTop)
      exact (hbi_cont i).continuousAt.tendsto.comp ha_s
    have h1' : Tendsto (fun k => bi i (astar - 1 / ((φs k : ℝ) + 1))) atTop (𝓝 (G i astar (s i))) :=
      h1.congr fun k => hsk_eq (φs k) i
    exact tendsto_nhds_unique h1' h2
  have hs_sum : ∑ i, lam i * s i ≤ 2 * M * u := by
    have hcont_s : Continuous (fun y : Fin n → ℝ => ∑ i, lam i * y i) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    exact le_of_tendsto (hcont_s.continuousAt.tendsto.comp hφs_tend)
      (Eventually.of_forall fun k => hsk_sum (φs k))
  refine ⟨astar, fun i => bi i astar, s, t, fun i => ⟨hs_mem i, ht_mem i⟩,
    hs_eq, ht_eq, ?_, hs_sum, ht_sum⟩
  intro i x hx
  obtain ⟨z, _, ez, hz⟩ := hmin i astar
  dsimp only; rw [ez]; exact hz x hx

/-- Greedy coordinate switch between `s` and `t`: produces `v i ∈ {s i, t i}`
with `M u ≤ ∑ lam_i v_i ≤ 2 M u`, provided `1 ≤ M u` and `lam i ∈ [0, 1]`. -/
private lemma weighted_endpoints {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, lam i ∈ Icc (0:ℝ) 1)
    {M u : ℝ} (hT : 1 ≤ M * u) {s t : Fin n → ℝ}
    (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (ht : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hlo : ∑ i, lam i * s i ≤ 2 * M * u) (hhi : 2 * M * u ≤ ∑ i, lam i * t i) :
    ∃ v : Fin n → ℝ, (∀ i, v i = s i ∨ v i = t i) ∧
      M * u ≤ ∑ i, lam i * v i ∧ ∑ i, lam i * v i ≤ 2 * M * u := by
  let vp : ℕ → Fin n → ℝ := fun r i => if i.val < r then t i else s i
  let S : ℕ → ℝ := fun r => ∑ i, lam i * vp r i
  let P : ℕ → Prop := fun r => S r ≤ 2 * M * u
  have hP0 : P 0 := by
    change ∑ i : Fin n, lam i * (if i.val < 0 then t i else s i) ≤ 2 * M * u
    simpa using hlo
  let r := Nat.findGreatest P n
  have hr_le : r ≤ n := Nat.findGreatest_le n
  have hPr : P r := Nat.findGreatest_spec (Nat.zero_le n) hP0
  have hlow : M * u ≤ S r := by
    rcases hr_le.eq_or_lt with hr_eq | hr_lt
    · have hSn : S n = ∑ i, lam i * t i :=
        Finset.sum_congr rfl fun i _ => by simp [vp, i.isLt]
      rw [hr_eq, hSn]; linarith
    · have hnot : ¬ P (r + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self r) hr_lt
      change ¬ (S (r + 1) ≤ 2 * M * u) at hnot
      push Not at hnot
      let j0 : Fin n := ⟨r, hr_lt⟩
      have hdiff : S (r + 1) - S r = lam j0 * (t j0 - s j0) := by
        dsimp only [S]
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have hrest : ∑ i ∈ Finset.univ.erase j0, (lam i * vp (r + 1) i - lam i * vp r i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hne : i.val ≠ r := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
          have hiff : i.val < r + 1 ↔ i.val < r := by omega
          simp [vp, hiff]
        rw [hrest, add_zero]
        have h1 : j0.val < r + 1 := Nat.lt_succ_self r
        have h2 : ¬ j0.val < r := lt_irrefl r
        simp only [vp, h1, h2, ↓reduceIte]; ring
      have hstep : lam j0 * (t j0 - s j0) ≤ 1 := by
        have hts : t j0 - s j0 ≤ 1 := by linarith [(ht j0).2, (hs j0).1]
        nlinarith [(hlam j0).1, (hlam j0).2, hts]
      linarith
  refine ⟨vp r, fun i => by by_cases h : i.val < r <;> simp [vp, h], hlow, hPr⟩

end WeightedInterval

/-! ## Section 2: Wang–Wang Theorem 3.2 (`antitone_density_weighted`) -/

section AntitoneWeighted

/-- **Weighted Heterogeneous Antitone Density Test**:
For any continuous, nonnegative, antitone `p` on `[0, 1]` with `0 < area p` and
mean `μ`, any `m ≥ 2` with `1 ≤ m * μ`, any normalized weights `lam i ∈ [0, 1]`
summing to `m`, and any continuous `f_i` nonnegative on
`{x ∈ [0, 1]^n | ∑ lam_i x_i = m * μ}`, we have `0 ≤ ∑_i ∫_0^1 p(t) f_i(t) dt`. -/
theorem antitone_density_test_weighted {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_nn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p x) (hp_anti : AntitoneOn p (Icc (0:ℝ) 1))
    (hp_pos : 0 < area p) {m n : ℕ} (hm : 2 ≤ m) (h1 : 1 ≤ (m : ℝ) * mean p)
    {lam : Fin n → ℝ} (hlam : ∀ i, lam i ∈ Icc (0:ℝ) 1) (hsum : ∑ i, lam i = (m : ℝ))
    {f : Fin n → ℝ → ℝ} (hf : ∀ i, Continuous (f i))
    (ht : ∀ x : Fin n → ℝ, (∀ i, x i ∈ Icc (0:ℝ) 1) →
      ∑ i, lam i * x i = (m : ℝ) * mean p → 0 ≤ ∑ i, f i (x i)) :
    0 ≤ ∑ i, ∫ t in (0:ℝ)..1, p t * f i t := by
  let u := mean p
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  rcases antitone_constant_or_mean_lt_half hp_cont hp_anti hp_pos with hconst | hlt
  · -- Constant density: `law p = uniform [0, 1]`, directly via `interval_body`!
    have hmean : u = 1 / 2 := by
      have hm0 : (∫ x in (0:ℝ)..1, (x - 1 / 2) * p x) = 0 := by
        have he : (∫ x in (0:ℝ)..1, (x - 1 / 2) * p x) =
            ∫ x in (0:ℝ)..1, (x - 1 / 2) * p 0 := by
          apply intervalIntegral.integral_congr
          intro x hx; rw [uIcc_of_le zero_le_one] at hx; dsimp only; rw [hconst x hx]
        rw [he, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _),
          integral_id, intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      rw [antitone_moment_at hp_cont hp_pos] at hm0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm0).resolve_right hp_pos.ne')
    have h0 : 0 ≤ p 0 := hp_nn 0 (left_mem_Icc.mpr zero_le_one)
    have hW : Weighted (beta 1) m (1 / (((1 : ℕ) : ℝ) + 1)) :=
      Weighted.weaken (height_weighted (d := 1) (by decide)) (by decide) hm
    obtain ⟨π, hπ, hsupp, hmarg⟩ := hW lam 1 one_pos hlam (by rw [hsum, mul_one])
    have hae_box : ∀ᵐ x ∂π, ∀ i, x i ∈ Icc (0:ℝ) 1 := by
      apply ae_all_iff.mpr; intro i
      apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
      rw [hmarg i]
      exact (beta_ae 1).mono fun _ h => Ioo_subset_Icc_self h
    have hnn_int : 0 ≤ ∫ x, (∑ i, f i (x i)) ∂π := by
      apply integral_nonneg_of_ae
      filter_upwards [hae_box, hsupp] with x hx hlv
      apply ht x hx
      have hlv' : ∑ i, lam i * x i = (∑ i, lam i) * (1 / ((1 : ℕ) + 1 : ℝ)) := by
        simpa only [level, mem_ofPred_eq, smul_eq_mul] using hlv
      rw [hlv', hsum]
      change (m : ℝ) * (1 / (((1 : ℕ) : ℝ) + 1)) = (m : ℝ) * u
      rw [hmean]; norm_num
    have hint_i (i : Fin n) : Integrable (fun x : Fin n → ℝ => f i (x i)) π := by
      have hi1 : Integrable (f i) (beta 1) := by
        have hcomp : IntegrableOn (f i) (Icc (0:ℝ) 1) := (hf i).continuousOn.integrableOn_compact isCompact_Icc
        have hbeta : beta 1 = volume.restrict (Icc (0:ℝ) 1) := by
          unfold beta
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
          simp [dens, show (fun _ : ℝ => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
        rw [hbeta]
        exact hcomp
      have hm_i : π.map (fun x : Fin n → ℝ => x i) = beta 1 := hmarg i
      rw [← hm_i] at hi1
      exact (integrable_map_measure (hf i).aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp hi1
    have hsum_int : (∫ x, (∑ i, f i (x i)) ∂π) = ∑ i, ∫ t in (0:ℝ)..1, f i t := by
      rw [integral_finsetSum Finset.univ (fun i _ => hint_i i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hm_i : π.map (fun x : Fin n → ℝ => x i) = beta 1 := hmarg i
      have := (integral_map (μ := π) (measurable_pi_apply i).aemeasurable
        (hf i).aestronglyMeasurable).symm
      rw [hm_i, beta_integral] at this
      simpa [dens] using this
    rw [hsum_int] at hnn_int
    have hfactor : (∑ i, ∫ t in (0:ℝ)..1, p t * f i t) =
        p 0 * ∑ i, ∫ t in (0:ℝ)..1, f i t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht; rw [uIcc_of_le zero_le_one] at ht; dsimp only; rw [hconst t ht]
    rw [hfactor]
    exact mul_nonneg h0 hnn_int
  · -- Strictly non-constant case: `0 < 2u < 1`.
    have hu_pos : 0 < u := antitone_mean_pos hp_cont hp_nn hp_anti hp_pos
    have h2u : 2 * u ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨a, b, s, t, hst, hs_eq, ht_eq, hb_min, hs_sum, ht_sum⟩ :=
      weighted_contact_points (fun i => (hlam i).1) hm_pos hsum h2u
        (fun i => initial (f i)) (fun i => initial_cont (hf i))
    obtain ⟨v, hv_or, hv_lo, hv_hi⟩ := weighted_endpoints hlam h1
      (fun i => (hst i).1) (fun i => (hst i).2) hs_sum ht_sum
    have hv_mem (i : Fin n) : v i ∈ Icc (0:ℝ) 1 := by
      rcases hv_or i with h | h <;> rw [h]
      · exact (hst i).1
      · exact (hst i).2
    let B : Fin n → ℝ := fun i => lam i * v i
    have hB_mem (i : Fin n) : B i ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg (hlam i).1 (hv_mem i).1, mul_le_one₀ (hlam i).2 (hv_mem i).1 (hv_mem i).2⟩
    obtain ⟨W, hW, hW_sum⟩ := choose_lengths h1 B hB_mem hv_lo
      (by linarith : ∑ i, B i ≤ 2 * ((m : ℝ) * mean p))
    -- Shifted test functions `ft i x := f i x - 2 * a * lam i * (x - u)`.
    let ft : Fin n → ℝ → ℝ := fun i => shifted (f i) u (a * lam i)
    have hft_cont (i : Fin n) : Continuous (ft i) := shifted_cont (hf i) u (a * lam i)
    have hft_tested : ∀ x : Fin n → ℝ, (∀ i, x i ∈ Icc (0:ℝ) 1) →
        ∑ i, lam i * x i = (m : ℝ) * u → 0 ≤ ∑ i, ft i (x i) := by
      intro x hx hxs
      have hlin : ∑ i, 2 * (a * lam i) * (x i - u) = 0 := by
        calc ∑ i, 2 * (a * lam i) * (x i - u)
            = ∑ i, (2 * a * (lam i * x i) - 2 * a * u * lam i) :=
              Finset.sum_congr rfl fun i _ => by ring
          _ = 2 * a * (∑ i, lam i * x i) - 2 * a * u * (∑ i, lam i) := by
              simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = 0 := by rw [hxs, hsum]; ring
      have h0 := ht x hx hxs
      simp only [ft, shifted, Finset.sum_sub_distrib, hlin, sub_zero]
      exact h0
    have hmix := weighted_interval_mix (fun i => (hlam i).1) (sub_nonneg.mpr hv_lo)
      hft_cont hft_tested v W hv_mem hW (add_sub_cancel _ _).symm hW_sum
    have hle_b (i : Fin n) : average (ft i) (v i) (if lam i = 0 then 0 else W i / lam i) ≤ b i := by
      have hmin_i (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : b i ≤ initial (ft i) z := by
        rw [show initial (ft i) z = initial (f i) z - a * lam i * (z - 2 * u) by
          simpa [ft] using initial_shifted (hf i) u (a * lam i) z]
        exact hb_min i z hz
      have hv_eq_b : initial (ft i) (v i) = b i := by
        rw [show initial (ft i) (v i) = initial (f i) (v i) - a * lam i * (v i - 2 * u) by
          simpa [ft] using initial_shifted (hf i) u (a * lam i) (v i)]
        rcases hv_or i with h | h <;> rw [h]
        · exact hs_eq i
        · exact ht_eq i
      exact avg_contact (hft_cont i) (hv_mem i) hmin_i hv_eq_b (hmix.1 i)
    have hsum_b : 0 ≤ ∑ i, b i :=
      hmix.2.trans (Finset.sum_le_sum fun i _ => hle_b i)
    -- Aggregate `G(x) := ∑_i ft i x`: its primitive is nonnegative on `[0, 1]`,
    -- so `balance_mono` finishes!
    let G : ℝ → ℝ := fun x => ∑ i, ft i x
    have hG_cont : Continuous G := continuous_finsetSum _ fun i _ => hft_cont i
    have hG_prim : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ primitive G x := by
      intro x hx
      have hprim_eq : primitive G x = ∑ i, primitive (ft i) x := by
        unfold primitive G
        exact intervalIntegral.integral_finsetSum fun i _ => (hft_cont i).intervalIntegrable 0 x
      rw [hprim_eq]
      have hge (i : Fin n) : x * b i ≤ primitive (ft i) x := by
        rw [primitive, ← initial_integral]
        have hb' : b i ≤ initial (ft i) x := by
          rw [show initial (ft i) x = initial (f i) x - a * lam i * (x - 2 * u) by
            simpa [ft] using initial_shifted (hf i) u (a * lam i) x]
          exact hb_min i x hx
        exact mul_le_mul_of_nonneg_left hb' hx.1
      calc (0 : ℝ) ≤ x * ∑ i, b i := mul_nonneg hx.1 hsum_b
        _ = ∑ i, x * b i := Finset.mul_sum _ _ _
        _ ≤ ∑ i, primitive (ft i) x := Finset.sum_le_sum fun i _ => hge i
    have hmon := balance_mono hp_cont hG_cont hp_anti hG_prim
    have hz : balance p G 0 = 0 := by simp [balance, frozen, primitive]
    have hbal : 0 ≤ balance p G 1 := hz.symm.trans_le
      (hmon (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one)
    have hG_int : 0 ≤ ∫ x in (0:ℝ)..1, p x * G x :=
      hbal.trans (sub_le_self _ (mul_nonneg (hp_nn 1 (right_mem_Icc.mpr zero_le_one))
        (hG_prim 1 (right_mem_Icc.mpr zero_le_one))))
    have hshift_i (i : Fin n) :
        (∫ x in (0:ℝ)..1, p x * ft i x) = ∫ x in (0:ℝ)..1, p x * f i x := by
      have he : (fun x => p x * ft i x) =
          fun x => p x * f i x - 2 * (a * lam i) * ((x - u) * p x) := by
        funext x; dsimp only [ft, shifted]; ring
      have h1i : Continuous (fun x => p x * f i x) := hp_cont.mul (hf i)
      have h2i : Continuous (fun x => 2 * (a * lam i) * ((x - u) * p x)) := by fun_prop
      rw [he, intervalIntegral.integral_sub (h1i.intervalIntegrable _ _) (h2i.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, antitone_moment hp_cont hp_pos, mul_zero, sub_zero]
    have hsum_G : (∫ x in (0:ℝ)..1, p x * G x) = ∑ i, ∫ x in (0:ℝ)..1, p x * f i x := by
      have he : (fun x => p x * G x) = fun x => ∑ i, p x * ft i x := by
        funext x; dsimp only [G]; exact Finset.mul_sum _ _ _
      have hi (i : Fin n) : IntervalIntegrable (fun x => p x * ft i x) volume 0 1 :=
        (show Continuous fun x => p x * ft i x from hp_cont.mul (hft_cont i)).intervalIntegrable _ _
      rw [he, intervalIntegral.integral_finsetSum (fun i _ => hi i)]
      exact Finset.sum_congr rfl fun i _ => hshift_i i
    rwa [← hsum_G]

/-- **Wang–Wang (2016) Theorem 3.2 (`antitone_density_weighted`)**:
Every continuous, nonnegative, antitone density `p` on `[0, 1]` with `0 < area p`
and mean `μ` satisfies **`Weighted (law p) m μ`** for every `m ≥ 2` with `1 ≤ m * μ`. -/
theorem antitone_density_weighted {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_nn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p x) (hp_anti : AntitoneOn p (Icc (0:ℝ) 1))
    (hp_pos : 0 < area p) {m : ℕ} (hm : 2 ≤ m) (h1 : 1 ≤ (m : ℝ) * mean p) :
    Weighted (law p) m (mean p) := by
  have := antitone_prob hp_cont hp_nn hp_pos
  intro n w T hT hw hsum
  let C : Set (Fin n → ℝ) :=
    {x | ∀ i, x i ∈ Icc (0:ℝ) 1} ∩ level w ((∑ i, w i) • mean p)
  have hC_comp : IsCompact C :=
    (isCompact_pi_infinite fun _ : Fin n => isCompact_Icc).inter_right (level_closed _ _)
  have hC_ne : C.Nonempty := by
    have hm_pos := antitone_mean_pos hp_cont hp_nn hp_anti hp_pos
    have hm_le := antitone_mean_le_half hp_cont hp_anti hp_pos
    refine ⟨fun _ => mean p, fun _ => ⟨hm_pos.le, by linarith⟩, ?_⟩
    change ∑ i, w i • mean p = (∑ i, w i) • mean p
    rw [← Finset.sum_smul]
  suffices h : Joint C (fun _ => law p) by
    obtain ⟨π, hπ, hC, hm_π⟩ := h
    exact ⟨π, hπ, hC.mono fun _ hx => hx.2, hm_π⟩
  apply JointMoment.joint hC_comp
  intro f
  have hcont : Continuous (fun x : Fin n → ℝ => ∑ i, f i (x i)) :=
    continuous_finsetSum _ fun i _ => (f i).continuous.comp (continuous_apply i)
  obtain ⟨x0, hx0, hmin⟩ := hC_comp.exists_isMinOn hC_ne hcont.continuousOn
  refine ⟨x0, hx0, ?_⟩
  let lam : Fin n → ℝ := fun i => w i / T
  have hlam (i : Fin n) : lam i ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (hw i).1 hT.le, (div_le_one hT).mpr (hw i).2⟩
  have hlam_sum : ∑ i, lam i = (m : ℝ) := by
    dsimp only [lam]
    rw [← Finset.sum_div, hsum, mul_div_cancel_right₀ _ hT.ne']
  -- Shift `f i` by constants `c_i = f i (x0 i)` so `∑ (f i (x i) - c_i) ≥ 0` on `C`.
  let g : Fin n → ℝ → ℝ := fun i t => f i t - f i (x0 i)
  have hg_cont (i : Fin n) : Continuous (g i) := (f i).continuous.sub continuous_const
  have hg_tested : ∀ x : Fin n → ℝ, (∀ i, x i ∈ Icc (0:ℝ) 1) →
      ∑ i, lam i * x i = (m : ℝ) * mean p → 0 ≤ ∑ i, g i (x i) := by
    intro x hx hxs
    have hxC : x ∈ C := by
      refine ⟨hx, ?_⟩
      change ∑ i, w i • x i = (∑ i, w i) • mean p
      simp only [smul_eq_mul]
      have hw_eq (i : Fin n) : w i * x i = T * (lam i * x i) := by
        dsimp only [lam]; field_simp [hT.ne']
      simp_rw [hw_eq, ← Finset.mul_sum, hxs, hsum]
      ring
    have hle := hmin hxC
    change ∑ i, f i (x0 i) ≤ ∑ i, f i (x i) at hle
    simp only [g, Finset.sum_sub_distrib]; linarith
  have hpos_int := antitone_density_test_weighted hp_cont hp_nn hp_anti hp_pos hm h1
    hlam hlam_sum hg_cont hg_tested
  have heval (i : Fin n) :
      (∫ t in (0:ℝ)..1, p t * g i t) =
        area p * ((∫ t, f i t ∂law p) - f i (x0 i)) := by
    have he : (fun t => p t * g i t) = fun t => p t * f i t - f i (x0 i) * p t := by
      funext t; dsimp only [g]; ring
    have h1i : Continuous (fun t => p t * f i t) := hp_cont.mul (f i).continuous
    have h2i : Continuous (fun t => f i (x0 i) * p t) := continuous_const.mul hp_cont
    rw [he, intervalIntegral.integral_sub (h1i.intervalIntegrable _ _) (h2i.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      antitone_integral hp_cont hp_nn hp_pos (f i)]
    change (∫ t in (0:ℝ)..1, p t * f i t) - f i (x0 i) * area p =
      area p * ((area p)⁻¹ * (∫ t in (0:ℝ)..1, p t * f i t) - f i (x0 i))
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, mul_comm (area p)]
  simp_rw [heval, ← Finset.mul_sum] at hpos_int
  have hdiff := nonneg_of_mul_nonneg_right hpos_int hp_pos
  rw [Finset.sum_sub_distrib] at hdiff
  linarith

end AntitoneWeighted

/-! ## Section 3: Full `MixBody` Closure for Frusta and Monotone Concave Fibers (`D ≥ 3`) -/

section MixBodyUpgrades

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
    {M : Measure E} [M.IsAddHaarMeasure] {K B : Set E}

/-- **Unified Theorem C (`MixBody.frustum`)**:
For ANY `MixBody M K` (arbitrary dimension `d`, NO symmetry assumed) and ANY
truncation `a ∈ [0, 1]`, the frustum `frustum a K` is ITSELF a **`MixBody`**!
Hence `MixBody` is closed under arbitrary iterated frusta, products, pyramids,
and invertible affine transformations. -/
theorem MixBody.frustum (hK : MixBody M K) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    MixBody (volume.prod M) (MonotoneFiber.frustum a K) := by
  obtain ⟨hbody, c, hc⟩ := hK
  have := hbody.prob M
  let d := Module.finrank ℝ E
  let r : ℝ → ℝ := fun z => 1 - a * z
  let p : ℝ → ℝ := fun z => (r z) ^ d
  have hr_w : Width r := taper_width ha
  have hp_cont : Continuous p := hr_w.cont.pow d
  have hp_nn : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ p z := fun z hz => pow_nonneg (hr_w.nn hz) d
  have hp_anti : AntitoneOn p (Icc (0:ℝ) 1) := fun x hx y hy hxy =>
    pow_le_pow_left₀ (hr_w.nn hy) (hr_w.anti hx hy hxy) d
  have hp_pos : 0 < area p := by
    apply intervalIntegral.integral_pos zero_lt_one hp_cont.continuousOn
      (fun z hz => hp_nn z (Ioc_subset_Icc_self hz))
    exact ⟨0, left_mem_Icc.mpr zero_le_one, by simp [p, r]⟩
  have := antitone_prob hp_cont hp_nn hp_pos
  have hmean_lo : 1 / ((d : ℝ) + 2) ≤ mean p := width_pow_mean_lower hr_w d
  have h1 : 1 ≤ ((d + 2 : ℕ) : ℝ) * mean p := by
    have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    calc (1 : ℝ) = ((d : ℝ) + 2) * (1 / ((d : ℝ) + 2)) := (mul_one_div_cancel hd2.ne').symm
      _ ≤ ((d : ℝ) + 2) * mean p := mul_le_mul_of_nonneg_left hmean_lo hd2.le
      _ = ((d + 2 : ℕ) : ℝ) * mean p := by push_cast; ring
  have hratio : ((d : ℝ) + 1) ≤ ((d : ℝ) + 2) * (1 - a * mean p) := taper_ratio_bound d ha
  have hband : ((law p).prod (uniform M K)).map (stretch r (fun _ => 0)) =
      uniform (volume.prod M) (MonotoneFiber.frustum a K) := by
    apply band_uniform volume M isCompact_Icc hbody.1 hr_w.cont continuous_const
      (fun z hz => hr_w.nn hz) (inv_nonneg.mpr hp_pos.le)
    rfl
  refine ⟨Body.frustum_body hbody ha, (mean p, (1 - a * mean p) • c), ?_⟩
  rw [← hband, Module.finrank_prod, Module.finrank_self, Nat.add_comm 1, show d + 1 + 1 = d + 2 from rfl]
  intro n w T hT hw hsum
  obtain ⟨ρ, hρ, hz, hm⟩ :=
    antitone_density_weighted hp_cont hp_nn hp_anti hp_pos (m := d + 2) (by omega) h1 w T hT hw hsum
  have hz_box : ∀ᵐ z ∂ρ, ∀ i, z i ∈ Icc (0:ℝ) 1 := by
    apply ae_all_iff.mpr; intro i
    apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
    rw [hm i]
    exact (law_inside p).mono fun _ h => Ioo_subset_Icc_self h
  rw [Prod.smul_mk]
  apply section_joint isCompact_Icc hbody.1
    ((law_inside p).mono fun _ ht => Ioo_subset_Icc_self ht)
    (hbody.support M) hc hr_w.cont continuous_const
  refine ⟨ρ, hρ, ?_, hm⟩
  filter_upwards [hz, hz_box] with z hz hz_box
  have hsum_z : ∑ i, w i * z i = (∑ i, w i) * mean p := by
    simpa only [level, mem_ofPred_eq, smul_eq_mul] using hz
  have hsum_r : ∑ i, w i * r (z i) = (∑ i, w i) * (1 - a * mean p) := by
    calc ∑ i, w i * (1 - a * z i)
        = (∑ i, w i) - a * ∑ i, w i * z i := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, w i) * (1 - a * mean p) := by rw [hsum_z]; ring
  let T' : ℝ := ((∑ i, w i) * (1 - a * mean p)) / ((d : ℝ) + 1)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hT_le : T ≤ T' := by
    dsimp only [T']
    rw [le_div_iff₀ hd1_pos, hsum]
    have hmul := mul_le_mul_of_nonneg_right hratio hT.le
    push_cast at hsum ⊢
    nlinarith
  refine ⟨by simpa only [smul_eq_mul] using hsum_z, ?_, T', hT.trans_le hT_le, ?_, ?_⟩
  · simp only [zero_add, smul_smul, ← Finset.sum_smul, hsum_r]
  · intro i
    exact ⟨mul_nonneg (hw i).1 (hr_w.nn (hz_box i)),
      (mul_le_of_le_one_right (hw i).1 (hr_w.upper (hz_box i))).trans ((hw i).2.trans hT_le)⟩
  · simp only [hsum_r, T', Nat.cast_add, Nat.cast_one]
    exact (mul_div_cancel₀ _ hd1_pos.ne').symm

/-- **Unified Theorem D (`MixBody.monotone_fiber`)**:
For ANY `Weighted (uniform M B) 2 0` base `B ⊆ E` with `0 ∈ B` and `2 ≤ finrank ℝ E`
(total dimension `D ≥ 3`), and ANY normalized concave antitone width `r`, the
monotone fiber body `band [0, 1] B r 0` is a full **`MixBody`**! -/
theorem MixBody.monotone_fiber_width (hB : Body B) (h0B : (0 : E) ∈ B)
    (hW : Weighted (uniform M B) 2 0) (hd2 : 2 ≤ Module.finrank ℝ E)
    {r : ℝ → ℝ} (hr : Width r) :
    MixBody (volume.prod M) (band (Icc (0:ℝ) 1) B r (fun _ => 0)) := by
  have := hB.prob M
  let d := Module.finrank ℝ E
  let p : ℝ → ℝ := fun x => (r x) ^ d
  have hp_cont : Continuous p := hr.cont.pow d
  have hp_nn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p x := fun x hx => pow_nonneg (hr.nn hx) d
  have hp_anti : AntitoneOn p (Icc (0:ℝ) 1) := fun x hx y hy hxy =>
    pow_le_pow_left₀ (hr.nn hy) (hr.anti hx hy hxy) d
  have hp_pos : 0 < area p := by
    apply intervalIntegral.integral_pos zero_lt_one hp_cont.continuousOn
      (fun x hx => hp_nn x (Ioc_subset_Icc_self hx))
    exact ⟨0, left_mem_Icc.mpr zero_le_one, by simp [p, hr.start]⟩
  have := antitone_prob hp_cont hp_nn hp_pos
  have hmean_lo : 1 / ((d : ℝ) + 2) ≤ mean p := width_pow_mean_lower hr d
  have hmean_hi : mean p ≤ 1 / 2 := antitone_mean_le_half hp_cont hp_anti hp_pos
  have h1 : 1 ≤ ((d + 2 : ℕ) : ℝ) * mean p := by
    have hd2' : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    calc (1 : ℝ) = ((d : ℝ) + 2) * (1 / ((d : ℝ) + 2)) := (mul_one_div_cancel hd2'.ne').symm
      _ ≤ ((d : ℝ) + 2) * mean p := mul_le_mul_of_nonneg_left hmean_lo hd2'.le
      _ = ((d + 2 : ℕ) : ℝ) * mean p := by push_cast; ring
  have hband : ((law p).prod (uniform M B)).map (stretch r (fun _ => 0)) =
      uniform (volume.prod M) (band (Icc (0:ℝ) 1) B r (fun _ => 0)) := by
    apply band_uniform volume M isCompact_Icc hB.1 hr.cont continuous_const
      (fun x hx => hr.nn hx) (inv_nonneg.mpr hp_pos.le)
    rfl
  refine ⟨Body.fiber_body hB h0B hr, (mean p, (0 : E)), ?_⟩
  rw [← hband, Module.finrank_prod, Module.finrank_self, Nat.add_comm 1, show d + 1 + 1 = d + 2 from rfl]
  intro n w T hT hw hsum
  obtain ⟨ρ, hρ, hz, hm⟩ :=
    antitone_density_weighted hp_cont hp_nn hp_anti hp_pos (m := d + 2) (by omega) h1 w T hT hw hsum
  have hz_box : ∀ᵐ z ∂ρ, ∀ i, z i ∈ Icc (0:ℝ) 1 := by
    apply ae_all_iff.mpr; intro i
    apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
    rw [hm i]
    exact (law_inside p).mono fun _ h => Ioo_subset_Icc_self h
  rw [Prod.smul_mk]
  apply section_joint isCompact_Icc hB.1
    ((law_inside p).mono fun _ ht => Ioo_subset_Icc_self ht)
    (hB.support M) hW hr.cont continuous_const
  refine ⟨ρ, hρ, ?_, hm⟩
  filter_upwards [hz, hz_box] with z hz hz_box
  have hsum_z : ∑ i, w i * z i = (∑ i, w i) * mean p := by
    simpa only [level, mem_ofPred_eq, smul_eq_mul] using hz
  have hlow : (∑ i, w i) * (1 - mean p) ≤ ∑ i, w i * r (z i) := by
    have hpt : ∀ i, w i * (1 - z i) ≤ w i * r (z i) := fun i =>
      mul_le_mul_of_nonneg_left (hr.lower (hz_box i)) (hw i).1
    calc (∑ i, w i) * (1 - mean p)
        = (∑ i, w i) - ∑ i, w i * z i := by rw [hsum_z]; ring
      _ = ∑ i, w i * (1 - z i) := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      _ ≤ ∑ i, w i * r (z i) := Finset.sum_le_sum fun i _ => hpt i
  have hd_cast : (4 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ d + 2 by omega)
  have h2T : 2 * T ≤ ∑ i, w i * r (z i) := by
    have h1m : (1 / 2 : ℝ) ≤ 1 - mean p := by linarith
    have h4 : (2 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) * (1 - mean p) := by nlinarith [hd_cast, h1m]
    have hmul : 2 * T ≤ (((d + 2 : ℕ) : ℝ) * T) * (1 - mean p) := by
      have := mul_le_mul_of_nonneg_right h4 hT.le
      linarith
    have : 2 * T ≤ (∑ i, w i) * (1 - mean p) := by rwa [hsum]
    exact this.trans hlow
  let T' : ℝ := (∑ i, w i * r (z i)) / 2
  have hT_le : T ≤ T' := by dsimp only [T']; linarith
  refine ⟨by simpa only [smul_eq_mul] using hsum_z, by simp, T', hT.trans_le hT_le, ?_, ?_⟩
  · intro i
    exact ⟨mul_nonneg (hw i).1 (hr.nn (hz_box i)),
      (mul_le_of_le_one_right (hw i).1 (hr.upper (hz_box i))).trans ((hw i).2.trans hT_le)⟩
  · simp only [T', Nat.cast_ofNat]; ring

/-- Unnormalized version of `MixBody.monotone_fiber_width` for any continuous,
concave, antitone `g : [0, 1] → ℝ≥0` with `g 0 > 0`. -/
theorem MixBody.monotone_fiber (hB : Body B) (h0B : (0 : E) ∈ B)
    (hW : Weighted (uniform M B) 2 0) (hd2 : 2 ≤ Module.finrank ℝ E)
    {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (0:ℝ) 1))
    (hv : ConcaveOn ℝ (Icc (0:ℝ) 1) g) (hanti : AntitoneOn g (Icc (0:ℝ) 1))
    (h0 : 0 < g 0) (h1 : 0 ≤ g 1) :
    MixBody (volume.prod M) (band (Icc (0:ℝ) 1) B g (fun _ => 0)) := by
  obtain ⟨r, hr, hre⟩ := normalize_width hc hv hanti h0 h1
  let Escale : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (scaleE (g 0) h0)
  have hR : band (Icc (0:ℝ) 1) B g (fun _ => 0) =
      Escale '' band (Icc (0:ℝ) 1) B r (fun _ => 0) := by
    ext ⟨t, y⟩
    rw [mem_band_zero]
    constructor
    · rintro ⟨ht, x, hx, rfl⟩
      refine ⟨(t, r t • x), mem_band_zero.mpr ⟨ht, x, hx, rfl⟩, ?_⟩
      change (t, g 0 • (r t • x)) = (t, g t • x)
      rw [hre t ht, smul_smul, mul_div_cancel₀ _ h0.ne']
    · rintro ⟨⟨s, z⟩, hmem, hEq⟩
      obtain ⟨hs, x, hx, rfl⟩ := mem_band_zero.mp hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      refine ⟨hs, x, hx, ?_⟩
      change g s • x = g 0 • (r s • x)
      rw [hre s hs, smul_smul, mul_div_cancel₀ _ h0.ne']
  rw [hR]
  exact (MixBody.monotone_fiber_width hB h0B hW hd2 hr).image (volume.prod M) Escale

end MixBodyUpgrades

/-! ## Section 4: Brand-New General-Dimension `MixBody` Corollaries (`D ≥ 3`) -/

section NewMixCorollaries

/-- **Spherical Cap `MixBody` Theorem**:
For EVERY dimension `D ≥ 3` and every `h ∈ [0, 1)`, the closed spherical cap
`sphericalCap D h = {x : V D | h ≤ x 0 ∧ ‖x‖ ≤ 1}` is a full **`MixBody`**! -/
theorem spherical_cap_mix {D : ℕ} (hD : 3 ≤ D) [NeZero D] {h : ℝ} (hh : h ∈ Ico (0:ℝ) 1) :
    MixBody volume (sphericalCap D h) := by
  cases D with
  | zero => omega
  | succ d =>
    have hd2 : 2 ≤ d := by omega
    have h1mh : 0 < 1 - h := sub_pos.mpr hh.2
    have hcap_cont : ContinuousOn (capWidth h) (Icc (0:ℝ) 1) :=
      (show Continuous (capWidth h) by unfold capWidth; fun_prop).continuousOn
    have hcap0 : 0 < capWidth h 0 := by
      unfold capWidth; rw [mul_zero, add_zero]
      exact Real.sqrt_pos.mpr (by nlinarith [hh.1, hh.2])
    have hcap1 : capWidth h 1 = 0 := by
      unfold capWidth
      have : 1 - (h + (1 - h) * 1) ^ 2 = 0 := by ring
      rw [this, Real.sqrt_zero]
    let e : (ℝ × V d) ≃L[ℝ] V (d + 1) :=
      ((rescale (1 - h) h1mh).prodCongr (ContinuousLinearEquiv.refl ℝ (V d))).trans (splitFirst d)
    let z : V (d + 1) := splitFirst d (h, 0)
    have heq : (fun p => z + e p) ''
        band (Icc (0:ℝ) 1) (Metric.closedBall (0 : V d) 1) (capWidth h) (fun _ => 0) =
        sphericalCap (d + 1) h := by
      ext x
      constructor
      · rintro ⟨⟨t, y⟩, hmem, rfl⟩
        obtain ⟨ht, u, hu, rfl⟩ := mem_band_zero.mp hmem
        have hgt : 0 ≤ capWidth h t := Real.sqrt_nonneg _
        have hyn : ‖capWidth h t • u‖ ≤ capWidth h t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hgt]
          exact mul_le_of_le_one_right hgt (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)
        have hpt : z + e (t, capWidth h t • u) = splitFirst d (h + (1 - h) * t, capWidth h t • u) := by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [z, e, rescale]; ring
          · intro j; simp [z, e, rescale]
        dsimp only; rw [hpt]
        have h1m : 0 ≤ 1 - (h + (1 - h) * t) ^ 2 := by
          have hlt : h + (1 - h) * t ≤ 1 := by nlinarith [hh.1, hh.2, ht.2]
          have hge : 0 ≤ h + (1 - h) * t := by nlinarith [hh.1, hh.2, ht.1]
          nlinarith
        have hy2 : ‖capWidth h t • u‖ ^ 2 ≤ 1 - (h + (1 - h) * t) ^ 2 :=
          (Real.le_sqrt (norm_nonneg _) h1m).mp hyn
        refine ⟨by simp; nlinarith [ht.1, h1mh], ?_⟩
        have hns := splitFirst_norm_sq d (h + (1 - h) * t) (capWidth h t • u)
        nlinarith [norm_nonneg (splitFirst d (h + (1 - h) * t, capWidth h t • u))]
      · rintro ⟨hx0, hxn⟩
        let y : V d := WithLp.toLp 2 (fun i : Fin d => x i.succ)
        have hx_split : x = splitFirst d (x 0, y) := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp [y]
        have hnorm : (x 0) ^ 2 + ‖y‖ ^ 2 ≤ 1 := by
          have hns := splitFirst_norm_sq d (x 0) y
          rw [← hx_split] at hns; nlinarith [norm_nonneg x]
        have hx0_le : x 0 ≤ 1 := by nlinarith [sq_nonneg ‖y‖]
        let t : ℝ := (x 0 - h) / (1 - h)
        have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hx0) h1mh.le,
          (div_le_one h1mh).mpr (by linarith)⟩
        have haff : h + (1 - h) * t = x 0 := by
          unfold t; rw [mul_div_cancel₀ _ h1mh.ne']; ring
        have hy_le : ‖y‖ ≤ capWidth h t := by
          change ‖y‖ ≤ Real.sqrt (1 - (h + (1 - h) * t) ^ 2)
          rw [haff]
          exact (Real.le_sqrt (norm_nonneg y) (by nlinarith [sq_nonneg ‖y‖])).mpr (by linarith)
        refine ⟨(t, y), mem_band_zero.mpr ⟨ht, ?_⟩, ?_⟩
        · rcases (Real.sqrt_nonneg (1 - (h + (1 - h) * t) ^ 2)).eq_or_lt with h0 | hpos
          · have hy0 : y = 0 := norm_le_zero_iff.mp (by simpa [capWidth, ← h0] using hy_le)
            exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [hy0]⟩
          · refine ⟨(capWidth h t)⁻¹ • y, ?_, smul_inv_smul₀ hpos.ne' y⟩
            have hcap_pos : 0 < capWidth h t := hpos
            simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
              Real.norm_eq_abs]
            rw [abs_of_pos hcap_pos]
            exact (inv_mul_le_iff₀ hcap_pos).mpr (by simpa [mul_one] using hy_le)
        · ext i; refine Fin.cases ?_ ?_ i
          · simp [z, e, rescale, mul_comm t, haff]
          · intro j; simp [z, e, rescale, y]
    have hm := MixBody.monotone_fiber (ball_body d) (Metric.mem_closedBall_self zero_le_one)
      (ball_weighted_two hd2) (by rw [finrank_euclideanSpace_fin]; exact hd2)
      hcap_cont (capWidth_concave hh) (capWidth_anti hh) hcap0 (by rw [hcap1])
    have hh_m := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (V d))
    rw [← heq]
    exact hm.affine volume e z

/-- **Hemisphere `MixBody` Theorem**:
For EVERY dimension `D ≥ 3`, the closed unit hemisphere `hemisphere D` is a full **`MixBody`**! -/
theorem hemisphere_mix {D : ℕ} (hD : 3 ≤ D) [NeZero D] :
    MixBody volume (hemisphere D) :=
  spherical_cap_mix hD ⟨le_rfl, zero_lt_one⟩

/-- **Product of Hemispheres (`hemisphere_product`)**:
For EVERY `p ≥ 3`, `q ≥ 3`, the Cartesian product `H_p × H_q` of two closed unit
hemispheres (in any invertible affine coordinates) is a `MixBody`, strictly asymmetric,
not `2`-mixable, and **`Exact n` for EVERY `n ≥ p + q + 1`**! -/
theorem hemisphere_product {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) [NeZero p] [NeZero q]
    (e : (V p × V q) ≃L[ℝ] V (p + q)) (z : V (p + q)) :
    let K := (fun x => z + e x) '' (hemisphere p ×ˢ hemisphere q)
    MixBody volume K ∧ IsConvexBody K ∧ Asymmetric K ∧
      ¬ CompletelyMixable 2 (uniformOn K) ∧ ∀ n : ℕ, p + q + 1 ≤ n → Exact n K := by
  have hm := Measure.prod.instIsAddHaarMeasure (volume : Measure (V p)) (volume : Measure (V q))
  have hmix : MixBody volume ((fun x => z + e x) '' (hemisphere p ×ˢ hemisphere q)) :=
    (MixBody.prod (hemisphere_mix hp) (hemisphere_mix hq)).affine volume e z
  have hasym_prod : Asymmetric (hemisphere p ×ˢ hemisphere q) := by
    intro c hc
    have hasym_p : Asymmetric (hemisphere p) := (hemisphere_all_dim (by omega)).2.1
    apply hasym_p c.1
    intro x hx
    have h0q : (0 : V q) ∈ hemisphere q := ⟨le_rfl, by simp⟩
    have hmem := hc (x, 0) ⟨hx, h0q⟩
    exact hmem.1
  have hasym : Asymmetric ((fun x => z + e x) '' (hemisphere p ×ˢ hemisphere q)) := by
    intro c hc
    apply hasym_prod (e.symm (c - z))
    intro x hx
    obtain ⟨y, hy, he⟩ := hc (z + e x) (mem_image_of_mem _ hx)
    suffices e.symm (c - z) + e.symm (c - z) - x = y by rwa [this]
    apply e.injective
    have h1 : z + e y = c + c - (z + e x) := he
    rw [map_sub, map_add, e.apply_symm_apply]
    exact eq_of_sub_eq_zero (by
      rw [show (c - z) + (c - z) - e x - e y = (c + c - (z + e x)) - (z + e y) by abel, h1, sub_self])
  exact ⟨hmix, hmix.1, hasym, not_two hmix.1 hasym, fun n hn => hmix.exact n hn⟩

/-- **Pyramid over a Hemisphere (`hemisphere_pyramid`)**:
For EVERY `d ≥ 3`, every pyramid/cone over the `d`-dimensional hemisphere `H_d`
is a `MixBody`, strictly asymmetric, not `2`-mixable, and `Exact n` for EVERY `n ≥ d + 2`! -/
theorem hemisphere_pyramid {d : ℕ} (hd : 3 ≤ d) [NeZero d]
    (e : (ℝ × V d) ≃L[ℝ] V (d + 1)) (z : V (d + 1)) :
    let K := (fun p => z + e p) '' pyramid (hemisphere d)
    MixBody volume K ∧ IsConvexBody K ∧ Asymmetric K ∧
      ¬ CompletelyMixable 2 (uniformOn K) ∧ ∀ n : ℕ, d + 2 ≤ n → Exact n K := by
  have hm := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (V d))
  have hmix : MixBody volume ((fun p => z + e p) '' pyramid (hemisphere d)) :=
    ((hemisphere_mix hd).pyramid).affine volume e z
  have hnt : (hemisphere d).Nontrivial :=
    body_nontrivial (hemisphere_mix hd).1 (by rw [finrank_euclideanSpace_fin]; omega)
  have hasym : Asymmetric ((fun p => z + e p) '' pyramid (hemisphere d)) := by
    intro c hc
    apply (pyramid_asymmetric hnt) (e.symm (c - z))
    intro x hx
    obtain ⟨y, hy, he⟩ := hc (z + e x) (mem_image_of_mem _ hx)
    suffices e.symm (c - z) + e.symm (c - z) - x = y by rwa [this]
    apply e.injective
    have h1 : z + e y = c + c - (z + e x) := he
    rw [map_sub, map_add, e.apply_symm_apply]
    exact eq_of_sub_eq_zero (by
      rw [show (c - z) + (c - z) - e x - e y = (c + c - (z + e x)) - (z + e y) by abel, h1, sub_self])
  exact ⟨hmix, hmix.1, hasym, not_two hmix.1 hasym, fun n hn => hmix.exact n (by omega)⟩

end NewMixCorollaries

end Wang.WeightedAntitone
