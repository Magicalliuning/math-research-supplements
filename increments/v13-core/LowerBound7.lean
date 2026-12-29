import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic
import TailQuadrature
import BackwardTransfer
import FullPolyhedronQuad
import FullPolyhedronQuadExt
import OriginalDefBridge
import MasterV13Theorem

/-!
# End-to-End No-6-Vertex Polyhedron Theorem (`7 ≤ V.card`) Directly from `IsMonoUnstable V G R`

Strengthens `MasterV13Theorem.monoUnstable_card_ge_six` (`6 ≤ V.card`) to
**`monoUnstable_card_ge_seven : 7 ≤ V.card`** directly under the original 3D Lebesgue
volume-centroid definition `OriginalDefBridge.IsMonoUnstable V G R`, with zero `sorry`
and zero custom axioms.

## Proof Architecture
Assuming `V.card = 6`, the blocking tree (`OriginalDefBridge.monoUnstable_blocking_tree`)
and `monoUnstable_blocking_depth_ge_four` reduce every 6-vertex mono-unstable polyhedron
in ~30 lines to three exhaustive cases:
1. **Depth-4 + one vertex of depth ≤ 3**: only 1 vertex beyond `a = 1/4` (`t < 347/1000`),
   closed by 1-vertex Eq. (8) tail quadrature (`0.678 < 1`).
2. **Two vertices of depth 4**: at most 2 vertices beyond `a = 1/4` (`both < 347/1000`),
   closed by 2-vertex Eq. (8) tail quadrature (`0.942 < 1`).
3. **Single 5-step path `R = u₀ → u₁ → u₂ → u₃ → u₄ → u₅`**:
   Using `BackwardTransfer.path2_last1` (`t₂ ≤ 1/8`), `path3_last1` (`t₃ ≤ 1/4`),
   `path4_last1` (`t₄ < 347/1000`), `path5_last1` (`t₅ ≤ 27/64`),
   `path5_last2` (`t₄ + t₅ < 747/1000`), and `path5_last3` (`t₃ + t₄ + t₅ < 931/1000`),
   cutting at `a = t₃_hi ≥ 17/100 > 1/8` leaves at most the two vertices `{u₄, u₅}` beyond `a`,
   and 34 pure-rational boxes cover all valid `(t₃, max(t₄, t₅)) ∈ (-∞, 1/4] × [1/3, 27/64]`
   with exact 3D Lebesgue 2-vertex Eq. (8) quadrature (`FullPolyhedronQuad` +
   `FullPolyhedronQuadExt`), every box verified strictly `< 1` by `norm_num`.
-/

noncomputable section
namespace Lean13.Lower7

open Real Set MeasureTheory intervalIntegral
open Lean13.TailQuad Lean13.Support Lean13.Bridge Lean13.FullQuad Lean13.FullQuadExt
open Lean13.OriginalDef Lean13.Master

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev R3 := ℝ × (ℝ × ℝ)
abbrev R2 := ℝ × ℝ

/-! ### 1. Pure-Rational Bounds on `secIntercept` and `12 * head + 12 * tail` -/

private lemma integral_t_one_add_sq' (c : ℝ) :
    ∫ t in (0 : ℝ)..c, t * (1 + t) ^ 2 = c ^ 2 / 2 + 2 * c ^ 3 / 3 + c ^ 4 / 4 := by
  let F : ℝ → ℝ := fun t => t ^ 2 / 2 + 2 * t ^ 3 / 3 + t ^ 4 / 4
  have hF : ∀ t ∈ uIcc (0 : ℝ) c, HasDerivAt F (t * (1 + t) ^ 2) t := by
    intro t _
    have ht := hasDerivAt_id t
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      simpa [id_eq] using ((ht.fun_pow 2).div_const 2).congr_deriv (by simp)
    have h3 : HasDerivAt (fun x : ℝ => 2 * x ^ 3 / 3) (2 * t ^ 2) t := by
      simpa [id_eq] using (((ht.fun_pow 3).const_mul 2).div_const 3).congr_deriv (by simp; ring)
    have h4 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (t ^ 3) t := by
      simpa [id_eq] using ((ht.fun_pow 4).div_const 4).congr_deriv (by simp)
    exact ((h2.add h3).add h4).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun t : ℝ => t * (1 + t) ^ 2).intervalIntegrable 0 c)]
  simp [F]

private lemma sliceAt_measure_ne_top_of_sub' {K' : Set R3}
    (hKsub : K' ⊆ Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) (x : ℝ) :
    (volume : Measure R2) (sliceAt K' x) ≠ ⊤ := by
  have hsub : sliceAt K' x ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun _ hy => (hKsub hy).2
  refine ((measure_mono hsub).trans_lt ?_).ne
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top

private lemma sliceArea_integrableOn_neg {K' : Set R3}
    (hKmeas : MeasurableSet K')
    (hKsub : K' ⊆ Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun t : ℝ => t * sliceArea K' (-t)) volume 0 1 := by
  have hle : ∀ x : ℝ, sliceArea K' x ≤ 4 := by
    intro x
    have hsub : sliceAt K' x ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun _ hy => (hKsub hy).2
    have hfin : (volume : Measure R2) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    have hm := measureReal_mono hsub hfin
    have hbox : volume.real (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = 4 := by
      rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    unfold sliceArea
    linarith
  have hmeas_a : Measurable (fun x : ℝ => sliceArea K' x) := by
    have h1 : Measurable (fun x : ℝ => (volume : Measure R2) (sliceAt K' x)) := by
      have hfun : (fun x : ℝ => (volume : Measure R2) (sliceAt K' x)) =
          fun x => ∫⁻ y : R2, K'.indicator (fun _ => (1 : ENNReal)) (x, y) := by
        funext x
        have heq : (fun y : R2 => K'.indicator (fun _ => (1 : ENNReal)) (x, y)) =
            (sliceAt K' x).indicator (fun _ => (1 : ENNReal)) := by
          funext y
          by_cases hy : (x, y) ∈ K'
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ sliceAt K' x from hy)]
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ sliceAt K' x from hy)]
        have hsm : MeasurableSet (sliceAt K' x) :=
          hKmeas.preimage (measurable_const.prodMk measurable_id)
        rw [heq, lintegral_indicator hsm, setLIntegral_one]
      rw [hfun]
      exact Measurable.lintegral_prod_right' (measurable_const.indicator hKmeas)
    exact h1.ennreal_toReal
  have hmeas_neg : Measurable (fun t : ℝ => t * sliceArea K' (-t)) :=
    measurable_id.mul (hmeas_a.comp measurable_neg)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas_neg.aestronglyMeasurable 4 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1.le,
    abs_of_nonneg (show 0 ≤ sliceArea K' (-t) from ENNReal.toReal_nonneg)]
  nlinarith [ht.2, hle (-t), show 0 ≤ sliceArea K' (-t) from ENNReal.toReal_nonneg]

/-- Pure-rational upper bound on `secIntercept a E_hi D_hi` when `a ≤ E_hi < D_hi`. -/
lemma secIntercept_le_of_rat_lt {a E_hi D_hi f_hi : ℝ}
    (ha : 0 ≤ a) (haE : a ≤ E_hi) (hED : E_hi < D_hi) (hfD : f_hi < D_hi)
    (hcheck : E_hi ≤ f_hi ∨
      (E_hi - f_hi) ^ 2 * ((D_hi - a) ^ 3 * (D_hi + 3 * a)) ≤
      (D_hi - f_hi) ^ 2 * ((E_hi - a) ^ 3 * (E_hi + 3 * a))) :
    secIntercept a E_hi D_hi ≤ f_hi := by
  unfold secIntercept
  rw [if_pos hED]
  have haD : a < D_hi := haE.trans_lt hED
  have hFE_nn : 0 ≤ quadF a E_hi := quadF_nonneg a E_hi
  have hFD_pos : 0 < quadF a D_hi := quadF_pos ha haD
  have hsq_lt : (E_hi - a) ^ 3 * (E_hi + 3 * a) < (D_hi - a) ^ 3 * (D_hi + 3 * a) := by
    have h1 : 0 ≤ E_hi - a := sub_nonneg.mpr haE
    have h2 : E_hi - a < D_hi - a := sub_lt_sub_right hED a
    have h3 : (E_hi - a) ^ 3 < (D_hi - a) ^ 3 := pow_lt_pow_left₀ h2 h1 (by norm_num)
    have h4 : 0 ≤ E_hi + 3 * a := by linarith
    have h5 : E_hi + 3 * a < D_hi + 3 * a := by linarith
    nlinarith [pow_nonneg h1 3]
  have hFE_lt_FD : quadF a E_hi < quadF a D_hi := by
    unfold quadF
    exact Real.sqrt_lt_sqrt (mul_nonneg (pow_nonneg (sub_nonneg.mpr haE) 3) (by linarith)) hsq_lt
  have hden_pos : 0 < quadF a D_hi - quadF a E_hi := sub_pos.mpr hFE_lt_FD
  rw [div_le_iff₀ hden_pos]
  rcases hcheck with hEf | hsq
  · have h1 : (E_hi - f_hi) * quadF a D_hi ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hFD_pos.le
    have h2 : 0 ≤ (D_hi - f_hi) * quadF a E_hi := mul_nonneg (by linarith) hFE_nn
    linarith
  · by_cases hEf : E_hi ≤ f_hi
    · have h1 : (E_hi - f_hi) * quadF a D_hi ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hFD_pos.le
      have h2 : 0 ≤ (D_hi - f_hi) * quadF a E_hi := mul_nonneg (by linarith) hFE_nn
      linarith
    · have hEf_pos : 0 ≤ E_hi - f_hi := by linarith
      have hDf_pos : 0 ≤ D_hi - f_hi := by linarith
      have hL_nn : 0 ≤ (E_hi - f_hi) * quadF a D_hi := mul_nonneg hEf_pos hFD_pos.le
      have hR_nn : 0 ≤ (D_hi - f_hi) * quadF a E_hi := mul_nonneg hDf_pos hFE_nn
      have hsq' : ((E_hi - f_hi) * quadF a D_hi) ^ 2 ≤ ((D_hi - f_hi) * quadF a E_hi) ^ 2 := by
        rw [mul_pow, mul_pow, quadF_sq ha haD.le, quadF_sq ha haE]
        exact hsq
      have hle : (E_hi - f_hi) * quadF a D_hi ≤ (D_hi - f_hi) * quadF a E_hi := by
        nlinarith [sq_nonneg ((D_hi - f_hi) * quadF a E_hi - (E_hi - f_hi) * quadF a D_hi)]
      linarith

/-- Pure-rational upper bound on `secIntercept a D_hi D_hi = tangIntercept a D_hi`. -/
lemma secIntercept_le_of_rat_eq {a D_hi f_hi : ℝ}
    (hcheck : D_hi - (D_hi - a) * (D_hi + 3 * a) / (2 * (D_hi + 2 * a)) ≤ f_hi) :
    secIntercept a D_hi D_hi ≤ f_hi := by
  unfold secIntercept tangIntercept
  simp only [lt_irrefl, ↓reduceIte]
  exact hcheck

/-! ### 2. Universal 2-Vertex Cut Contradiction Directly from `IsMonoUnstable V G R` -/

/-- Master 2-vertex Eq. (8) cut contradiction directly from `IsMonoUnstable V G R`. -/
theorem monoUnstable_two_vertex_cut_false {V : Finset E3} {G R : E3} (h : IsMonoUnstable V G R)
    {P Q : E3} (hPV : P ∈ V) (hQV : Q ∈ V)
    {a E_hi D_hi f_hi : ℝ}
    (ha : 0 ≤ a) (haE : a ≤ E_hi) (hED : E_hi ≤ D_hi) (haD_hi : a < D_hi) (hD1 : D_hi ≤ 1)
    (hfD : f_hi < D_hi)
    (hother : ∀ v ∈ V, v ≠ P → v ≠ Q →
      -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (v - G)) ≤ a)
    (hQP : -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (Q - G)) ≤
      -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (P - G)))
    (haP : a < -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (P - G)))
    (hPD : -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (P - G)) ≤ D_hi)
    (hQE : -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (Q - G)) ≤ E_hi)
    (hf_bound : secIntercept a E_hi D_hi ≤ f_hi)
    (hnum : 6 * a ^ 2 + 8 * a ^ 3 + 3 * a ^ 4 +
      (D_hi - a) ^ 3 * (D_hi + 3 * a) * (1 + f_hi) ^ 2 / (D_hi - f_hi) ^ 2 < 1) :
    False := by
  classical
  obtain ⟨Φ, hΦR, hΦfst, _, hKsub, hvol, _, hslice0⟩ := monoUnstable_standard_frame h
  let V' : Finset R3 := V.image Φ
  let K' : Set R3 := convexHull ℝ (V' : Set R3)
  have hKconv : Convex ℝ K' := convex_convexHull ℝ _
  have hKmeas : MeasurableSet K' :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) V'.finite_toSet).isClosed.measurableSet
  have hRmem : ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) ∈ K' :=
    subset_convexHull ℝ (V' : Set R3)
      (by rw [← hΦR]; exact Finset.mem_image_of_mem Φ h.root_mem_finset)
  obtain ⟨hA0, _, hbal_ge⟩ :=
    monoUnstable_sliceArea_zero_pos_and_balance hKconv hKmeas hRmem hKsub hvol hslice0
  let refl : R3 →ₗ[ℝ] R3 :=
    { toFun := fun p => (-p.1, p.2)
      map_add' := fun _ _ => by ext <;> (simp; try ring)
      map_smul' := fun _ _ => by ext <;> simp }
  let Vneg : Finset R3 := V'.image refl
  let Kneg : Set R3 := convexHull ℝ (Vneg : Set R3)
  have hKneg_eq : Kneg = refl '' K' := by
    dsimp [Kneg, Vneg, K']
    rw [Finset.coe_image, ← LinearMap.image_convexHull refl (V' : Set R3)]
  have hslice_neg : ∀ t : ℝ, sliceArea Kneg t = sliceArea K' (-t) := by
    intro t; unfold sliceArea; congr 1
    ext y; simp only [sliceAt, mem_ofPred_eq, hKneg_eq, mem_image, refl, LinearMap.coe_mk,
      AddHom.coe_mk]
    constructor
    · rintro ⟨⟨x, z⟩, hxz, hEq⟩
      have h1 : -x = t := congrArg Prod.fst hEq
      have h2 : z = y := congrArg Prod.snd hEq
      have hx : x = -t := by linarith
      subst hx; subst h2; exact hxz
    · intro hy; exact ⟨(-t, y), hy, by simp⟩
  let Pn : R3 := refl (Φ P)
  let Qn : R3 := refl (Φ Q)
  let Rn : R3 := refl (Φ R)
  have hPn_mem : Pn ∈ Vneg := Finset.mem_image_of_mem refl (Finset.mem_image_of_mem Φ hPV)
  have hQn_mem : Qn ∈ Vneg := Finset.mem_image_of_mem refl (Finset.mem_image_of_mem Φ hQV)
  have hRn_mem : Rn ∈ Vneg := Finset.mem_image_of_mem refl (Finset.mem_image_of_mem Φ h.root_mem_finset)
  have hPn_fst : Pn.1 = -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (P - G)) := by
    change -(Φ P).1 = _; rw [hΦfst P]
  have hQn_fst : Qn.1 = -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (Q - G)) := by
    change -(Φ Q).1 = _; rw [hΦfst Q]
  have hRn_fst : Rn.1 = -1 := by
    change -(Φ R).1 = -1; rw [hΦR]
  have haPn : a < Pn.1 := hPn_fst.symm ▸ haP
  have hPnD : Pn.1 ≤ D_hi := hPn_fst.symm ▸ hPD
  have hQnE : Qn.1 ≤ E_hi := hQn_fst.symm ▸ hQE
  have hQnPn : Qn.1 ≤ Pn.1 := by rw [hQn_fst, hPn_fst]; exact hQP
  have htail_exists : ∃ E' : ℝ, a ≤ E' ∧ E' ≤ E_hi ∧ E' ≤ Pn.1 ∧
      ∫ t in a..1, t * sliceArea Kneg t =
        quadWeight a E' Pn.1 * sliceArea Kneg (secIntercept a E' Pn.1) := by
    by_cases hQa : Qn.1 ≤ a
    · refine ⟨a, le_rfl, haE, haPn.le, ?_⟩
      have hother1 : ∀ q ∈ Vneg, q ≠ Pn → q.1 ≤ a := by
        intro q hq hne
        rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
        rcases Finset.mem_image.mp hq' with ⟨v, hv, rfl⟩
        have hvP : v ≠ P := fun hEq => hne (by subst hEq; rfl)
        by_cases hvQ : v = Q
        · subst hvQ; exact hQa
        · change -(Φ v).1 ≤ a; rw [hΦfst v]; exact hother v hv hvP hvQ
      rw [secIntercept_eq_left ha haPn]
      exact convexHull_tail_quadRule_one_vertex Vneg hPn_mem hother1 ha haPn (hPnD.trans hD1)
    · push Not at hQa
      by_cases hPQn : Pn = Qn
      · refine ⟨a, le_rfl, haE, haPn.le, ?_⟩
        have hother1 : ∀ q ∈ Vneg, q ≠ Pn → q.1 ≤ a := by
          intro q hq hne
          rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
          rcases Finset.mem_image.mp hq' with ⟨v, hv, rfl⟩
          have hvP : v ≠ P := fun hEq => hne (by subst hEq; rfl)
          have hvQ : v ≠ Q := fun hEq => hne (by subst hEq; exact hPQn.symm)
          change -(Φ v).1 ≤ a; rw [hΦfst v]; exact hother v hv hvP hvQ
        rw [secIntercept_eq_left ha haPn]
        exact convexHull_tail_quadRule_one_vertex Vneg hPn_mem hother1 ha haPn (hPnD.trans hD1)
      · have hother2 : ∀ q ∈ Vneg, q ≠ Pn → q ≠ Qn → q.1 ≤ a := by
          intro q hq hneP hneQ
          rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
          rcases Finset.mem_image.mp hq' with ⟨v, hv, rfl⟩
          have hvP : v ≠ P := fun hEq => hneP (by subst hEq; rfl)
          have hvQ : v ≠ Q := fun hEq => hneQ (by subst hEq; rfl)
          change -(Φ v).1 ≤ a; rw [hΦfst v]; exact hother v hv hvP hvQ
        have hRne : ((Vneg.erase Pn).erase Qn).Nonempty := by
          refine ⟨Rn, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hRn_mem⟩⟩⟩
          · intro hEq; have := congrArg Prod.fst hEq; linarith
          · intro hEq; have := congrArg Prod.fst hEq; linarith
        rcases lt_or_eq_of_le hQnPn with hlt | heq
        · refine ⟨Qn.1, hQa.le, hQnE, hQnPn, ?_⟩
          exact convexHull_tail_quadRule_distinct Vneg hPn_mem hQn_mem hPQn hother2 hRne
            ha hQa hlt (hPnD.trans hD1)
        · refine ⟨Pn.1, haPn.le, heq ▸ hQnE, le_rfl, ?_⟩
          exact convexHull_tail_quadRule_equal Vneg hPn_mem hQn_mem hPQn hother2 hRne
            ha haPn heq (hPnD.trans hD1)
  obtain ⟨E', haE', hE'E, hE'P, htail_eq⟩ := htail_exists
  -- Apply `secIntercept_mono` + `quadRule_bounds`!
  set f := secIntercept a E' Pn.1
  set w := quadWeight a E' Pn.1
  have hqb := quadRule_bounds ha haE' hE'P hPnD haD_hi
  have hf_ge_a : a ≤ f := hqb.1
  have hf_le : f ≤ f_hi :=
    (secIntercept_mono ha haE' hE'P haPn hE'E hPnD hED).trans hf_bound
  have hf_nn : 0 ≤ f := ha.trans hf_ge_a
  have hDf_pos : 0 < D_hi - f_hi := sub_pos.mpr hfD
  have hDf_le : D_hi - f_hi ≤ D_hi - f := by linarith
  have hDa_pos : 0 < D_hi - a := sub_pos.mpr haD_hi
  have hz_le : (D_hi - a) / (D_hi - f) ≤ (D_hi - a) / (D_hi - f_hi) :=
    div_le_div_of_nonneg_left hDa_pos.le hDf_pos hDf_le
  have h12w_nn : 0 ≤ 12 * w := hqb.2.2.2.2.1
  have h12w_le : 12 * w ≤ (D_hi - a) ^ 3 * (D_hi + 3 * a) / (D_hi - f_hi) ^ 2 := by
    have h1 : 12 * w ≤ (D_hi - a) * (D_hi + 3 * a) * ((D_hi - a) / (D_hi - f)) ^ 2 :=
      hqb.2.2.2.2.2
    have hsq : ((D_hi - a) / (D_hi - f)) ^ 2 ≤ ((D_hi - a) / (D_hi - f_hi)) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hDa_pos.le (by linarith)) hz_le 2
    have hcoeff : 0 ≤ (D_hi - a) * (D_hi + 3 * a) := by nlinarith
    have h2 : (D_hi - a) * (D_hi + 3 * a) * ((D_hi - a) / (D_hi - f)) ^ 2 ≤
        (D_hi - a) * (D_hi + 3 * a) * ((D_hi - a) / (D_hi - f_hi)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hcoeff
    have h3 : (D_hi - a) * (D_hi + 3 * a) * ((D_hi - a) / (D_hi - f_hi)) ^ 2 =
        (D_hi - a) ^ 3 * (D_hi + 3 * a) / (D_hi - f_hi) ^ 2 := by
      rw [div_pow]; ring
    linarith
  have hAf_le : sliceArea Kneg f ≤ (1 + f_hi) ^ 2 * sliceArea K' 0 := by
    rw [hslice_neg f]
    have h1 := sliceArea_homothet_neg_le hKconv hRmem hf_nn (sliceAt_measure_ne_top_of_sub' hKsub 0)
    have h2 : (1 + f) ^ 2 ≤ (1 + f_hi) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [hA0]
  have htail_le : 12 * ∫ t in a..1, t * sliceArea K' (-t) ≤
      ((D_hi - a) ^ 3 * (D_hi + 3 * a) * (1 + f_hi) ^ 2 / (D_hi - f_hi) ^ 2) * sliceArea K' 0 := by
    have hcongr : ∫ t in a..1, t * sliceArea K' (-t) = ∫ t in a..1, t * sliceArea Kneg t :=
      intervalIntegral.integral_congr fun t _ => by rw [hslice_neg t]
    rw [hcongr, htail_eq]
    have hprod : 12 * (w * sliceArea Kneg f) = (12 * w) * sliceArea Kneg f := by ring
    rw [hprod]
    have h1 : (12 * w) * sliceArea Kneg f ≤
        ((D_hi - a) ^ 3 * (D_hi + 3 * a) / (D_hi - f_hi) ^ 2) * ((1 + f_hi) ^ 2 * sliceArea K' 0) :=
      mul_le_mul h12w_le hAf_le ENNReal.toReal_nonneg
        (div_nonneg (mul_nonneg (pow_nonneg hDa_pos.le 3) (by linarith)) (sq_nonneg _))
    have hrhs : ((D_hi - a) ^ 3 * (D_hi + 3 * a) / (D_hi - f_hi) ^ 2) *
        ((1 + f_hi) ^ 2 * sliceArea K' 0) =
        ((D_hi - a) ^ 3 * (D_hi + 3 * a) * (1 + f_hi) ^ 2 / (D_hi - f_hi) ^ 2) * sliceArea K' 0 := by
      ring
    linarith
  -- Split `∫_0^1 = ∫_0^a + ∫_a^1`
  have ha1 : a ≤ 1 := haD_hi.le.trans hD1
  have hint_neg_t := sliceArea_integrableOn_neg hKmeas hKsub
  have hsplit : ∫ t in (0 : ℝ)..1, t * sliceArea K' (-t) =
      (∫ t in (0 : ℝ)..a, t * sliceArea K' (-t)) +
      (∫ t in a..1, t * sliceArea K' (-t)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_neg_t.mono_set (by rw [uIcc_of_le ha, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl ha1))
      (hint_neg_t.mono_set (by rw [uIcc_of_le ha1, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc ha le_rfl))).symm
  have hhead_le : 12 * ∫ t in (0 : ℝ)..a, t * sliceArea K' (-t) ≤
      (6 * a ^ 2 + 8 * a ^ 3 + 3 * a ^ 4) * sliceArea K' 0 := by
    have hmul : ∫ t in (0 : ℝ)..a, t * ((1 + t) ^ 2 * sliceArea K' 0) =
        (a ^ 2 / 2 + 2 * a ^ 3 / 3 + a ^ 4 / 4) * sliceArea K' 0 := by
      have hfn : (fun t : ℝ => t * ((1 + t) ^ 2 * sliceArea K' 0)) =
          fun t => (t * (1 + t) ^ 2) * sliceArea K' 0 := by funext t; ring
      rw [hfn, intervalIntegral.integral_mul_const, integral_t_one_add_sq']
    have hle_int : ∫ t in (0 : ℝ)..a, t * sliceArea K' (-t) ≤
        ∫ t in (0 : ℝ)..a, t * ((1 + t) ^ 2 * sliceArea K' 0) := by
      refine intervalIntegral.integral_mono_on ha
        (hint_neg_t.mono_set (by rw [uIcc_of_le ha, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl ha1))
        ((by fun_prop : Continuous _).intervalIntegrable 0 a) fun t ht => ?_
      exact mul_le_mul_of_nonneg_left
        (sliceArea_homothet_neg_le hKconv hRmem ht.1 (sliceAt_measure_ne_top_of_sub' hKsub 0)) ht.1
    rw [hmul] at hle_int
    linarith
  have htot_le : 12 * (∫ t in (0 : ℝ)..1, t * sliceArea K' (-t)) ≤
      (6 * a ^ 2 + 8 * a ^ 3 + 3 * a ^ 4 +
        (D_hi - a) ^ 3 * (D_hi + 3 * a) * (1 + f_hi) ^ 2 / (D_hi - f_hi) ^ 2) * sliceArea K' 0 := by
    have h12 : 12 * (∫ t in (0 : ℝ)..1, t * sliceArea K' (-t)) =
        12 * (∫ t in (0 : ℝ)..a, t * sliceArea K' (-t)) +
        12 * (∫ t in a..1, t * sliceArea K' (-t)) := by rw [hsplit]; ring
    linarith [h12, hhead_le, htail_le]
  have hlt_A0 : (6 * a ^ 2 + 8 * a ^ 3 + 3 * a ^ 4 +
      (D_hi - a) ^ 3 * (D_hi + 3 * a) * (1 + f_hi) ^ 2 / (D_hi - f_hi) ^ 2) * sliceArea K' 0 <
      1 * sliceArea K' 0 := mul_lt_mul_of_pos_right hnum hA0
  linarith [hbal_ge, htot_le, hlt_A0]

/-! ### 3. Pure-Rational 34-Box Elimination of the 6-Vertex 5-Step Path -/

/-- Single box eliminator for a 6-vertex 5-step path `R = u₀ → u₁ → u₂ → u₃ → u₄ → u₅`. -/
private lemma path5_box_false {V : Finset E3} {G R : E3} (h : IsMonoUnstable V G R)
    {u₁ u₂ u₃ P Q : E3} (hPV : P ∈ V) (hQV : Q ∈ V)
    (hVcov : ∀ v ∈ V, v = R ∨ v = u₁ ∨ v = u₂ ∨ v = u₃ ∨ v = P ∨ v = Q)
    (ht1 : -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (u₁ - G)) ≤ 0)
    (ht2 : -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (u₂ - G)) ≤ 1 / 8)
    (hQP : -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (Q - G)) ≤
      -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (P - G)))
    {a E_hi D_hi f_hi : ℝ}
    (ha_ge : (1 / 8 : ℝ) ≤ a) (haE : a ≤ E_hi) (hED : E_hi < D_hi) (hD1 : D_hi ≤ 1)
    (hfD : f_hi < D_hi)
    (ht3 : -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (u₃ - G)) ≤ a)
    (haP : a < -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (P - G)))
    (hPD : -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (P - G)) ≤ D_hi)
    (hQE : -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (Q - G)) ≤ E_hi)
    (hf_sq : (E_hi - f_hi) ^ 2 * ((D_hi - a) ^ 3 * (D_hi + 3 * a)) ≤
      (D_hi - f_hi) ^ 2 * ((E_hi - a) ^ 3 * (E_hi + 3 * a)))
    (hnum : 6 * a ^ 2 + 8 * a ^ 3 + 3 * a ^ 4 +
      (D_hi - a) ^ 3 * (D_hi + 3 * a) * (1 + f_hi) ^ 2 / (D_hi - f_hi) ^ 2 < 1) :
    False := by
  have hu : ‖‖R - G‖⁻¹ • (R - G)‖ = 1 := (monoUnstable_normalized_walks h).1
  have hother : ∀ v ∈ V, v ≠ P → v ≠ Q →
      -inner ℝ (‖R - G‖⁻¹ • (R - G)) (‖R - G‖⁻¹ • (v - G)) ≤ a := by
    intro v hv hvP hvQ
    rcases hVcov v hv with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [real_inner_self_eq_norm_sq, hu]; linarith
    · linarith
    · linarith
    · exact ht3
    · exact (hvP rfl).elim
    · exact (hvQ rfl).elim
  exact monoUnstable_two_vertex_cut_false h hPV hQV
    (by linarith) haE hED.le (haE.trans_lt hED) hD1 hfD hother hQP haP hPD hQE
    (secIntercept_le_of_rat_lt (by linarith) haE hED hfD (Or.inr hf_sq)) hnum

/-- Eliminates any 6-vertex mono-unstable polyhedron whose vertices form a single 5-step
blocking path `R = u₀ → u₁ → u₂ → u₃ → u₄ → u₅`. -/
private lemma path5_card6_false {V : Finset E3} {G R : E3} (h : IsMonoUnstable V G R)
    {u₁ u₂ u₃ u₄ u₅ : E3}
    (hu₄ : u₄ ∈ V) (hu₅ : u₅ ∈ V)
    (hVcov : ∀ v ∈ V, v = R ∨ v = u₁ ∨ v = u₂ ∨ v = u₃ ∨ v = u₄ ∨ v = u₅)
    (e1 : canStep (R - G) (u₁ - G))
    (e2 : canStep (u₁ - G) (u₂ - G))
    (e3 : canStep (u₂ - G) (u₃ - G))
    (e4 : canStep (u₃ - G) (u₄ - G))
    (e5 : canStep (u₄ - G) (u₅ - G)) :
    False := by
  set s := ‖R - G‖⁻¹
  set u := s • (R - G)
  have hs_pos : 0 < s := inv_pos.mpr h.root_norm_pos
  have hu : ‖u‖ = 1 := (monoUnstable_normalized_walks h).1
  have he1 : canStep u (s • (u₁ - G)) := canStep_smul hs_pos.le e1
  have he2 : canStep (s • (u₁ - G)) (s • (u₂ - G)) := canStep_smul hs_pos.le e2
  have he3 : canStep (s • (u₂ - G)) (s • (u₃ - G)) := canStep_smul hs_pos.le e3
  have he4 : canStep (s • (u₃ - G)) (s • (u₄ - G)) := canStep_smul hs_pos.le e4
  have he5 : canStep (s • (u₄ - G)) (s • (u₅ - G)) := canStep_smul hs_pos.le e5
  have ht1 : -inner ℝ u (s • (u₁ - G)) ≤ 0 := by linarith [canStep_inner_nonneg he1]
  have ht2 : -inner ℝ u (s • (u₂ - G)) ≤ 1 / 8 := path2_last1 hu he1 he2
  have ht3_le : -inner ℝ u (s • (u₃ - G)) ≤ 1 / 4 := path3_last1 hu he1 he2 he3
  have ht4_lt : -inner ℝ u (s • (u₄ - G)) < 347 / 1000 := path4_last1 hu he1 he2 he3 he4
  have ht5_le : -inner ℝ u (s • (u₅ - G)) ≤ 27 / 64 := path5_last1 hu he1 he2 he3 he4 he5
  have hsum2 : (-inner ℝ u (s • (u₄ - G))) + (-inner ℝ u (s • (u₅ - G))) < 747 / 1000 :=
    path5_last2 hu he1 he2 he3 he4 he5
  have hsum3 : (-inner ℝ u (s • (u₃ - G))) + (-inner ℝ u (s • (u₄ - G))) +
      (-inner ℝ u (s • (u₅ - G))) < 931 / 1000 :=
    path5_last3 hu he1 he2 he3 he4 he5
  -- Order `{u₄, u₅}` as `P, Q` with `t(Q) ≤ t(P)`.
  have hPQ_exists : ∃ P Q : E3, P ∈ V ∧ Q ∈ V ∧
      (∀ v ∈ V, v = R ∨ v = u₁ ∨ v = u₂ ∨ v = u₃ ∨ v = P ∨ v = Q) ∧
      -inner ℝ u (s • (Q - G)) ≤ -inner ℝ u (s • (P - G)) ∧
      -inner ℝ u (s • (Q - G)) ≤ 347 / 1000 ∧
      -inner ℝ u (s • (P - G)) ≤ 27 / 64 ∧
      (-inner ℝ u (s • (Q - G))) + (-inner ℝ u (s • (P - G))) < 747 / 1000 ∧
      (-inner ℝ u (s • (u₃ - G))) + (-inner ℝ u (s • (Q - G))) +
        (-inner ℝ u (s • (P - G))) < 931 / 1000 := by
    by_cases hle : -inner ℝ u (s • (u₄ - G)) ≤ -inner ℝ u (s • (u₅ - G))
    · refine ⟨u₅, u₄, hu₅, hu₄, fun v hv => ?_, hle, ht4_lt.le, ht5_le, hsum2, hsum3⟩
      rcases hVcov v hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · push Not at hle
      refine ⟨u₄, u₅, hu₄, hu₅, hVcov, hle.le, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨P, Q, hPV, hQV, hcov', hQP, hQE0, hPD0, hS2, hS3⟩ := hPQ_exists
  -- Since every vertex other than `P, Q` has depth `≤ 1/4 < 1/3`, `t(P) ≥ 1/3`.
  have hP_ge : (1 / 3 : ℝ) ≤ -inner ℝ u (s • (P - G)) := by
    obtain ⟨w, hw, hwdep⟩ := monoUnstable_exists_depth_ge_one_third h
    rcases hcov' w hw with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [real_inner_self_eq_norm_sq, hu] at hwdep; norm_num at hwdep
    · linarith
    · linarith
    · linarith
    · exact hwdep
    · linarith
  set t3 := -inner ℝ u (s • (u₃ - G))
  set E := -inner ℝ u (s • (Q - G))
  set D := -inner ℝ u (s • (P - G))
  -- Dispatch on the 6 `t3` strips × 34 exact rational boxes covering `(-∞, 1/4] × [1/3, 27/64]`.
  have box : ∀ (a E_hi D_hi f_hi : ℝ),
      (1 / 8 : ℝ) ≤ a → a ≤ E_hi → E_hi < D_hi → D_hi ≤ 1 → f_hi < D_hi →
      t3 ≤ a → a < D → D ≤ D_hi → E ≤ E_hi →
      (E_hi - f_hi) ^ 2 * ((D_hi - a) ^ 3 * (D_hi + 3 * a)) ≤
        (D_hi - f_hi) ^ 2 * ((E_hi - a) ^ 3 * (E_hi + 3 * a)) →
      6 * a ^ 2 + 8 * a ^ 3 + 3 * a ^ 4 +
        (D_hi - a) ^ 3 * (D_hi + 3 * a) * (1 + f_hi) ^ 2 / (D_hi - f_hi) ^ 2 < 1 → False :=
    fun a E_hi D_hi f_hi h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      path5_box_false h hPV hQV hcov' ht1 ht2 hQP h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  -- Strip 0: `t3 ≤ 17/100` (4 boxes)
  by_cases hs0 : t3 ≤ 17 / 100
  · by_cases hd1 : D ≤ 19 / 50
    · exact box (17/100) (347/1000) (19/50) (243/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs0 (by linarith) hd1 hQE0 (by norm_num) (by norm_num)
    · by_cases hd2 : D ≤ 2 / 5
      · exact box (17/100) (347/1000) (2/5) (493/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs0 (by linarith) hd2 hQE0 (by norm_num) (by norm_num)
      · by_cases hd3 : D ≤ 41 / 100
        · exact box (17/100) (347/1000) (41/100) (31/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs0 (by linarith) hd3 hQE0 (by norm_num) (by norm_num)
        · exact box (17/100) (337/1000) (27/64) (247/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs0 (by linarith) hPD0 (by linarith) (by norm_num) (by norm_num)
  -- Strip 1: `17/100 < t3 ≤ 19/100` (6 boxes)
  · by_cases hs1 : t3 ≤ 19 / 100
    · by_cases hd1 : D ≤ 19 / 50
      · exact box (19/100) (347/1000) (19/50) (509/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs1 (by linarith) hd1 hQE0 (by norm_num) (by norm_num)
      · by_cases hd2 : D ≤ 2 / 5
        · exact box (19/100) (347/1000) (2/5) (103/400) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs1 (by linarith) hd2 hQE0 (by norm_num) (by norm_num)
        · by_cases hd3 : D ≤ 81 / 200
          · exact box (19/100) (347/1000) (81/200) (517/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs1 (by linarith) hd3 hQE0 (by norm_num) (by norm_num)
          · by_cases hd4 : D ≤ 41 / 100
            · exact box (19/100) (171/500) (41/100) (129/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs1 (by linarith) hd4 (by linarith) (by norm_num) (by norm_num)
            · by_cases hd5 : D ≤ 83 / 200
              · exact box (19/100) (337/1000) (83/200) (257/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs1 (by linarith) hd5 (by linarith) (by norm_num) (by norm_num)
              · exact box (19/100) (83/250) (27/64) (513/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs1 (by linarith) hPD0 (by linarith) (by norm_num) (by norm_num)
    -- Strip 2: `19/100 < t3 ≤ 21/100` (12 boxes)
    · by_cases hs2 : t3 ≤ 21 / 100
      · by_cases hd1 : D ≤ 19 / 50
        · exact box (21/100) (347/1000) (19/50) (133/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs2 (by linarith) hd1 hQE0 (by norm_num) (by norm_num)
        · by_cases hd2 : D ≤ 39 / 100
          · exact box (21/100) (347/1000) (39/100) (107/400) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs2 (by linarith) hd2 hQE0 (by norm_num) (by norm_num)
          · by_cases hd3 : D ≤ 79 / 200
            · exact box (21/100) (347/1000) (79/200) (67/250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs2 (by linarith) hd3 hQE0 (by norm_num) (by norm_num)
            · by_cases hd4 : D ≤ 159 / 400
              · exact box (21/100) (173/500) (159/400) (537/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs2 (by linarith) hd4 (by linarith) (by norm_num) (by norm_num)
              · by_cases hd5 : D ≤ 2 / 5
                · exact box (21/100) (687/2000) (2/5) (67/250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs2 (by linarith) hd5 (by linarith) (by norm_num) (by norm_num)
                · by_cases hd6 : D ≤ 161 / 400
                  · exact box (21/100) (341/1000) (161/400) (67/250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs2 (by linarith) hd6 (by linarith) (by norm_num) (by norm_num)
                  · by_cases hd7 : D ≤ 81 / 200
                    · exact box (21/100) (677/2000) (81/200) (107/400) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs2 (by linarith) hd7 (by linarith) (by norm_num) (by norm_num)
                    · by_cases hd8 : D ≤ 163 / 400
                      · exact box (21/100) (42/125) (163/400) (267/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs2 (by linarith) hd8 (by linarith) (by norm_num) (by norm_num)
                      · by_cases hd9 : D ≤ 41 / 100
                        · exact box (21/100) (667/2000) (41/100) (533/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs2 (by linarith) hd9 (by linarith) (by norm_num) (by norm_num)
                        · by_cases hd10 : D ≤ 83 / 200
                          · exact box (21/100) (331/1000) (83/200) (533/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs2 (by linarith) hd10 (by linarith) (by norm_num) (by norm_num)
                          · by_cases hd11 : D ≤ 21 / 50
                            · exact box (21/100) (163/500) (21/50) (531/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs2 (by linarith) hd11 (by linarith) (by norm_num) (by norm_num)
                            · exact box (21/100) (321/1000) (27/64) (529/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs2 (by linarith) hPD0 (by linarith) (by norm_num) (by norm_num)
      -- Strip 3: `21/100 < t3 ≤ 9/40` (5 boxes)
      · by_cases hs3 : t3 ≤ 9 / 40
        · by_cases hd1 : D ≤ 19 / 50
          · exact box (9/40) (347/1000) (19/50) (549/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs3 (by linarith) hd1 hQE0 (by norm_num) (by norm_num)
          · by_cases hd2 : D ≤ 39 / 100
            · exact box (9/40) (341/1000) (39/100) (11/40) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs3 (by linarith) hd2 (by linarith) (by norm_num) (by norm_num)
            · by_cases hd3 : D ≤ 2 / 5
              · exact box (9/40) (331/1000) (2/5) (547/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs3 (by linarith) hd3 (by linarith) (by norm_num) (by norm_num)
              · by_cases hd4 : D ≤ 41 / 100
                · exact box (9/40) (321/1000) (41/100) (543/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs3 (by linarith) hd4 (by linarith) (by norm_num) (by norm_num)
                · exact box (9/40) (311/1000) (27/64) (539/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs3 (by linarith) hPD0 (by linarith) (by norm_num) (by norm_num)
        -- Strip 4: `9/40 < t3 ≤ 119/500` (3 boxes)
        · by_cases hs4 : t3 ≤ 119 / 500
          · by_cases hd1 : D ≤ 19 / 50
            · exact box (119/500) (347/1000) (19/50) (113/400) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs4 (by linarith) hd1 hQE0 (by norm_num) (by norm_num)
            · by_cases hd2 : D ≤ 2 / 5
              · exact box (119/500) (163/500) (2/5) (559/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs4 (by linarith) hd2 (by linarith) (by norm_num) (by norm_num)
              · exact box (119/500) (153/500) (27/64) (11/40) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs4 (by linarith) hPD0 (by linarith) (by norm_num) (by norm_num)
          -- Strip 5: `119/500 < t3 ≤ 1/4` (4 boxes)
          · by_cases hd1 : D ≤ 71 / 200
            · exact box (1/4) (347/1000) (71/200) (143/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht3_le (by linarith) hd1 hQE0 (by norm_num) (by norm_num)
            · by_cases hd2 : D ≤ 19 / 50
              · exact box (1/4) (169/500) (19/50) (23/80) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht3_le (by linarith) hd2 (by linarith) (by norm_num) (by norm_num)
              · by_cases hd3 : D ≤ 2 / 5
                · exact box (1/4) (313/1000) (2/5) (113/400) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht3_le (by linarith) hd3 (by linarith) (by norm_num) (by norm_num)
                · exact box (1/4) (293/1000) (27/64) (69/250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht3_le (by linarith) hPD0 (by linarith) (by norm_num) (by norm_num)

/-! ### 4. Main End-to-End Theorem: `7 ≤ V.card` -/

/-- **End-to-End No-6-Vertex Polyhedron Theorem (`7 ≤ V.card`) Directly from `IsMonoUnstable V G R`**:
Every 3D full-dimensional homogeneous mono-unstable convex polyhedron has at least 7 vertices. -/
theorem monoUnstable_card_ge_seven {V : Finset E3} {G R : E3} (h : IsMonoUnstable V G R) :
    7 ≤ V.card := by
  classical
  by_contra hlt
  have hcard6 : V.card = 6 := by have := monoUnstable_card_ge_six h; omega
  obtain ⟨parent, _, hpar, _⟩ := monoUnstable_blocking_tree h
  obtain ⟨v₄, hv₄, hno3⟩ := monoUnstable_blocking_depth_ge_four h
  have hv₄_ne_R : v₄ ≠ R := fun hEq => hno3 0 (by omega) ⟨by rw [hEq]; exact Walk.nil⟩
  obtain ⟨hv₃, he4, hlt4⟩ := hpar v₄ hv₄ hv₄_ne_R
  set v₃ := parent v₄
  have hv₃_ne_R : v₃ ≠ R := fun hEq =>
    hno3 1 (by omega) ⟨by rw [← hEq]; exact Walk.cons he4 Walk.nil⟩
  obtain ⟨hv₂, he3, hlt3⟩ := hpar v₃ hv₃ hv₃_ne_R
  set v₂ := parent v₃
  have hv₂_ne_R : v₂ ≠ R := fun hEq =>
    hno3 2 (by omega) ⟨by rw [← hEq]; exact Walk.cons he3 (Walk.cons he4 Walk.nil)⟩
  obtain ⟨hv₁, he2, hlt2⟩ := hpar v₂ hv₂ hv₂_ne_R
  set v₁ := parent v₂
  have hv₁_ne_R : v₁ ≠ R := fun hEq =>
    hno3 3 (by omega) ⟨by rw [← hEq]; exact Walk.cons he2 (Walk.cons he3 (Walk.cons he4 Walk.nil))⟩
  obtain ⟨hv₀, he1, hlt1⟩ := hpar v₁ hv₁ hv₁_ne_R
  set v₀ := parent v₁
  have hne43 : v₄ ≠ v₃ := fun hEq => by rw [hEq] at hlt4; exact lt_irrefl _ hlt4
  have hne42 : v₄ ≠ v₂ := fun hEq => by rw [hEq] at hlt4; linarith
  have hne41 : v₄ ≠ v₁ := fun hEq => by rw [hEq] at hlt4; linarith
  have hne40 : v₄ ≠ v₀ := fun hEq => by rw [hEq] at hlt4; linarith
  have hne32 : v₃ ≠ v₂ := fun hEq => by rw [hEq] at hlt3; exact lt_irrefl _ hlt3
  have hne31 : v₃ ≠ v₁ := fun hEq => by rw [hEq] at hlt3; linarith
  have hne30 : v₃ ≠ v₀ := fun hEq => by rw [hEq] at hlt3; linarith
  have hne21 : v₂ ≠ v₁ := fun hEq => by rw [hEq] at hlt2; exact lt_irrefl _ hlt2
  have hne20 : v₂ ≠ v₀ := fun hEq => by rw [hEq] at hlt2; linarith
  have hne10 : v₁ ≠ v₀ := fun hEq => by rw [hEq] at hlt1; exact lt_irrefl _ hlt1
  let S5 : Finset E3 := {v₄, v₃, v₂, v₁, v₀}
  have hS5_sub : S5 ⊆ V := by
    intro x hx
    simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hS5_card : S5.card = 5 := by
    simp only [S5, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
      Finset.mem_singleton, not_or, hne43, hne42, hne41, hne40, hne32, hne31, hne30, hne21,
      hne20, hne10, not_false_eq_true, and_self]
  have hsdiff_card : (V \ S5).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS5_sub, hcard6, hS5_card]
  obtain ⟨w, hw_sdiff⟩ := Finset.card_eq_one.mp hsdiff_card
  have hwV : w ∈ V := (Finset.mem_sdiff.mp (hw_sdiff ▸ Finset.mem_singleton_self w)).1
  have hwS5 : w ∉ S5 := (Finset.mem_sdiff.mp (hw_sdiff ▸ Finset.mem_singleton_self w)).2
  have hVcov : ∀ v ∈ V, v = w ∨ v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄ := by
    intro v hv
    by_cases hvS : v ∈ S5
    · simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hvS
      rcases hvS with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
    · have hmem : v ∈ V \ S5 := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
      rw [hw_sdiff, Finset.mem_singleton] at hmem
      exact Or.inl hmem
  by_cases hv₀R : v₀ = R
  · -- Case A: `v₀ = R`, so `w ≠ R` and `parent w ∈ S5 = {v₄, v₃, v₂, v₁, R}`.
    have hw_ne_R : w ≠ R := fun hEq => hwS5 (by
      rw [hEq, ← hv₀R]; simp [S5])
    obtain ⟨hpwV, hew, hltw⟩ := hpar w hwV hw_ne_R
    have hpw_ne_w : parent w ≠ w := fun hEq => by rw [hEq] at hltw; exact lt_irrefl _ hltw
    have hpw_cases : parent w = R ∨ parent w = v₁ ∨ parent w = v₂ ∨ parent w = v₃ ∨ parent w = v₄ := by
      rcases hVcov (parent w) hpwV with hEq | hEq | hEq | hEq | hEq | hEq
      · exact (hpw_ne_w hEq).elim
      · exact Or.inl (hEq.trans hv₀R)
      · exact Or.inr (Or.inl hEq)
      · exact Or.inr (Or.inr (Or.inl hEq))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hEq)))
    set s := ‖R - G‖⁻¹
    set u := s • (R - G)
    have hs_pos : 0 < s := inv_pos.mpr h.root_norm_pos
    have hu : ‖u‖ = 1 := (monoUnstable_normalized_walks h).1
    have he1' : canStep u (s • (v₁ - G)) := by
      dsimp only [u]; rw [← hv₀R]; exact canStep_smul hs_pos.le he1
    have he2' : canStep (s • (v₁ - G)) (s • (v₂ - G)) := canStep_smul hs_pos.le he2
    have he3' : canStep (s • (v₂ - G)) (s • (v₃ - G)) := canStep_smul hs_pos.le he3
    have he4' : canStep (s • (v₃ - G)) (s • (v₄ - G)) := canStep_smul hs_pos.le he4
    have ht1 : -inner ℝ u (s • (v₁ - G)) ≤ 0 := by linarith [canStep_inner_nonneg he1']
    have ht2 : -inner ℝ u (s • (v₂ - G)) ≤ 1 / 8 := path2_last1 hu he1' he2'
    have ht3 : -inner ℝ u (s • (v₃ - G)) ≤ 1 / 4 := path3_last1 hu he1' he2' he3'
    have ht4 : -inner ℝ u (s • (v₄ - G)) < 347 / 1000 := path4_last1 hu he1' he2' he3' he4'
    rcases hpw_cases with hpwR | hpw1 | hpw2 | hpw3 | hpw4
    · -- `parent w = R`: `t(w) ≤ 0 ≤ 1/4`, only `v₄` beyond `1/4`
      have hew' : canStep u (s • (w - G)) := by
        dsimp only [u]; rw [← hpwR]; exact canStep_smul hs_pos.le hew
      have htw : -inner ℝ u (s • (w - G)) ≤ 1 / 4 := by linarith [canStep_inner_nonneg hew']
      have hother : ∀ v ∈ V, v ≠ v₄ → v ≠ w → -inner ℝ u (s • (v - G)) ≤ 1 / 4 := by
        intro v hv hv4 hvw
        rcases hVcov v hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hvw rfl).elim
        · rw [hv₀R, show s • (R - G) = u from rfl, real_inner_self_eq_norm_sq, hu]; norm_num
        · linarith
        · linarith
        · exact ht3
        · exact (hv4 rfl).elim
      have hv4_ge : (1 / 3 : ℝ) ≤ -inner ℝ u (s • (v₄ - G)) := by
        obtain ⟨z, hz, hzdep⟩ := monoUnstable_exists_depth_ge_one_third h
        by_cases hz4 : z = v₄
        · rwa [hz4] at hzdep
        · by_cases hzw : z = w
          · subst hzw; linarith
          · linarith [hother z hz hz4 hzw]
      exact monoUnstable_two_vertex_cut_false h hv₄ hwV
        (a := 1/4) (E_hi := 1/4) (D_hi := 347/1000) (f_hi := 1/4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hother (by linarith) (by linarith) ht4.le htw
        (secIntercept_le_of_rat_lt (by norm_num) le_rfl (by norm_num) (by norm_num) (Or.inl le_rfl))
        (by norm_num)
    · -- `parent w = v₁`: `t(w) ≤ 1/8 ≤ 1/4`
      have hew' : canStep (s • (v₁ - G)) (s • (w - G)) := by
        rw [← hpw1]; exact canStep_smul hs_pos.le hew
      have htw : -inner ℝ u (s • (w - G)) ≤ 1 / 4 := by linarith [path2_last1 hu he1' hew']
      have hother : ∀ v ∈ V, v ≠ v₄ → v ≠ w → -inner ℝ u (s • (v - G)) ≤ 1 / 4 := by
        intro v hv hv4 hvw
        rcases hVcov v hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hvw rfl).elim
        · rw [hv₀R, show s • (R - G) = u from rfl, real_inner_self_eq_norm_sq, hu]; norm_num
        · linarith
        · linarith
        · exact ht3
        · exact (hv4 rfl).elim
      have hv4_ge : (1 / 3 : ℝ) ≤ -inner ℝ u (s • (v₄ - G)) := by
        obtain ⟨z, hz, hzdep⟩ := monoUnstable_exists_depth_ge_one_third h
        by_cases hz4 : z = v₄
        · rwa [hz4] at hzdep
        · by_cases hzw : z = w
          · subst hzw; linarith
          · linarith [hother z hz hz4 hzw]
      exact monoUnstable_two_vertex_cut_false h hv₄ hwV
        (a := 1/4) (E_hi := 1/4) (D_hi := 347/1000) (f_hi := 1/4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hother (by linarith) (by linarith) ht4.le htw
        (secIntercept_le_of_rat_lt (by norm_num) le_rfl (by norm_num) (by norm_num) (Or.inl le_rfl))
        (by norm_num)
    · -- `parent w = v₂`: `t(w) ≤ 1/4`
      have hew' : canStep (s • (v₂ - G)) (s • (w - G)) := by
        rw [← hpw2]; exact canStep_smul hs_pos.le hew
      have htw : -inner ℝ u (s • (w - G)) ≤ 1 / 4 := path3_last1 hu he1' he2' hew'
      have hother : ∀ v ∈ V, v ≠ v₄ → v ≠ w → -inner ℝ u (s • (v - G)) ≤ 1 / 4 := by
        intro v hv hv4 hvw
        rcases hVcov v hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hvw rfl).elim
        · rw [hv₀R, show s • (R - G) = u from rfl, real_inner_self_eq_norm_sq, hu]; norm_num
        · linarith
        · linarith
        · exact ht3
        · exact (hv4 rfl).elim
      have hv4_ge : (1 / 3 : ℝ) ≤ -inner ℝ u (s • (v₄ - G)) := by
        obtain ⟨z, hz, hzdep⟩ := monoUnstable_exists_depth_ge_one_third h
        by_cases hz4 : z = v₄
        · rwa [hz4] at hzdep
        · by_cases hzw : z = w
          · subst hzw; linarith
          · linarith [hother z hz hz4 hzw]
      exact monoUnstable_two_vertex_cut_false h hv₄ hwV
        (a := 1/4) (E_hi := 1/4) (D_hi := 347/1000) (f_hi := 1/4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hother (by linarith) (by linarith) ht4.le htw
        (secIntercept_le_of_rat_lt (by norm_num) le_rfl (by norm_num) (by norm_num) (Or.inl le_rfl))
        (by norm_num)
    · -- `parent w = v₃`: twin depth-4 leaves `v₄, w`, both `< 347/1000`, killed at `a = 1/4`
      have hew' : canStep (s • (v₃ - G)) (s • (w - G)) := by
        rw [← hpw3]; exact canStep_smul hs_pos.le hew
      have htw : -inner ℝ u (s • (w - G)) < 347 / 1000 := path4_last1 hu he1' he2' he3' hew'
      have hother : ∀ v ∈ V, v ≠ v₄ → v ≠ w → -inner ℝ u (s • (v - G)) ≤ 1 / 4 := by
        intro v hv hv4 hvw
        rcases hVcov v hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hvw rfl).elim
        · rw [hv₀R, show s • (R - G) = u from rfl, real_inner_self_eq_norm_sq, hu]; norm_num
        · linarith
        · linarith
        · exact ht3
        · exact (hv4 rfl).elim
      by_cases hord : -inner ℝ u (s • (w - G)) ≤ -inner ℝ u (s • (v₄ - G))
      · have hv4_ge : (1 / 3 : ℝ) ≤ -inner ℝ u (s • (v₄ - G)) := by
          obtain ⟨z, hz, hzdep⟩ := monoUnstable_exists_depth_ge_one_third h
          by_cases hz4 : z = v₄
          · rwa [hz4] at hzdep
          · by_cases hzw : z = w
            · subst hzw; linarith
            · linarith [hother z hz hz4 hzw]
        exact monoUnstable_two_vertex_cut_false h hv₄ hwV
          (a := 1/4) (E_hi := 347/1000) (D_hi := 347/1000) (f_hi := 285/1000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hother hord (by linarith) ht4.le htw.le
          (secIntercept_le_of_rat_eq (by norm_num)) (by norm_num)
      · push Not at hord
        have hw_ge : (1 / 3 : ℝ) ≤ -inner ℝ u (s • (w - G)) := by
          obtain ⟨z, hz, hzdep⟩ := monoUnstable_exists_depth_ge_one_third h
          by_cases hzw : z = w
          · rwa [hzw] at hzdep
          · by_cases hz4 : z = v₄
            · subst hz4; linarith
            · linarith [hother z hz hz4 hzw]
        exact monoUnstable_two_vertex_cut_false h hwV hv₄
          (a := 1/4) (E_hi := 347/1000) (D_hi := 347/1000) (f_hi := 285/1000)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun v hv hvw hv4 => hother v hv hv4 hvw) hord.le (by linarith) htw.le ht4.le
          (secIntercept_le_of_rat_eq (by norm_num)) (by norm_num)
    · -- `parent w = v₄`: single 5-step path `R = v₀ → v₁ → v₂ → v₃ → v₄ → w`
      have he1R : canStep (R - G) (v₁ - G) := hv₀R ▸ he1
      have he5w : canStep (v₄ - G) (w - G) := hpw4 ▸ hew
      have hcov5 : ∀ v ∈ V, v = R ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄ ∨ v = w := by
        intro v hv
        rcases hVcov v hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inl hv₀R
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      exact path5_card6_false h hv₄ hwV hcov5 he1R he2 he3 he4 he5w
  · -- Case B: `v₀ ≠ R`, so `parent v₀ = w = R`, giving the 5-step path `R = w → v₀ → v₁ → v₂ → v₃ → v₄`!
    obtain ⟨hp0V, he0, hlt0⟩ := hpar v₀ hv₀ hv₀R
    have hp0_eq_w : parent v₀ = w := by
      rcases hVcov (parent v₀) hp0V with hEq | hEq | hEq | hEq | hEq | hEq
      · exact hEq
      · rw [hEq] at hlt0; exact (lt_irrefl _ hlt0).elim
      · rw [hEq] at hlt0; linarith
      · rw [hEq] at hlt0; linarith
      · rw [hEq] at hlt0; linarith
      · rw [hEq] at hlt0; linarith
    have hw_eq_R : w = R := by
      rcases hVcov R h.root_mem_finset with hEq | hEq | hEq | hEq | hEq | hEq
      · exact hEq.symm
      · exact (hv₀R hEq.symm).elim
      · exact (hv₁_ne_R hEq.symm).elim
      · exact (hv₂_ne_R hEq.symm).elim
      · exact (hv₃_ne_R hEq.symm).elim
      · exact (hv₄_ne_R hEq.symm).elim
    have he0R : canStep (R - G) (v₀ - G) := by rwa [← hw_eq_R, ← hp0_eq_w]
    have hcov5 : ∀ v ∈ V, v = R ∨ v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃ ∨ v = v₄ := by
      intro v hv
      rcases hVcov v hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl hw_eq_R
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    exact path5_card6_false h hv₃ hv₄ hcov5 he0R he1 he2 he3 he4

end Lean13.Lower7

#print axioms Lean13.Lower7.secIntercept_le_of_rat_lt
#print axioms Lean13.Lower7.monoUnstable_two_vertex_cut_false
#print axioms Lean13.Lower7.monoUnstable_card_ge_seven
