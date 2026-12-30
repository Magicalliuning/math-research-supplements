import YangMillsWilsonTransfer
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Finite-sample reflection positivity for the true gauge-fixed Wilson
temporal kernel and its spatial half-action factors. -/
namespace YangMillsWilsonGram
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer Matrix Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
variable {I : Type*} [Fintype I] {g : GaugeGroup} {l : ℕ+}

private theorem rank_one (x : I → ℝ) : (Matrix.of fun i j => x i*x j).PosSemidef := by
  simpa [vecMulVec] using Matrix.posSemidef_vecMulVec_self_star x

private theorem ones : (Matrix.of fun (_ _ : I) => (1:ℝ)).PosSemidef := by
  simpa using rank_one (fun _ : I => (1:ℝ))

private theorem entry_pow {A : Matrix I I ℝ} (ha : A.PosSemidef) (n : ℕ) :
    (Matrix.of fun i j => A i j ^ n).PosSemidef := by
  induction n with
  | zero => simpa using (ones (I := I))
  | succ n ih => simpa [Matrix.hadamard, pow_succ] using ih.hadamard ha

/-- Entrywise exponential of a positive semidefinite real matrix. -/
theorem entry_exp {A : Matrix I I ℝ} (ha : A.PosSemidef) :
    (Matrix.of fun i j => Real.exp (A i j)).PosSemidef := by
  classical
  let B (n : ℕ) : Matrix I I ℝ := Matrix.of fun i j => 1 + A i j/(n:ℝ)
  have hB (n : ℕ) : (B n).PosSemidef := by
    convert (ones (I := I)).add (ha.smul (a := ((n:ℝ)⁻¹)) (by positivity)) using 1
    ext i j
    simp [B, div_eq_inv_mul]
  let Q (n : ℕ) : Matrix I I ℝ := Matrix.of fun i j => B n i j ^ n
  have hQ (n : ℕ) : (Q n).PosSemidef := entry_pow (hB n) n
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change Real.exp (A j i) = Real.exp (A i j)
    exact congrArg _ (ha.1.apply i j)
  · intro x
    let t (n : ℕ) := star x ⬝ᵥ ((Q n) *ᵥ x)
    have ht : Tendsto t atTop (𝓝 (star x ⬝ᵥ ((Matrix.of fun i j => Real.exp (A i j)) *ᵥ x))) := by
      unfold t dotProduct mulVec
      apply tendsto_finsetSum
      intro i _
      exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ =>
        (Real.tendsto_one_add_div_pow_exp (A i j)).mul_const _)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun n => (hQ n).dotProduct_mulVec_nonneg _

private theorem trace_gram (V : I → g.image) :
    (Matrix.of fun i j => ((V i * (V j)⁻¹).val.val.trace.re)).PosSemidef := by
  let A (i : I) := (V i).val.val
  let R (u v : Fin (g.n+1)) (i : I) := ((A i) u v).re
  let S (u v : Fin (g.n+1)) (i : I) := ((A i) u v).im
  have h (u v) := (rank_one (R u v)).add (rank_one (S u v))
  apply (show (Matrix.of fun i j => ((V i * (V j)⁻¹).val.val.trace.re)) =
      ∑ u, ∑ v, ((Matrix.of fun i j => R u v i*R u v j) + (Matrix.of fun i j => S u v i*S u v j)) by
    ext i j
    change (A i * (A j).conjTranspose).trace.re = _
    simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.mul_re,
      R,S,Matrix.sum_apply,Complex.re_sum]).symm ▸
    (Matrix.posSemidef_sum _ fun u _ => Matrix.posSemidef_sum _ fun v _ => h u v)

private theorem increment_gram (β : ℝ) (hb : 0 ≤ β) (V : I → g.image) :
    (Matrix.of fun i j => incrementWeight β (V j * (V i)⁻¹)).PosSemidef := by
  let D : ℝ := ((g.n+1:ℕ):ℝ)
  let A : Matrix I I ℝ := Matrix.of fun i j => (V i * (V j)⁻¹).val.val.trace.re
  have hA : A.PosSemidef := trace_gram V
  have h := (entry_exp (hA.smul (div_nonneg hb (by dsimp [D]; positivity : 0 ≤ D)))).smul
    (Real.exp_pos (-β)).le
  convert h using 1
  ext i j
  simp only [incrementWeight,_root_.mul_inv_rev,inv_inv,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← Real.exp_add]
  congr 1
  dsimp [A,D]
  ring

def fixedKernel (β : ℝ) (U V : Slice g l) : ℝ := ∏ e, incrementWeight β (V e*(U e)⁻¹)

theorem fixed_gram {β : ℝ} (hb : 0 ≤ β) (V : I → Slice g l) :
    (Matrix.of fun i j => fixedKernel β (V i) (V j)).PosSemidef := by
  classical
  have hp (F : Finset (SpatialEdge l)) :
      (Matrix.of fun i j => ∏ e ∈ F, incrementWeight β (V j e*(V i e)⁻¹)).PosSemidef := by
    induction F using Finset.induction_on with
    | empty => simpa using (ones (I := I))
    | insert e F he ih =>
      simpa [Finset.prod_insert he,Matrix.hadamard] using (increment_gram β hb (fun i => V i e)).hadamard ih
  exact hp Finset.univ

theorem spatial_fixed_gram {β : ℝ} (hb : 0 ≤ β) (V : I → Slice g l) :
    (Matrix.of fun i j => halfWeight β (V i)*fixedKernel β (V i) (V j)*halfWeight β (V j)).PosSemidef := by
  simpa [Matrix.hadamard,mul_right_comm] using (rank_one (fun i => halfWeight β (V i))).hadamard (fixed_gram hb V)

/-- The true slab and the gauge-fixed positive Gram kernel have the same
action on bounded gauge-invariant tests after both spatial half-weights. -/
theorem spatial_fixed_action (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    (U : Slice g l) (F : Slice g l → ℝ) (hF : GaugeInvariant F) (hm : Measurable F)
    {b : ℝ} (hb : ∀ V, |F V| ≤ b) :
    halfWeight β U * (∫ V, slabWeight C β U V * (halfWeight β V * F V) ∂boundaryHaar C l) =
    halfWeight β U * (∫ V, fixedKernel β U V * (halfWeight β V * F V) ∂boundaryHaar C l) := by
  rw [wilson_spatial_transfer C hβ U F hF hm hb]
  apply congrArg (halfWeight β U * ·)
  have hg : GaugeInvariant (fun V => halfWeight β V * F V) := fun a V => by
    change halfWeight β (YangMillsWilsonTransfer.gauge a V) * F (YangMillsWilsonTransfer.gauge a V) = _
    rw [halfWeight_gauge β a V, hF a V]
  have he (V : Slice g l) :
      Real.exp (-β * temporalEnergy U V (fun _ => 1)) = fixedKernel β U V := by
    unfold temporalEnergy fixedKernel
    rw [Finset.mul_sum,Real.exp_sum]
    simp only [mixed,incrementWeight,inv_one,mul_one,one_mul,_root_.mul_inv_rev,inv_inv]
  simpa only [he] using (fixed_time_convolution C β U (fun _ => 1) _ hg).symm

/-- A bounded measurable kernel whose finite sample sums are nonnegative has
nonnegative product integral. This uses i.i.d. samples from the same measure;
the diagonal contribution is only linear in the sample size. -/
theorem integral_nonneg_of_sample {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X × X → ℝ) (mk : Measurable K)
    {a : ℝ} (ha : ∀ p, |K p| ≤ a)
    (h : ∀ (n : ℕ) (v : Fin n → X), 0 ≤ ∑ i, ∑ j, K (v i,v j)) :
    0 ≤ ∫ p, K p ∂μ.prod μ := by
  classical
  let D := ∫ x, K (x,x) ∂μ
  let B := ∫ p, K p ∂μ.prod μ
  have bound (n : ℕ) : 0 ≤ D + (n:ℝ) * B := by
    let ν := Measure.pi (fun _ : Fin (n+1) => μ)
    have ind : ProbabilityTheory.iIndepFun (fun (i : Fin (n+1)) (v : Fin (n+1) → X) => v i) ν :=
      ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin (n+1) => μ)
        (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
    let L (i j : Fin (n+1)) (v : Fin (n+1) → X) := K (v i,v j)
    have li (i j) : Integrable (L i j) ν := by
      exact (integrable_const a).mono' (mk.comp ((measurable_pi_apply i).prodMk
        (measurable_pi_apply j))).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ha (v i,v j))
    have ev (i j) : ∫ v, L i j v ∂ν = (if i=j then D-B else 0) + B := by
      by_cases hij : i=j
      · subst j
        simp only [if_true, sub_add_cancel]
        exact integral_comp_eval (μ := fun _ : Fin (n+1) => μ)
          (f := fun x => K (x,x)) (mk.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
      · simp only [if_neg hij, zero_add]
        let m (v : Fin (n+1) → X) := (v i,v j)
        have mm : Measurable m := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
        have map : ν.map m = μ.prod μ := by
          change ν.map (fun v => (v i,v j)) = _
          rw [(ind.indepFun hij).map_prod_eq_prod_map_map
            (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable,
            (measurePreserving_eval (fun _ : Fin (n+1) => μ) i).map_eq,
            (measurePreserving_eval (fun _ : Fin (n+1) => μ) j).map_eq]
        change ∫ v, K (m v) ∂ν = ∫ p, K p ∂μ.prod μ
        rw [← map, integral_map mm.aemeasurable mk.aestronglyMeasurable]
    have total : 0 ≤ ∫ v, ∑ i, ∑ j, L i j v ∂ν := integral_nonneg (fun v => h (n+1) v)
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => li i j))] at total
    simp_rw [integral_finsetSum _ (fun j _ => li _ j), ev, Finset.sum_add_distrib] at total
    simp [nsmul_eq_mul] at total
    have neq : (0:ℝ) < n+1 := by positivity
    apply nonneg_of_mul_nonneg_right (a := (n:ℝ)+1) _ neq
    nlinarith only [total]
  by_contra! neg
  have hn : B < 0 := neg
  obtain ⟨n,hn'⟩ := exists_nat_gt (D / (-B))
  have hi := (div_lt_iff₀ (neg_pos.mpr hn)).mp hn'
  linarith [bound n]

private instance imageSecondCountable (g : GaugeGroup) : SecondCountableTopology g.image := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

private theorem cost_cont : Continuous (fun u : g.image => 1 - u.val.val.trace.re / ((g.n+1:ℕ):ℝ)) := by
  apply continuous_const.sub
  apply Continuous.div_const
  apply Complex.continuous_re.comp
  exact continuous_finsetSum _ (fun i _ => (continuous_subtype_val.comp continuous_subtype_val).matrix_elem i i)

private theorem half_cont (β : ℝ) : Continuous (halfWeight (g := g) (l := l) β) := by
  apply Real.continuous_exp.comp
  apply continuous_const.mul
  unfold spatialEnergy
  apply continuous_finsetSum
  intro p _
  apply cost_cont.comp
  unfold spatialFace
  exact (continuous_apply _).mul ((continuous_apply _).mul
    ((continuous_apply _).inv.mul (continuous_apply _).inv))

private theorem fixed_measurable (β : ℝ) :
    Measurable (fun p : Slice g l × Slice g l => fixedKernel β p.1 p.2) := by
  unfold fixedKernel
  apply Finset.measurable_prod
  intro e _
  apply Real.measurable_exp.comp
  apply measurable_const.mul
  apply cost_cont.measurable.comp
  exact (((measurable_pi_apply e).comp measurable_snd).mul
    ((measurable_pi_apply e).comp measurable_fst).inv).inv

private theorem fixed_bounds {β : ℝ} (hb : 0 ≤ β) (U V : Slice g l) :
    0 ≤ fixedKernel β U V ∧ fixedKernel β U V ≤ 1 := by
  have pos (e : SpatialEdge l) : 0 ≤ incrementWeight β (V e * (U e)⁻¹) := (Real.exp_pos _).le
  exact ⟨Finset.prod_nonneg (fun e _ => pos e), Finset.prod_le_one (fun e _ => pos e) (fun e _ =>
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (YangMillsWilsonLink.unitary_trace_cost_bounds _).1))⟩

/-- Positivity of the real Wilson transfer quadratic form in the finite-volume
gauge-invariant sector, for bounded measurable real tests. -/
theorem wilson_quadratic_nonneg (C : WilsonFamily g) {β : ℝ} (hβ : 0 ≤ β)
    (F : Slice g l → ℝ) (hF : GaugeInvariant F) (hm : Measurable F)
    {b : ℝ} (hb : ∀ V, |F V| ≤ b) :
    0 ≤ ∫ U, F U * (halfWeight β U *
      ∫ V, slabWeight C β U V * (halfWeight β V * F V) ∂boundaryHaar C l) ∂boundaryHaar C l := by
  let : IsProbabilityMeasure C.haar := C.probability
  let μ := boundaryHaar C l
  let f (U : Slice g l) := halfWeight β U * F U
  let K (p : Slice g l × Slice g l) := f p.1 * (fixedKernel β p.1 p.2 * f p.2)
  have mf : Measurable f := (half_cont β).measurable.mul hm
  have mk : Measurable K := (mf.comp measurable_fst).mul ((fixed_measurable β).mul (mf.comp measurable_snd))
  have bf (U) : |f U| ≤ b := by
    rw [show |f U| = halfWeight β U * |F U| by simp [f,abs_mul,abs_of_pos (halfWeight_bounds hβ U).1]]
    exact (mul_le_of_le_one_left (abs_nonneg _) (halfWeight_bounds hβ U).2).trans (hb U)
  have bk (p) : |K p| ≤ b*b := by
    simp only [K,abs_mul,abs_of_nonneg (fixed_bounds hβ _ _).1]
    exact mul_le_mul (bf _) ((mul_le_of_le_one_left (abs_nonneg _) (fixed_bounds hβ _ _).2).trans (bf _))
      (mul_nonneg (fixed_bounds hβ _ _).1 (abs_nonneg _)) ((abs_nonneg (f p.1)).trans (bf p.1))
  have q := integral_nonneg_of_sample μ K mk bk (fun n v => by
    simpa [K, dotProduct, mulVec, Finset.mul_sum, mul_assoc] using
      (fixed_gram hβ v).dotProduct_mulVec_nonneg (fun i => f (v i)))
  have ki : Integrable K (μ.prod μ) := (integrable_const (b*b)).mono' mk.aestronglyMeasurable
    (Filter.Eventually.of_forall bk)
  rw [integral_prod K ki] at q
  simp_rw [spatial_fixed_action C hβ _ F hF hm hb]
  convert q using 1
  apply integral_congr_ae
  filter_upwards with U
  change _ = ∫ V, f U * (fixedKernel β U V * f V) ∂μ
  rw [integral_const_mul]
  dsimp [f,μ]
  ring

end
end YangMillsWilsonGram
