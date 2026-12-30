import YangMillsPeriodicTransfer
import YangMillsResponse
import YangMillsCut

/-! Exact elimination of temporal links outside genuine finite Wilson insertion stencils. -/
namespace YangMillsTimeStencil
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer YangMillsPeriodicTransfer YangMillsWilsonLink YangMillsPlaquette
open MeasureTheory Set Filter
open scoped BigOperators Topology Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def times (D : Finset (Axis → ℤ)) (x : Site l) : Finset (Time l) :=
  D.image fun z => (z timeAxis : ZMod l.val) + x timeAxis

theorem times_card (D : Finset (Axis → ℤ)) (x : Site l) : (times D x).card ≤ D.card :=
  Finset.card_image_le

def Local (S : Finset (Time l)) (F : Clocks g l → ℂ) :=
  ∀ τ σ, (∀ t ∈ S, τ t = σ t) → F τ = F σ

/-- The original locality axiom controls all temporal coordinates, with a uniform finite
time footprint for each token and arbitrary four-dimensional insertions. -/
theorem token_local {C : WilsonFamily g} (R : WilsonRegularity C) (v : C.Token) :
    ∃ D : Finset (Axis → ℤ), ∀ N p (x : Site (C.period p * C.denominator N))
      (U : Paths g (C.period p * C.denominator N)),
      Local (times D x) (fun τ => C.insertion N p v x (assemble g _ (U,τ))) := by
  obtain ⟨D,hD⟩ := R.localSupport v
  refine ⟨D, ?_⟩
  intro N p x U τ σ agree
  apply hD N p x
  intro e hbase _
  obtain ⟨q,rfl⟩ := (edgeIndex _).surjective e
  rcases q with ⟨t,e⟩ | ⟨t,y⟩
  · have h (κ : Clocks g (C.period p * C.denominator N)) :
        (assemble g _ (U,κ)) ((edgeIndex _) (.inl (t,e))) = U t e :=
      congrFun (congrFun (congrArg Prod.fst ((assemble g _).left_inv (U,κ))) t) e
    rw [h,h]
  · have h (κ : Clocks g (C.period p * C.denominator N)) :
        (assemble g _ (U,κ)) ((edgeIndex _) (.inr (t,y))) = κ t y :=
      congrFun (congrFun (congrArg Prod.snd ((assemble g _).left_inv (U,κ))) t) y
    rw [h,h]
    apply congrFun (agree t ?_) y
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hbase
    refine Finset.mem_image.mpr ⟨z,hz,?_⟩
    have ht := congrFun he timeAxis
    change (z timeAxis : ZMod _) + x timeAxis = (siteAt y t) timeAxis at ht
    simpa only [siteAt,timeAxis,Fin.snoc_last] using ht

/-- A whole finite token word only needs the union of the individual time footprints. -/
theorem word_local {C : WilsonFamily g} (R : WilsonRegularity C) {n : ℕ} (v : Fin n → C.Token) :
    ∃ D : Fin n → Finset (Axis → ℤ), ∀ N p (x : Fin n → Site (C.period p * C.denominator N))
      (U : Paths g (C.period p * C.denominator N)),
      Local (Finset.univ.biUnion (fun i => times (D i) (x i)))
        (fun τ => ∏ i, C.insertion N p (v i) (x i) (assemble g _ (U,τ))) := by
  classical
  choose D hD using fun i => token_local R (v i)
  refine ⟨D, ?_⟩
  intro N p x U τ σ h
  apply Finset.prod_congr rfl
  intro i _
  apply hD i N p (x i) U τ σ
  intro t ht
  exact h t (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩)

def weight (β : ℝ) (U : Paths g l) (t : Time l) (τ : Temporal g l) : ℂ :=
  (halfWeight β (U t) * Real.exp (-β * temporalEnergy (U t) (U (t+1)) τ) *
    halfWeight β (U (t+1)) : ℝ)

def slab (C : WilsonFamily g) (β : ℝ) (U : Paths g l) (t : Time l) : ℂ :=
  (halfWeight β (U t) * slabWeight C β (U t) (U (t+1)) * halfWeight β (U (t+1)) : ℝ)

private theorem weight_int (C : WilsonFamily g) (β : ℝ) (U : Paths g l) (t : Time l) :
    (∫ κ, weight β U t κ ∂timeHaar C l) = slab C β U t := by
  unfold weight slab
  rw [integral_complex_ofReal, integral_mul_const, integral_const_mul]
  rfl

abbrev Block (g : GaugeGroup) (S : Finset (Time l)) := (t : {t // t ∈ S}) → Temporal g l
abbrev blockHaar (C : WilsonFamily g) (S : Finset (Time l)) :=
  Measure.pi fun _ : {t // t ∈ S} => timeHaar C l

def fill (S : Finset (Time l)) (κ : Block g S) : Clocks g l :=
  fun t => if h : t ∈ S then κ ⟨t,h⟩ else 1

/-- Every omitted layer gives the exact interacting Wilson slab, while the retained
integral permits the observable to depend arbitrarily on all its temporal links. -/
theorem outside_slabs (C : WilsonFamily g) (β : ℝ) (U : Paths g l)
    (S : Finset (Time l)) (F : Clocks g l → ℂ) (hf : Local S F) :
    (∫ τ, (ringWeight β U τ : ℂ) * F τ ∂clockHaar C l) =
      (∫ κ, (∏ t : {t // t ∈ S}, weight β U t (κ t)) * F (fill S κ) ∂blockHaar C S) *
        ∏ t : {t // t ∉ S}, slab C β U t := by
  let : IsProbabilityMeasure C.haar := C.probability
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Time l => Temporal g l) (· ∈ S)
  let μ := blockHaar C S
  let ν := Measure.pi fun _ : {t : Time l // t ∉ S} => timeHaar C l
  have hp : MeasurePreserving e (clockHaar C l) (μ.prod ν) := by
    unfold e clockHaar μ ν blockHaar
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : Time l => timeHaar C l) (· ∈ S) using 2
    congr 3
    apply Subsingleton.elim
  let a := fun κ : Block g S => (∏ t : {t // t ∈ S}, weight β U t (κ t)) * F (fill S κ)
  let b := fun ζ : ((t : {t : Time l // t ∉ S}) → Temporal g l) =>
    ∏ t : {t // t ∉ S}, weight β U t (ζ t)
  have eq (τ : Clocks g l) : (ringWeight β U τ : ℂ) * F τ = a (e τ).1 * b (e τ).2 := by
    have eqF : F τ = F (fill S (e τ).1) := by
      apply hf
      intro t ht
      simp only [fill,dif_pos ht]
      rfl
    have hh := Fintype.prod_subtype_mul_prod_subtype (· ∈ S) fun t => weight β U t (τ t)
    change (ringWeight β U τ : ℂ) * F τ =
      ((∏ t : {t // t ∈ S}, weight β U t (τ t)) * F (fill S (e τ).1)) *
        ∏ t : {t // t ∉ S}, weight β U t (τ t)
    calc
      _ = (∏ t, weight β U t (τ t)) * F (fill S (e τ).1) := by
        rw [eqF]
        simp only [ringWeight,weight,Complex.ofReal_prod]
      _ = _ := by
        rw [← hh, mul_right_comm]
        congr 5
        apply Subsingleton.elim
  calc
    _ = ∫ τ, a (e τ).1 * b (e τ).2 ∂clockHaar C l := integral_congr_ae (ae_of_all _ eq)
    _ = ∫ p, a p.1 * b p.2 ∂μ.prod ν := hp.integral_comp' (fun p => a p.1 * b p.2)
    _ = (∫ κ, a κ ∂μ) * ∫ ζ, b ζ ∂ν := integral_prod_mul _ _
    _ = _ := by
      unfold b ν
      rw [integral_fintype_prod_eq_prod]
      simp_rw [weight_int]
      rfl

theorem gibbs_complex (C : WilsonFamily g) (β : ℝ) (H : Configuration g l → ℂ) :
    (∫ A, H A ∂wilsonLaw g l β C.haar) =
      (∫ A, (raw β A : ℂ)*H A ∂YangMillsReplica.prior C l) / (part C l β : ℂ) := by
  have hd : Measurable (fun A : Configuration g l => raw β A / part C l β) :=
    ((Real.continuous_exp.comp (continuous_const.mul energy_cont)).div_const _).measurable
  change (∫ A, H A ∂(YangMillsReplica.prior C l).withDensity
    (fun A => ENNReal.ofReal (raw β A / part C l β))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) H, ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun A => ?_
  dsimp only
  have hn : 0 ≤ raw β A / part C l β := div_nonneg (Real.exp_pos _).le (part_pos C l β).le
  rw [ENNReal.toReal_ofReal hn,
    Complex.real_smul, Complex.ofReal_div]
  ring

def retained (C : WilsonFamily g) (β : ℝ) (U : Paths g l) (S : Finset (Time l))
    (F : Clocks g l → ℂ) : ℂ :=
  (∫ κ, (∏ t : {t // t ∈ S}, weight β U t (κ t)) * F (fill S κ) ∂blockHaar C S) *
    ∏ t : {t // t ∉ S}, slab C β U t

/-- Gives the full normalized Wilson expectation, with exactly the clocks of S retained. -/
theorem local_wilson (C : WilsonFamily g) (β : ℝ) (S : Finset (Time l))
    (H : Configuration g l → ℂ) (hH : Continuous H)
    (hS : ∀ U, Local S (fun τ => H (assemble g l (U,τ)))) :
    (∫ A, H A ∂wilsonLaw g l β C.haar) =
      (∫ U, retained C β U S (fun τ => H (assemble g l (U,τ))) ∂pathHaar C l) / (partition C l β : ℂ) := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : CompactSpace g.image := YangMillsCut.compact_image g
  let μ := (pathHaar C l).prod (clockHaar C l)
  have hi : Integrable (fun A : Configuration g l => (raw β A : ℂ)*H A) (YangMillsReplica.prior C l) :=
    YangMillsResponse.compact_int _ ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul energy_cont))).mul hH)
  have hj : Integrable (fun p : Paths g l × Clocks g l => (ringWeight β p.1 p.2 : ℂ) *
      H (assemble g l p)) μ := by
    have hh : Integrable (fun p : Paths g l × Clocks g l =>
      (raw β (assemble g l p) : ℂ)*H (assemble g l p)) μ :=
      (haar_assemble C l).integrable_comp_of_integrable hi
    simpa only [raw_assemble] using hh
  rw [gibbs_complex,partition_eq,← (haar_assemble C l).integral_comp']
  congr 1
  calc
    _ = ∫ p : Paths g l × Clocks g l, (ringWeight β p.1 p.2 : ℂ)*H (assemble g l p) ∂μ :=
      integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [raw_assemble])
    _ = ∫ U, ∫ τ, (ringWeight β U τ : ℂ)* H (assemble g l (U,τ)) ∂clockHaar C l ∂pathHaar C l :=
      integral_prod _ hj
    _ = _ := integral_congr_ae (ae_of_all _ fun U => outside_slabs C β U S _ (hS U))

/-- The site's actual complex finite moments admit this reduced periodic integral at every
lattice spacing and volume, with stencils fixed before either parameter is chosen. -/
theorem finiteMoment_stencil {C : WilsonFamily g} (R : WilsonRegularity C) {n : ℕ}
    (v : Fin n → C.Token) : ∃ D : Fin n → Finset (Axis → ℤ),
    ∀ N p (x : Fin n → Site (C.period p * C.denominator N)),
    let S := Finset.univ.biUnion (fun i => times (D i) (x i))
    C.finiteMoment N p v x =
      (∫ U, retained C (C.beta N p) U S
        (fun τ => ∏ i, C.insertion N p (v i) (x i) (assemble g _ (U,τ)))
        ∂pathHaar C (C.period p * C.denominator N)) /
        (partition C (C.period p * C.denominator N) (C.beta N p) : ℂ) := by
  classical
  obtain ⟨D,hD⟩ := word_local R v
  refine ⟨D, ?_⟩
  intro N p x
  exact local_wilson C (C.beta N p) _
    (fun A => ∏ i, C.insertion N p (v i) (x i) A)
    (continuous_finsetProd _ fun i _ => R.continuous N p (v i) (x i)) (hD N p x)

end
end YangMillsTimeStencil

