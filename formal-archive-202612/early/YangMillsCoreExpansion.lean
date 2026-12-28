import YangMillsLeaf

namespace YangMillsLeaf
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette YangMillsCut YangMillsResponse
open MeasureTheory Filter Set
open scoped Topology BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def faces (S : Finset (Face l)) (J : Face l → g.image → ℂ) (U : Configuration g l) : ℂ :=
  ∏ p ∈ S, J p (loopAt p U)

private theorem faces_cont (S : Finset (Face l)) {J : Face l → g.image → ℂ} (cj : ∀ p, Continuous (J p)) :
    Continuous (faces S J) :=
  continuous_finsetProd _ fun p _ => (cj p).comp (plaq_cont ..)

def HasLeaf (S : Finset (Face l)) : Prop :=
  ∃ p ∈ S, ∃ b : Bool, ∀ q ∈ S.erase p, leg p b ∉ foot q

private theorem faces_ignores (S : Finset (Face l)) (J : Face l → g.image → ℂ) (e : Edge l)
    (he : ∀ q ∈ S, e ∉ foot q) : Ignores e (faces S J) := by
  intro U V h
  exact Finset.prod_congr rfl (fun q hq => congrArg (J q) (loop_ignores q (he q hq) _ _ h))

/-- Exact removal of either endpoint leaf, for distinct, face-dependent factors. -/
theorem remove_leaf (C : WilsonFamily g) {m : Mask l} (S : Finset (Face l)) {p : Face l}
    (hp : p ∈ S) (hx : p ∈ seams m) (b : Bool) (he : ∀ q ∈ S.erase p, leg p b ∉ foot q)
    (F : Configuration g l → ℂ) (cf : Continuous F) (af : Away m F)
    (J : Face l → g.image → ℂ) (cj : ∀ q, Continuous (J q)) :
    (∫ U, F U * faces S J U ∂prior C l) =
      (∫ U, F U * faces (S.erase p) J U ∂prior C l) * ∫ z, J p z ∂C.haar := by
  have hi : Ignores (leg p b) F := fun U V h => af U V (fun e hcut =>
    h e (fun heq => leg_cut hx b (heq ▸ hcut)))
  have h := leaf_integral C hx b (fun U => F U * faces (S.erase p) J U) (cf.mul (faces_cont _ cj))
    (fun U V ha => congrArg₂ (·*·) (hi U V ha) (faces_ignores _ J _ he U V ha)) (J p) (cj p)
  convert h using 1
  apply integral_congr_ae
  filter_upwards with U
  unfold faces
  calc
    _ = F U * ((∏ q ∈ S.erase p, J q (loopAt q U)) * J p (loopAt p U)) :=
      congrArg (F U * ·) (Finset.prod_erase_mul _ _ hp).symm
    _ = _ := (mul_assoc _ _ _).symm

def mean (C : WilsonFamily g) (J : Face l → g.image → ℂ) (p : Face l) := ∫ z, J p z ∂C.haar
def fluct (C : WilsonFamily g) (J : Face l → g.image → ℂ) (p : Face l) (z : g.image) := J p z - mean C J p

/-- A subset with an exposed link contributes precisely zero, at any coupling. -/
theorem centered_leaf_zero (C : WilsonFamily g) {m : Mask l} {S : Finset (Face l)}
    (hs : S ⊆ seams m) (hl : HasLeaf S) (F : Configuration g l → ℂ) (cf : Continuous F)
    (af : Away m F) (J : Face l → g.image → ℂ) (cj : ∀ p, Continuous (J p)) :
    (∫ U, F U * faces S (fluct C J) U ∂prior C l) = 0 := by
  obtain ⟨p,hp,b,he⟩ := hl
  let : IsProbabilityMeasure C.haar := C.probability
  let : CompactSpace g.image := compact_image g
  rw [remove_leaf C S hp (hs hp) b he F cf af (fluct C J) (fun q => (cj q).sub continuous_const)]
  simp [fluct,mean,integral_sub (compact_int _ (cj p)) (integrable_const _)]

open Classical in
def coreSum (C : WilsonFamily g) (S : Finset (Face l)) (F : Configuration g l → ℂ)
    (J : Face l → g.image → ℂ) : ℂ :=
  ∑ A ∈ S.powerset.filter (fun A => ¬ HasLeaf A),
    (∫ U, F U * faces A (fluct C J) U ∂prior C l) * ∏ q ∈ S \ A, mean C J q

/-- Exact finite expansion retaining only sets with no exposed link. -/
theorem expand_core (C : WilsonFamily g) {m : Mask l} (S : Finset (Face l)) (hs : S ⊆ seams m)
    (F : Configuration g l → ℂ) (cf : Continuous F) (af : Away m F)
    (J : Face l → g.image → ℂ) (cj : ∀ p, Continuous (J p)) :
    (∫ U, F U * faces S J U ∂prior C l) = coreSum C S F J := by
  classical
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  have cf' (q) : Continuous (fluct C J q) := (cj q).sub continuous_const
  have point (U : Configuration g l) : F U * faces S J U =
      ∑ A ∈ S.powerset, (F U * faces A (fluct C J) U) * ∏ q ∈ S \ A, mean C J q := by
    have h := Finset.prod_add (fun q => fluct C J q (loopAt q U)) (mean C J) S
    simp only [fluct,sub_add_cancel] at h
    unfold faces fluct
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
  simp_rw [point]
  have hI (A : Finset (Face l)) : Integrable (fun U => (F U * faces A (fluct C J) U) *
      ∏ q ∈ S \ A, mean C J q) (prior C l) := compact_int _ ((cf.mul (faces_cont A cf')).mul continuous_const)
  rw [integral_finsetSum S.powerset (fun A _ => hI A)]
  simp_rw [integral_mul_const]
  unfold coreSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A hA
  by_cases hl : HasLeaf A
  · rw [if_neg (not_not.mpr hl), centered_leaf_zero C ((Finset.mem_powerset.mp hA).trans hs) hl F cf af J cj, zero_mul]
  · rw [if_pos hl]

def bolt (β : ℝ) (_p : Face l) (u : g.image) : ℂ := Real.exp (-β * penalty u)
def bulkTest (β : ℝ) (m : Mask l) (F : Configuration g l → ℂ) (U : Configuration g l) : ℂ :=
  (Real.exp (bulk β m U) : ℂ) * F U

private theorem wilson_num (C : WilsonFamily g) (β : ℝ) (m : Mask l) (F : Configuration g l → ℂ)
    (cf : Continuous F) (af : Away m F) :
    num (prior C l) (bulk β m) (seam m) β F = coreSum C (seams m) (bulkTest β m F) (bolt β) := by
  have cb : Continuous (bulkTest β m F) := (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (bulk_cont β m))).mul cf
  have ab : Away m (bulkTest β m F) := by
    intro U V hh
    simp only [bulkTest,bulk,away_side m true U V hh,away_side m false U V hh,af U V hh]
  rw [← expand_core C (seams m) (Finset.Subset.refl _) _ cb ab (bolt β)
    (fun _ => Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul penalty_cont)))]
  unfold num
  apply integral_congr_ae
  filter_upwards with U
  have h : faces (seams m) (bolt β) U = (Real.exp (-β * seam m U) : ℂ) := by
    unfold faces bolt seam
    calc
      _ = ∏ q ∈ seams m, (Real.exp (-β * cost U q) : ℂ) := rfl
      _ = _ := by rw [Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
  rw [h]
  unfold bulkTest YangMillsResponse.weight
  rw [sub_eq_add_neg,← neg_mul,Real.exp_add,Complex.ofReal_mul]
  ring

/-- The original Wilson expectation is a ratio of two finite sums. In both,
every nonempty contributing subset has at least two incident plaquettes
at each temporal link it uses. -/
theorem wilson_core_ratio (C : WilsonFamily g) (β : ℝ) (m : Mask l) (F : Configuration g l → ℂ)
    (cf : Continuous F) (af : Away m F) :
    (∫ U, F U ∂wilsonLaw g l β C.haar) =
      coreSum C (seams m) (bulkTest β m F) (bolt β) / coreSum C (seams m) (bulkTest β m 1) (bolt β) := by
  rw [← physical_endpoint C β m F]
  unfold tilt avg
  rw [wilson_num C β m F cf af, wilson_num C β m 1 continuous_const (fun _ _ _ => rfl)]

end
end YangMillsLeaf
