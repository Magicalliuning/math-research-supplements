import YangMillsCycleBlock
import YangMillsCycleConditional
namespace YangMillsCycle
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsWilsonConditional YangMillsLinkDensity YangMillsReplica YangMillsPlaquette YangMillsCut YangMillsResponse
open MeasureTheory Filter Set
open scoped Topology BigOperators
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

def word (s : List (Edge l)) (A : Edge l → g.image → B) (Z : Configuration g l) := (s.map fun e => A e (Z e)).prod

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
theorem word_cont (s : List (Edge l)) (A : Edge l → g.image → B) (cA : ∀ e, Continuous (A e)) :
    Continuous (word s A) := by
  induction s with
  | nil => exact continuous_const
  | cons e es ih => exact ((cA e).comp (continuous_apply e)).mul ih

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
private theorem word_same (s : List (Edge l)) (A : Edge l → g.image → B) {U Z : Configuration g l}
    (h : ∀ j ∈ s, Z j = U j) : word s A Z = word s A U := by
  unfold word
  congr 1
  exact List.map_congr_left (fun e he => congrArg (A e) (h e he))

theorem prior_word (C : WilsonFamily g) (s : List (Edge l)) (hn : s.Nodup) (A : Edge l → g.image → B)
    (cA : ∀ e, Continuous (A e)) :
    (∫ Z, word s A Z ∂prior C l) = (s.map fun e => ∫ z, A e z ∂C.haar).prod := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : CompactSpace g.image := compact_image g
  induction s with
  | nil => simp [word]
  | cons e es ih =>
    obtain ⟨he,ht⟩ := List.nodup_cons.mp hn
    have sub (U Z : Configuration g l) : word (e::es) A (put [e] U Z) = A e (Z e)*word es A U := by
      change A e (put [e] U Z e)*word es A (put [e] U Z) = _
      rw [show put [e] U Z e = Z e by simp [put], word_same es A (U := U) (Z := put [e] U Z) (fun j hj => by
        have hne : j ≠ e := fun eq => he (eq ▸ hj)
        simp [put,hne])]
    have intAe : Integrable (fun z : Configuration g l => A e (z e)) (prior C l) := compact_int _ ((cA e).comp (continuous_apply e))
    have evalAe : (∫ z : Configuration g l, A e (z e) ∂prior C l) = ∫ h, A e h ∂C.haar :=
      integral_comp_eval (μ := fun _ : Edge l => C.haar) (compact_int _ (cA e)).aestronglyMeasurable
    rw [← prior_resample C [e] (word (e::es) A) (word_cont _ _ cA)]
    simp_rw [sub,integral_mul_const_of_integrable intAe,evalAe]
    rw [integral_const_mul_of_integrable (compact_int _ (word_cont es A cA)),ih ht]
    rfl

omit [CompleteSpace B] in
private theorem scalar_word (s : List (Edge l)) (b : Edge l → ℝ) (A : Edge l → B) :
    (s.map fun e => b e • A e).prod = (s.map b).prod • (s.map A).prod := by
  induction s with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.prod_cons,ih,smul_mul_assoc,mul_smul_comm,mul_smul]
    exact smul_comm ..

private def factorMass (C : WilsonFamily g) (β : ℝ) (U : Configuration g l) (e : Edge l) :=
  ∫ z, rawFactor β U e z ∂C.haar

private theorem cFactor (β : ℝ) (U : Configuration g l) (e : Edge l) : Continuous (rawFactor β U e) :=
  Real.continuous_exp.comp (continuous_const.mul ((continuous_actionOnLink U e).sub continuous_const))

private theorem factorMass_pos (C : WilsonFamily g) (β : ℝ) (U : Configuration g l) (e : Edge l) :
    0 < factorMass C β U e := by
  let : IsProbabilityMeasure C.haar := C.probability
  let : CompactSpace g.image := compact_image g
  exact integral_exp_pos (compact_int _ (cFactor β U e))

omit [CompleteSpace B] in
private theorem factor_mean (C : WilsonFamily g) (β : ℝ) (U : Configuration g l) (e : Edge l)
    (A : g.image → B) :
    (∫ z, rawFactor β U e z • A z ∂C.haar) = factorMass C β U e • ∫ z, conditional C U e β z • A z ∂C.haar := by
  have h (z : g.image) : rawFactor β U e z = factorMass C β U e * conditional C U e β z := by
    have hh := rawFactor_density C β U e z
    change rawFactor β U e z / factorMass C β U e = conditional C U e β z at hh
    rw [mul_comm]
    exact (div_eq_iff (factorMass_pos C β U e).ne').mp hh
  rw [← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    change rawFactor β U e z • A z = factorMass C β U e • conditional C U e β z • A z
    rw [h z, mul_smul])

private theorem nodup_of_separated {s : List (Edge l)} (hs : s.Pairwise separated) : s.Nodup :=
  hs.imp fun h => h.1

private theorem block_mass (C : WilsonFamily g) (β : ℝ) (U : Configuration g l) (s : List (Edge l)) (hs : s.Pairwise separated) :
    (∫ Z, raw β (put s U Z) ∂prior C l) = raw β U * (s.map (factorMass C β U)).prod := by
  simp_rw [block_weight s hs]
  rw [integral_const_mul]
  exact congrArg (raw β U * ·) (prior_word C s (nodup_of_separated hs) (rawFactor β U) (cFactor β U))

/-- The exact conditional expectation of an ordered word in singly used,
plaquette-separated edges is the ordered product of its conditional means. -/
theorem row_word (C : WilsonFamily g) (β : ℝ) (U : Configuration g l) (s : List (Edge l))
    (hs : s.Pairwise separated) (A : Edge l → g.image → B) (cA : ∀ e, Continuous (A e)) :
    (∫ Z, raw β (put s U Z) • word s A Z ∂prior C l) =
      (∫ Z, raw β (put s U Z) ∂prior C l) • (s.map fun e => ∫ z, conditional C U e β z • A e z ∂C.haar).prod := by
  let T (e : Edge l) (z : g.image) := rawFactor β U e z • A e z
  have ct (e) : Continuous (T e) := (cFactor β U e).smul (cA e)
  have h (Z : Configuration g l) : raw β (put s U Z) • word s A Z = raw β U • word s T Z := by
    rw [block_weight s hs,mul_smul]
    exact congrArg (raw β U • ·) (scalar_word s (fun e => rawFactor β U e (Z e)) (fun e => A e (Z e))).symm
  simp_rw [h]
  rw [integral_smul,prior_word C s (nodup_of_separated hs) T ct,block_mass C β U s hs,mul_smul]
  congr 1
  change (s.map fun e => ∫ z, rawFactor β U e z • A e z ∂C.haar).prod = _
  simp_rw [factor_mean C β U]
  exact scalar_word .. 

end
end YangMillsCycle
