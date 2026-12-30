import YangMillsCycleWord
import YangMillsHaarPacking

namespace YangMillsWilsonPeeling
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsCycle YangMillsReplica YangMillsWilsonLink YangMillsPlaquette YangMillsCut YangMillsResponse
open MeasureTheory Set Filter
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

private theorem put_single (e : Edge l) (U Z : Configuration g l) :
    put [e] U Z = Function.update U e (Z e) := by
  funext j
  by_cases h : j=e <;> simp [put,h]

private theorem update_cont (U : Configuration g l) (e : Edge l) :
    Continuous (Function.update U e) := by
  apply continuous_pi
  intro k
  by_cases h : k=e
  · subst k; simp only [Function.update_self]; exact continuous_id
  · simpa only [Function.update_of_ne h] using (continuous_const : Continuous (fun _ : g.image => U k))

/-- A bound on every exact conditional expectation transfers to the full law. -/
theorem transfer (C : WilsonFamily g) (β : ℝ) (e : Edge l) (F : Configuration g l → ℝ)
    (cF : Continuous F) (b : ℝ) (row : ∀ U, (∫ z, conditional C U e β z *
      F (Function.update U e z) ∂C.haar) ≤ b) :
    (∫ U, F U ∂wilsonLaw g l β C.haar) ≤ b := by
  apply wilson_of_block_rows C [e] β F cF b
  intro U
  let A := fun (_ : Edge l) z => F (Function.update U e z)
  have h := row_word C β U [e] (by simp) A (fun _ => cF.comp (update_cont U e))
  simp only [word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,smul_eq_mul,A] at h
  simp only [put_single] at *
  rw [h,mul_comm b]
  exact mul_le_mul_of_nonneg_left (row U) (integral_nonneg fun _ => (Real.exp_pos _).le)

/-- Peel a face factor while retaining the other, nonnegative factors that
do not inspect its distinguished link. No stochastic independence is assumed. -/
theorem peel (C : WilsonFamily g) {β : ℝ} (hb : 0 ≤ β) (e : Edge l)
    (W F : Configuration g l → ℝ) (cw : Continuous W) (cf : Continuous F)
    (nw : ∀ U, 0 ≤ W U) (frozen : ∀ U z, W (Function.update U e z) = W U)
    (q : ℝ) (row : ∀ U, (∫ z, conditional C U e β z * F (Function.update U e z) ∂C.haar) ≤ q) :
    (∫ U, W U * F U ∂wilsonLaw g l β C.haar) ≤ q*(∫ U, W U ∂wilsonLaw g l β C.haar) := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  let G := fun U => W U * F U - q*W U
  have cg : Continuous G := (cw.mul cf).sub (continuous_const.mul cw)
  have h := transfer C β e G cg 0 (fun U => by
    have eqn (z) : conditional C U e β z * G (Function.update U e z) =
      W U*(conditional C U e β z*F (Function.update U e z)) - (q*W U)*conditional C U e β z := by
      dsimp only [G]; rw [frozen]; ring
    simp_rw [eqn]
    have ri : Integrable (fun z => conditional C U e β z * F (Function.update U e z)) C.haar := compact_int C.haar ((conditional_cont C U e β).mul (cf.comp (update_cont U e)))
    have ci := compact_int C.haar (conditional_cont C U e β)
    rw [integral_sub (ri.const_mul _) (ci.const_mul _),integral_const_mul,integral_const_mul,conditional_one,mul_one]
    nlinarith [mul_le_mul_of_nonneg_left (row U) (nw U)])
  dsimp only [G] at h
  have wi : Integrable (fun U => W U*F U) (wilsonLaw g l β C.haar) := law_int C hb (cw.mul cf)
  rw [integral_sub wi ((law_int C hb cw).const_mul q),integral_const_mul] at h
  linarith

def faceProduct (ps : List (Face l)) (F : Face l → Configuration g l → ℝ) (U : Configuration g l) :=
  (ps.map (fun p => F p U)).prod

/-- Sequential frozen-link bounds multiply for face tests whose later faces
ignore each earlier pivot, even if the pivot conditional laws interact. -/
theorem product_estimate (C : WilsonFamily g) {β : ℝ} (hb : 0 ≤ β)
    (pivot : Face l → Edge l) (F : Face l → Configuration g l → ℝ)
    (cf : ∀ p, Continuous (F p)) (nn : ∀ p U, 0 ≤ F p U) {q : ℝ} (hq : 0 ≤ q)
    (row : ∀ p U, (∫ z, conditional C U (pivot p) β z *
      F p (Function.update U (pivot p) z) ∂C.haar) ≤ q)
    (ps : List (Face l)) (disj : ps.Pairwise (fun p a => ∀ U z, F a (Function.update U (pivot p) z) = F a U)) :
    (∫ U, faceProduct ps F U ∂wilsonLaw g l β C.haar) ≤ q^ps.length := by
  let : IsProbabilityMeasure (wilsonLaw g l β C.haar) := law_probability C hb
  have cont (s : List (Face l)) : Continuous (faceProduct s F) := by
    induction s with
    | nil => exact continuous_const
    | cons p s ih => exact (cf p).mul ih
  have pos (s : List (Face l)) (U) : 0 ≤ faceProduct s F U := by
    induction s with
    | nil => exact zero_le_one
    | cons p s ih => exact mul_nonneg (nn p U) ih
  induction ps with
  | nil => simp [faceProduct]
  | cons p ps ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp disj
    have fr (U) (z) : faceProduct ps F (Function.update U (pivot p) z) = faceProduct ps F U := by
      unfold faceProduct
      congr 1
      exact List.map_congr_left (fun j hj => head j hj U z)
    have b := peel C hb (pivot p) (faceProduct ps F) (F p) (cont ps) (cf p) (pos ps) fr q (row p)
    calc
      _ = ∫ U, faceProduct ps F U * F p U ∂_ := integral_congr_ae (Eventually.of_forall fun U => mul_comm ..)
      _ ≤ _ := b
      _ ≤ _ := by rw [List.length_cons,pow_succ']; exact mul_le_mul_of_nonneg_left (ih tail) hq

end
end YangMillsWilsonPeeling
