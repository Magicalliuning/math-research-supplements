import YangMillsCycleFourier
import YangMillsCycleWord
namespace YangMillsCycle
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsReplica YangMillsPlaquette YangMillsCut YangMillsResponse
open MeasureTheory Filter Set
open scoped Topology BigOperators
noncomputable section
universe u
variable {g : GaugeGroup} {l : ℕ+}

abbrev Step (l : ℕ+) := Edge l × Bool
def path (t : List (Step l)) (U : Configuration g l) : g.image :=
  (t.map fun j => if j.2 then U j.1 else (U j.1)⁻¹).prod

theorem path_cont (t : List (Step l)) : Continuous (path (g := g) t) := by
  induction t with
  | nil => exact continuous_const
  | cons j t ih =>
    change Continuous (fun U => (if j.2 then U j.1 else (U j.1)⁻¹) * path t U)
    cases b : j.2
    · exact (continuous_apply _).inv.mul ih
    · exact (continuous_apply _).mul ih

private theorem exterior_path (s : List (Edge l)) (t : List (Step l))
    (ht : ∀ j ∈ t, j.1 ∉ s) (U Z : Configuration g l) : path t (put s U Z) = path t U := by
  unfold path
  congr 1
  apply List.map_congr_left
  intro j hj
  simp [put,ht j hj]

/-- Start with a sampled oriented link, then follow a segment of unsampled links
in either orientation, and repeat in the specified path order. -/
def pathProduct (s : List (Edge l)) (tails : Edge l → List (Step l)) (U : Configuration g l) : g.image :=
  (s.map fun e => U e * path (tails e) U).prod

private theorem pathProduct_cont (s : List (Edge l)) (tails : Edge l → List (Step l)) :
    Continuous (pathProduct (g := g) s tails) := by
  induction s with
  | nil => exact continuous_const
  | cons e es ih => exact ((continuous_apply e).mul (path_cont (tails e))).mul ih

private theorem absolute_rows (C : WilsonFamily g) (s : List (Edge l)) (β : ℝ)
    (F : Configuration g l → ℝ) (cf : Continuous F) (b : ℝ)
    (h : ∀ U : Configuration g l, |∫ Z, raw β (put s U Z)*F (put s U Z) ∂prior C l| ≤
      b * ∫ Z, raw β (put s U Z) ∂prior C l) : |∫ U, F U ∂wilsonLaw g l β C.haar| ≤ b := by
  apply abs_le.mpr
  constructor
  · have hh := wilson_of_block_rows C s β (fun U => -F U) cf.neg b (fun U => by
      simp_rw [mul_neg,integral_neg]
      linarith [(abs_le.mp (h U)).1])
    rw [integral_neg] at hh
    linarith
  · exact wilson_of_block_rows C s β F cf b (fun U => (abs_le.mp (h U)).2)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem frozen_word (s : List (Edge l)) (tails : Edge l → List (Step l))
    (ht : ∀ e ∈ s, ∀ j ∈ tails e, j.1 ∉ s) (ρ : g.image →* E →L[ℝ] E) (U Z : Configuration g l) :
    ρ (pathProduct s tails (put s U Z)) =
      word s (fun e z => ρ z * ρ (path (tails e) U)) Z := by
  unfold pathProduct word
  rw [map_list_prod]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply,map_mul,exterior_path s _ (ht e he) U Z]
  rw [show put s U Z e = Z e by simp [put,he]]

private theorem path_at_rate (C : WilsonFamily g) (β a M : ℝ) (s : List (Edge l))
    (hs : s.Pairwise separated) (tails : Edge l → List (Step l))
    (ht : ∀ e ∈ s, ∀ j ∈ tails e, j.1 ∉ s) (ρ : g.image →* E →L[ℝ] E)
    (cρ : Continuous ρ) (nρ : ∀ z v, ‖ρ z v‖ = ‖v‖)
    (L : Configuration g l → (E →L[ℝ] E) →L[ℝ] ℝ) (cL : Continuous L)
    (frozen : ∀ U Z, L (put s U Z) = L U) (hL : ∀ U, ‖L U‖ ≤ 1)
    (step : ∀ U : Configuration g l, ∀ e ∈ s, ‖linkOperator C U e β ρ‖ ≤ Real.exp (-M*a)) :
    |∫ U, L U (ρ (pathProduct s tails U)) ∂wilsonLaw g l β C.haar| ≤ Real.exp (-M*(s.length*a)) := by
  let : CompactSpace g.image := compact_image g
  let : IsProbabilityMeasure C.haar := C.probability
  have un (z : g.image) : ‖ρ z‖ ≤ 1 := (ρ z).opNorm_le_bound zero_le_one fun v => by simp [nρ]
  apply absolute_rows C s β _ (cL.clm_apply (cρ.comp (pathProduct_cont s tails)))
  intro U
  let A (e : Edge l) (z : g.image) := ρ z * ρ (path (tails e) U)
  have cA (e) : Continuous (A e) := cρ.mul continuous_const
  let mean (e : Edge l) := ∫ z, conditional C U e β z • A e z ∂C.haar
  have hm (e : Edge l) : mean e = linkOperator C U e β ρ * ρ (path (tails e) U) := by
    unfold mean linkOperator A
    simp_rw [← smul_mul_assoc]
    exact integral_mul_const_of_integrable (compact_int _ ((conditional_cont C U e β).smul cρ))
  have hb (e) (he : e ∈ s) : ‖mean e‖ ≤ Real.exp (-M*a) := by
    rw [hm]
    exact (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_left (un _) (norm_nonneg _)).trans
      (by simpa using step U e he))
  have prodBd (t : List (Edge l)) (hh : ∀ j ∈ t, j ∈ s) :
      ‖(t.map mean).prod‖ ≤ Real.exp (-M*a)^t.length := by
    induction t with
    | nil =>
      simp only [List.map_nil,List.prod_nil,List.length_nil,pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp)
    | cons e es ih =>
      rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
      exact (norm_mul_le ..).trans (mul_le_mul (hb _ (hh e (by simp)))
        (ih (fun j hj => hh j (by simp [hj]))) (norm_nonneg _) (Real.exp_pos _).le)
  let Zs := ∫ Z, raw β (put s U Z) ∂prior C l
  let matrix := (s.map mean).prod
  have hz : 0 ≤ Zs := integral_nonneg fun _ => (Real.exp_pos _).le
  have hh := row_word C β U s hs A cA
  have ci : Integrable (fun Z => raw β (put s U Z) • word s A Z) (prior C l) := by
    have cm : Continuous (put s U) := by
      apply continuous_pi
      intro j
      by_cases hj : j ∈ s <;> simp [put,hj] <;> fun_prop
    have cr : Continuous (raw (g := g) (l := l) β) := Real.continuous_exp.comp (continuous_const.mul energy_cont)
    exact compact_int _ ((cr.comp cm).smul (word_cont s A cA))
  have eqRow : (∫ Z, raw β (put s U Z)*L (put s U Z) (ρ (pathProduct s tails (put s U Z))) ∂prior C l) = Zs * L U matrix := by
    calc
      _ = ∫ Z, L U (raw β (put s U Z) • word s A Z) ∂prior C l := integral_congr_ae (Eventually.of_forall fun Z => by
        dsimp only
        rw [frozen U Z,frozen_word s tails ht ρ U Z,map_smul,smul_eq_mul])
      _ = L U (∫ Z, raw β (put s U Z) • word s A Z ∂prior C l) := (L U).integral_comp_comm ci
      _ = _ := by rw [hh,map_smul,smul_eq_mul]
  simp only [Function.comp_apply]
  rw [eqRow,abs_mul,abs_of_nonneg hz,mul_comm Zs]
  apply mul_le_mul_of_nonneg_right _ hz
  have bound := ((L U).le_opNorm matrix).trans (mul_le_of_le_one_left (norm_nonneg _) (hL U))
  rw [Real.norm_eq_abs] at bound
  have hExp : Real.exp (-M*a)^s.length = Real.exp (-M*(s.length*a)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  exact bound.trans ((prodBd s (fun _ h => h)).trans_eq hExp)

/-- The exterior operator functional can depend on every unsampled link. -/
theorem running_exterior_path (C : WilsonFamily g) (W : WilsonRegularity C) (M : ℝ) (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop, ∀ p (l : ℕ+) (s : List (Edge l)), s.Pairwise separated →
    ∀ tails : Edge l → List (Step l), (∀ e ∈ s, ∀ j ∈ tails e, j.1 ∉ s) →
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (ρ : g.image →* E →L[ℝ] E), Continuous ρ → (∀ z v, ‖ρ z v‖ = ‖v‖) → NoComponentFixed ρ →
    ∀ L : Configuration g l → (E →L[ℝ] E) →L[ℝ] ℝ, Continuous L →
    (∀ U Z, L (put s U Z) = L U) → (∀ U, ‖L U‖ ≤ 1) →
    |∫ U, L U (ρ (pathProduct s tails U)) ∂wilsonLaw g l (C.beta N p) C.haar| ≤
        Real.exp (-M*(s.length*C.mesh N)) := by
  filter_upwards [running_link_operator.{u} C W M hM] with N hn
  intro p l s hs tails ht E _ _ _ ρ cρ nρ nf L cL frozen hL
  exact path_at_rate C _ _ _ s hs tails ht ρ cρ nρ L cL frozen hL (fun U e _ => hn p l U e E ρ cρ nρ nf)

/-- Full Wilson expectation, including all exterior links, of an ordered path with
separated singly traversed links. Every physical rate works at sufficiently fine mesh. -/
theorem running_path (C : WilsonFamily g) (W : WilsonRegularity C) (M : ℝ) (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop, ∀ p (l : ℕ+) (s : List (Edge l)), s.Pairwise separated →
    ∀ tails : Edge l → List (Step l), (∀ e ∈ s, ∀ j ∈ tails e, j.1 ∉ s) →
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (ρ : g.image →* E →L[ℝ] E), Continuous ρ → (∀ z v, ‖ρ z v‖ = ‖v‖) → NoComponentFixed ρ →
    ∀ L : (E →L[ℝ] E) →L[ℝ] ℝ, ‖L‖ ≤ 1 →
    |∫ U, L (ρ (pathProduct s tails U)) ∂wilsonLaw g l (C.beta N p) C.haar| ≤
        Real.exp (-M*(s.length*C.mesh N)) := by
  filter_upwards [running_exterior_path.{u} C W M hM] with N hn
  intro p l s hs tails ht E _ _ _ ρ cρ nρ nf L hL
  exact hn p l s hs tails ht E ρ cρ nρ nf (fun _ => L) continuous_const (fun _ _ => rfl) (fun _ => hL)

end
end YangMillsCycle
