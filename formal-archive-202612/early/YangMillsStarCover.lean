import YangMillsGibbs

namespace YangMillsStarCover
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsPlaquette YangMillsReplica MeasureTheory Set
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {l : ℕ+} {g : GaugeGroup}

abbrev Parity := Axis → ZMod 2

/-- The matched direction at each vertex of the four-dimensional parity cube. -/
def color (x : Parity) : Axis :=
  match (x 0).val + 2*(x 1).val + 4*(x 2).val + 8*(x 3).val with
  | 0 | 7 | 8 | 15 => 3
  | 1 | 5 | 10 | 14 => 2
  | 4 | 6 | 9 | 11 => 1
  | _ => 0

def slots {n : ℕ} (x : Axis → ZMod n) (i j : Axis) : Fin 4 → (Axis → ZMod n) × Axis :=
  ![(x,i),(x+Pi.single i 1,j),(x+Pi.single j 1,i),(x,j)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem parity_cover : ∀ (x : Parity) (i j : Axis), i < j →
    ∃! k : Fin 4, (slots x i j k).2 = color (slots x i j k).1 := by
  unfold ExistsUnique
  decide

set_option maxRecDepth 8000 in
theorem straight : ∀ (x : Parity) (i : Axis), color (x+Pi.single i 1) = i ↔ color x = i := by decide

def parity (hl : 2 ∣ l.val) (x : Site l) : Parity := fun k => ZMod.castHom hl (ZMod 2) (x k)
def chosen (hl : 2 ∣ l.val) (e : Edge l) := e.2 = color (parity hl e.1)

theorem parity_step (hl : 2 ∣ l.val) (x : Site l) (i : Axis) :
    parity hl (x + Pi.single i 1) = parity hl x + Pi.single i 1 := by
  funext k
  by_cases h : k = i
  · subst k
    simp only [parity, Pi.add_apply, Pi.single_eq_same, map_add, map_one]
  · simp [parity,Pi.single_eq_of_ne h]

def boundary (p : Face l) := slots p.1 p.2.val.1 p.2.val.2

theorem unique_pivot (hl : 2 ∣ l.val) (p : Face l) :
    ∃! k, chosen hl (boundary p k) := by
  have equiv (k : Fin 4) : chosen hl (boundary p k) ↔
      (slots (parity hl p.1) p.2.val.1 p.2.val.2 k).2 =
        color (slots (parity hl p.1) p.2.val.1 p.2.val.2 k).1 := by
    fin_cases k <;> simp [chosen,boundary,slots,parity_step]
  simpa only [equiv] using parity_cover (parity hl p.1) _ _ p.2.property

abbrev Pivot (hl : 2 ∣ l.val) := {e : Edge l // chosen hl e}

instance pivotDecidable (hl : 2 ∣ l.val) : DecidablePred (chosen hl) :=
  fun e => inferInstanceAs (Decidable (e.2 = color (parity hl e.1)))

def owner (hl : 2 ∣ l.val) (p : Face l) : Pivot hl :=
  ⟨boundary p (Classical.choose (unique_pivot hl p)), (Classical.choose_spec (unique_pivot hl p)).1⟩

theorem chosen_boundary (hl : 2 ∣ l.val) (p : Face l) (k : Fin 4) (hk : chosen hl (boundary p k)) :
    boundary p k = (owner hl p).val :=
  congrArg (boundary p) ((Classical.choose_spec (unique_pivot hl p)).2 k hk)

def fill (hl : 2 ∣ l.val) (U : Configuration g l) (z : Pivot hl → g.image) (e : Edge l) : g.image := by
  classical
  exact if h : chosen hl e then z ⟨e,h⟩ else U e

theorem cost_fill (hl : 2 ∣ l.val) (U : Configuration g l) (z : Pivot hl → g.image) (p : Face l) :
    cost (fill hl U z) p = cost (Function.update U (owner hl p).val (z (owner hl p))) p := by
  classical
  have eqn (k : Fin 4) : fill hl U z (boundary p k) =
      Function.update U (owner hl p).val (z (owner hl p)) (boundary p k) := by
    by_cases h : chosen hl (boundary p k)
    · have he := chosen_boundary hl p k h
      rw [he]
      simp [fill,(owner hl p).property]
    · have he : boundary p k ≠ (owner hl p).val := fun he => h (he ▸ (owner hl p).property)
      simp [fill,h,Function.update_of_ne he]
  change penalty (fill hl U z (boundary p 0) * (fill hl U z (boundary p 1) *
    ((fill hl U z (boundary p 2))⁻¹*(fill hl U z (boundary p 3))⁻¹))) = _
  simp only [eqn]
  rfl

def localAction (hl : 2 ∣ l.val) (U : Configuration g l) (e : Pivot hl) (z : g.image) :=
  ∑ p : Face l, if owner hl p = e then cost (Function.update U e.val z) p else 0

/-- Every Wilson term belongs to exactly one star. The frozen configuration U
can be any extension of the retained links. -/
theorem action_split (hl : 2 ∣ l.val) (U : Configuration g l) (z : Pivot hl → g.image) :
    wilsonEnergy (fill hl U z) = ∑ e, localAction hl U e (z e) := by
  classical
  change (∑ p, cost (fill hl U z) p) = _
  simp_rw [cost_fill,localAction]
  rw [Finset.sum_comm]
  simp

theorem weight_split (hl : 2 ∣ l.val) (U : Configuration g l) (β : ℝ) (z : Pivot hl → g.image) :
    raw β (fill hl U z) = ∏ e, Real.exp (-β*localAction hl U e (z e)) := by
  unfold raw
  rw [action_split,Finset.mul_sum,Real.exp_sum]

/-- Integrating out one quarter of the edges yields exactly the product of the
one-pivot partitions with no untouched plaquette factors. -/
theorem marginal_weight (hl : 2 ∣ l.val) (C : WilsonFamily g) (U : Configuration g l) (β : ℝ) :
    (∫ z, raw β (fill hl U z) ∂Measure.pi (fun _ : Pivot hl => C.haar)) =
      ∏ e, ∫ u, Real.exp (-β*localAction hl U e u) ∂C.haar := by
  let : IsProbabilityMeasure C.haar := C.probability
  simp_rw [weight_split]
  exact integral_fintype_prod_eq_prod (μ := fun _ : Pivot hl => C.haar) (fun e u => Real.exp (-β*localAction hl U e u))

/-- Frozen exterior with a separate source factor on each integrated link. -/
theorem marginal_product_source (hl : 2 ∣ l.val) (C : WilsonFamily g)
    (U : Configuration g l) (β : ℝ) (f : Pivot hl → g.image → ℝ) :
    (∫ z, raw β (fill hl U z) * ∏ e, f e (z e) ∂Measure.pi (fun _ : Pivot hl => C.haar)) =
      ∏ e, ∫ u, Real.exp (-β*localAction hl U e u) * f e u ∂C.haar := by
  let : IsProbabilityMeasure C.haar := C.probability
  simp_rw [weight_split, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (μ := fun _ : Pivot hl => C.haar) (fun e u => Real.exp (-β*localAction hl U e u) * f e u)

end
end YangMillsStarCover
