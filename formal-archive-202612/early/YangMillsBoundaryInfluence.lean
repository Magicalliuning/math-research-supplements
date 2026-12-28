import YangMillsBoundaryHarnack

/-! Exact two-edge response of the effective Wilson boundary weight. The
two score insertions share the same temporal links and the same future slice. -/
namespace YangMillsBoundaryInfluence
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer YangMillsBoundaryHarnack MeasureTheory
open scoped BigOperators
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def cost (u : g.image) (V : Slice g l) (τ : Temporal g l) (e : SpatialEdge l) : ℝ :=
  1 - (u * (τ (e.1 + Pi.single e.2 1) * ((V e)⁻¹ * (τ e.1)⁻¹))).val.val.trace.re /
    ((g.n+1:ℕ):ℝ)

def score (β : ℝ) (U : Slice g l) (e : SpatialEdge l) (u : g.image)
    (V : Slice g l) (τ : Temporal g l) : ℝ :=
  Real.exp (-β * (cost u V τ e - cost (U e) V τ e))

def expectation (C : WilsonFamily g) (β : ℝ) (J : Slice g l → ℝ) (U : Slice g l)
    (F : Slice g l → Temporal g l → ℝ) : ℝ :=
  (∫ V, (∫ τ, Real.exp (-β * temporalEnergy U V τ) * F V τ ∂timeHaar C l) * J V
    ∂boundaryHaar C l) / future C β J U

private theorem change_one (U V : Slice g l) (τ : Temporal g l) (e : SpatialEdge l) (u : g.image) :
    temporalEnergy (Function.update U e u) V τ =
      temporalEnergy U V τ + (cost u V τ e - cost (U e) V τ e) := by
  change (∑ j, cost (Function.update U e u j) V τ j) =
    (∑ j, cost (U j) V τ j) + _
  have hd : (∑ j, (cost (Function.update U e u j) V τ j - cost (U j) V τ j)) =
      cost u V τ e - cost (U e) V τ e := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro j _ he
      rw [Function.update_of_ne he,sub_self]
    · simp
  rw [Finset.sum_sub_distrib] at hd
  linarith

private theorem insert_score (β : ℝ) (U V : Slice g l) (τ : Temporal g l)
    (e : SpatialEdge l) (u : g.image) :
    Real.exp (-β * temporalEnergy U V τ) * score β U e u V τ =
      Real.exp (-β * temporalEnergy (Function.update U e u) V τ) := by
  unfold score
  rw [← Real.exp_add, change_one, mul_add]

theorem single_response (C : WilsonFamily g) (β : ℝ) (J : Slice g l → ℝ)
    (U : Slice g l) (e : SpatialEdge l) (u : g.image) :
    expectation C β J U (score β U e u) =
      future C β J (Function.update U e u) / future C β J U := by
  unfold expectation
  simp_rw [insert_score]
  rfl

theorem double_response (C : WilsonFamily g) (β : ℝ) (J : Slice g l → ℝ)
    (U : Slice g l) {e j : SpatialEdge l} (hne : j ≠ e) (u v : g.image) :
    expectation C β J U (fun V τ => score β U e u V τ * score β U j v V τ) =
      future C β J (Function.update (Function.update U e u) j v) / future C β J U := by
  have hs (V : Slice g l) (τ : Temporal g l) :
      score β U j v V τ = score β (Function.update U e u) j v V τ := by
    simp [score,Function.update_of_ne hne]
  unfold expectation
  simp_rw [← mul_assoc, insert_score, hs, insert_score]
  rfl

def connected (C : WilsonFamily g) (β : ℝ) (J : Slice g l → ℝ)
    (U : Slice g l) (e j : SpatialEdge l) (u v : g.image) : ℝ :=
  expectation C β J U (fun V τ => score β U e u V τ * score β U j v V τ) -
    expectation C β J U (score β U e u) * expectation C β J U (score β U j v)

/-- Clearing the denominator avoids dividing by a small score expectation. -/
theorem connected_response (C : WilsonFamily g) (β : ℝ) (J : Slice g l → ℝ)
    (U : Slice g l) {e j : SpatialEdge l} (hne : j ≠ e) (u v : g.image)
    (hz : future C β J U ≠ 0) :
    future C β J U ^ 2 * connected C β J U e j u v =
      future C β J U * future C β J (Function.update (Function.update U e u) j v) -
      future C β J (Function.update U e u) * future C β J (Function.update U j v) := by
  unfold connected
  rw [double_response C β J U hne, single_response, single_response]
  field_simp

/-- The unweighted kinetic slab has zero two-edge connected response at every
coupling, even for distinct input links that share a temporal endpoint. -/
theorem kinetic_connected_zero (C : WilsonFamily g) {β : ℝ} (hb : 0 ≤ β) (U : Slice g l)
    {e j : SpatialEdge l} (hne : j ≠ e) (u v : g.image) :
    connected C β (fun _ => 1) U e j u v = 0 := by
  let z := (∫ x, incrementWeight β x ∂C.haar) ^ Fintype.card (SpatialEdge l)
  have row (W : Slice g l) : future C β (fun _ => 1) W = z := by
    simpa [future,z] using slab_row_mass C hb W
  unfold connected
  rw [double_response C β _ U hne, single_response, single_response]
  simp_rw [row]
  by_cases hz : z = 0 <;> simp [hz]

/-- For an eigenfunction the two-edge variation of its reduced value is
exactly the connected insertion of the two local scores in its tilted slab. -/
theorem ground_connected (C : WilsonFamily g) (β rho : ℝ) (ψ : Slice g l → ℝ)
    (U : Slice g l) {e j : SpatialEdge l} (hne : j ≠ e) (u v : g.image)
    (he : ∀ W, future C β (fun V => halfWeight β V * ψ V) W =
      rho * (ψ W / halfWeight β W))
    (hz : future C β (fun V => halfWeight β V * ψ V) U ≠ 0) (hr : rho ≠ 0) :
    let r := fun W => ψ W / halfWeight β W
    r U ^ 2 * connected C β (fun V => halfWeight β V * ψ V) U e j u v =
      r U * r (Function.update (Function.update U e u) j v) -
        r (Function.update U e u) * r (Function.update U j v) := by
  dsimp only
  have h := connected_response C β (fun V => halfWeight β V * ψ V) U hne u v hz
  simp_rw [he] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  linear_combination h

end
end YangMillsBoundaryInfluence
