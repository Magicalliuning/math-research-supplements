import YangMillsHaarProbe
import YangMillsWilsonTransfer

/-! Spatial half-weights of the original finite Wilson transfer kernel.
A uniform noncommuting connection contributes the same positive plaquette
cost in every 0-1 plane, for every positive spatial period. -/
namespace YangMillsSpatialOscillation

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonLink YangMillsWilsonSlab YangMillsWilsonTransfer YangMillsPlaquette
open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section
variable {g : GaugeGroup}

/-- Differentiate a commuting one-parameter subgroup at the identity. -/
private theorem commute_tangent {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (X Y : A) (h : ∀ t : ℝ, NormedSpace.exp (t • X) * Y = Y * NormedSpace.exp (t • X)) :
    X * Y = Y * X := by
  have d : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const X (0:ℝ)
  have dl := d.mul_const Y
  have dr := d.const_mul Y
  have hf : (fun t : ℝ => NormedSpace.exp (t • X) * Y) =
      (fun t : ℝ => Y * NormedSpace.exp (t • X)) := funext h
  rw [hf] at dl
  exact dl.unique dr

set_option backward.isDefEq.respectTransparency false in
/-- Nonabelian simplicity of the Lie algebra forces noncommuting actual group elements. -/
theorem simple_noncommuting (hg : g.IsSimple) :
    ∃ a b : g.image, a*b ≠ b*a := by
  by_contra! hab
  obtain ⟨X,hX,Y,hY,hXY⟩ := hg.1
  have he (s t : ℝ) : NormedSpace.exp (s • X) * NormedSpace.exp (t • Y) =
      NormedSpace.exp (t • Y) * NormedSpace.exp (s • X) := by
    obtain ⟨a,ha⟩ := (g.generates X).mp hX s
    obtain ⟨b,hb⟩ := (g.generates Y).mp hY t
    rw [← ha, ← hb]
    exact congrArg (fun z : g.image => z.val.val) (hab a b)
  have h (t : ℝ) : X * NormedSpace.exp (t • Y) = NormedSpace.exp (t • Y) * X :=
    commute_tangent X _ (fun s => he s t)
  exact hXY (sub_eq_zero.mpr (commute_tangent Y X (fun t => (h t).symm)).symm)

def linkValue (a b : g.image) (i : SpaceAxis) := if i=0 then a else if i=1 then b else 1

def curved (a b : g.image) (l : ℕ+) : Slice g l := fun e => linkValue a b e.2

/-- Exact spatial action on this translation-invariant slice. -/
theorem curved_energy (a b : g.image) (l : ℕ+) :
    spatialEnergy (curved a b l) = (l.val : ℝ)^3 * penalty (a * (b * (a⁻¹ * b⁻¹))) := by
  classical
  let W := a * (b * (a⁻¹ * b⁻¹))
  have slice_sum (x : SpatialSite l) :
      (∑ p : SpatialDirections, penalty (spatialFace (curved a b l) x p.1.1 p.1.2)) = penalty W := by
    let target : SpatialDirections := ⟨(0,1),by decide⟩
    rw [Finset.sum_eq_single target]
    · rfl
    · rintro ⟨⟨i,j⟩,hij⟩ _ hn
      fin_cases i <;> fin_cases j <;>
        first | exfalso; revert hij; decide | exact False.elim (hn rfl) |
          simp [curved,spatialFace,linkValue,penalty_one]
    · simp
  unfold spatialEnergy
  change (∑ p : SpatialSite l × SpatialDirections, penalty (spatialFace (curved a b l) p.1 p.2.1.1 p.2.1.2)) = _
  rw [Fintype.sum_prod_type]
  simp_rw [slice_sum]
  simp [SpatialSite, SpaceAxis, ZMod.card, W]

/-- In every simple gauge group the true endpoint multiplier attains one and
also a value exponentially small in the spatial number of sites. -/
theorem simple_halfWeight_oscillation (hg : g.IsSimple) :
    ∃ c : ℝ, 0 < c ∧ ∀ l : ℕ+, ∃ U V : Slice g l, ∀ β : ℝ,
      halfWeight β U = 1 ∧ halfWeight β V = Real.exp (-(c*β*(l.val:ℝ)^3)) := by
  obtain ⟨a,b,hab⟩ := simple_noncommuting hg
  let w := a * (b * (a⁻¹ * b⁻¹))
  have hw : w ≠ 1 := by
    intro h
    have eq := congrArg (fun z : g.image => z * (b*a)) h
    apply hab
    simpa [w,mul_assoc] using eq
  refine ⟨penalty w/2, by have hp := penalty_pos w hw; positivity, fun l =>
    ⟨flatCut l 0 1, curved a b l, fun β => ⟨flatCut_halfWeight β 0 1, ?_⟩⟩⟩
  rw [halfWeight, curved_energy]
  congr 1
  dsimp only [w]
  ring

end
end YangMillsSpatialOscillation
#print axioms YangMillsSpatialOscillation.simple_noncommuting
#print axioms YangMillsSpatialOscillation.curved_energy
#print axioms YangMillsSpatialOscillation.simple_halfWeight_oscillation
