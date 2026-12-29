import CellLaw

/-! The two systems hold simultaneously at one witness, without taking a dimension limit. -/
noncomputable section
namespace Clone2
open Matrix
open scoped ComplexOrder MatrixOrder
variable {H : Type} [Fintype H] [DecidableEq H]

theorem fits_bound (T : Tests H) (ht : T.valid) (Z : Hubs H) (fit : Fits T Z)
    (t : ℝ) (h : ∀ X : Cell → Op H, ∀ U : Rotations H, energy X = 1 → score T X U ≤ t)
    (R : Cell → Op H) (hr : ∀ x, (R x).PosSemidef) :
    payoff R Z ≤ t * weight R := by
  let X := fun x => root (R x)
  have hx : marg X = R := funext fun x => root_gram (hr x)
  obtain ⟨U, hu⟩ := from_positive T R hr Z.sums
  have hb := homogeneous T t h X U
  rw [energy_eq, hx] at hb
  refine le_trans ?_ (hu.trans hb)
  have he (x) : solo (Z.single x) (R x) ≤ (T.joint x * R x * (T.joint x)ᴴ).trace.re := by
    have he' := solo_lower (T.joint x) (Z.single x) (root (R x)) (ht.1.herm x) (fit.single x)
    rw [root_gram (hr x), mass, conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (T.joint x), root_gram (hr x)] at he'
    exact he'
  have em (i) := forget_test (T.row i) (Z.sums.row i) (ht.2.1.herm i) (fit.row i)
    (fun j => R (i,j))
  have en (j) := forget_test (T.col j) (Z.sums.col j) (ht.2.2.herm j) (fit.col j)
    (fun i => R (i,j))
  simp only [payoff, value, jointScore, em, en]
  exact add_le_add (add_le_add (add_le_add (Finset.sum_le_sum fun x _ => he x) le_rfl) le_rfl) le_rfl

structure Coupled (R : Cell → Op H) (Z : Hubs H) : Prop where
  positive : ∀ x, (R x).PosSemidef
  normalized : weight R = 1
  orthogonal : Z.valid
  hubs : Equations R Z
  cells : CellEquations R Z (quadratic Z)

theorem improve_to_coupled (T : Tests H) (ht : T.valid)
    (X₀ : Cell → Op H) (U₀ : Rotations H) (h₀ : energy X₀ = 1)
    (hp : 0 < score T X₀ U₀) :
    ∃ (R : Cell → Op H) (Z : Hubs H), Coupled R Z ∧ Fits T Z ∧
      score T X₀ U₀ ≤ quadratic Z := by
  obtain ⟨X,U,hx,hm⟩ := max_square T X₀ h₀
  obtain ⟨Z,hz,fit,e,hq⟩ := critical_supported T ht X U
  have hi := (hm X₀ U₀ h₀).trans hq
  have hr (x) : (marg X x).PosSemidef := posSemidef_self_mul_conjTranspose _
  have hw : weight (marg X) = 1 := hx
  refine ⟨marg X,Z,⟨hr,hw,hz,e,?_⟩,fit,hi⟩
  refine simultaneous_cells _ _ hr (hp.trans_le hi) ?_ ?_
  · rw [hw, mul_one, payoff_eq e]
  · exact fits_bound T ht Z fit _ (fun Y V hy => (hm Y V hy).trans hq)

def coupledTest (H : Type) [Fintype H] [DecidableEq H] (t : ℝ) : Prop :=
  ∀ (R : Cell → Op H) (Z : Hubs H), Coupled R Z → quadratic Z ≤ t

theorem coupled_criterion {t : ℝ} (ht : 0 ≤ t) :
    (∀ T : Tests H, T.valid → unrestricted T t) ↔ coupledTest H t := by
  constructor
  · intro h R Z e
    exact (critical_criterion t).mp h R Z e.positive e.normalized e.orthogonal e.hubs
  · intro h T hv
    apply (square_criterion T t).mpr
    intro R U hr hw
    let X := fun x => root (R x)
    have he : marg X = R := funext fun x => root_gram (hr x)
    have hx : energy X = 1 := by rw [energy_eq, he, hw]
    by_contra! hgt
    obtain ⟨S,Z,e,_,hb⟩ := improve_to_coupled T hv X U hx (ht.trans_lt hgt)
    exact hgt.not_ge (hb.trans (h S Z e))

end Clone2
