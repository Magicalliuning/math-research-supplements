import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic

/-! Identify a slab from its mixed OS readings before evaluating a
specified vacuum character. No point evaluation of an almost-everywhere class. -/
namespace YangMillsAdjointSlot
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem mixed_readings (s : Set H) (hs : Dense s) (A B : H →L[ℂ] H)
    (h : ∀ x ∈ s, ∀ y ∈ s, inner ℂ x (A y) = inner ℂ x (B y)) : A=B := by
  have ext_y (x : H) (hx : x ∈ s) : ∀ y : H, inner ℂ x (A y) = inner ℂ x (B y) := by
    intro y
    let t := {z : H | inner ℂ x (A z) = inner ℂ x (B z)}
    have closed : IsClosed t := isClosed_eq (continuous_const.inner A.continuous) (continuous_const.inner B.continuous)
    exact closure_minimal (fun z hz => h x hx z hz) closed (hs y)
  ext y
  apply ext_inner_left ℂ
  intro x
  let t := {z : H | inner ℂ z (A y) = inner ℂ z (B y)}
  have closed : IsClosed t := isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  exact closure_minimal (fun z hz => ext_y z hz y) closed (hs x)

/-- The bounded adjoint representative is forced to be the original slab.
The character can be a specified support point of zero individual measure. -/
theorem same_selected_value {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (s : Set H) (hs : Dense s) (A B : H →L[ℂ] H) (π : H →L[ℂ] D)
    (inc : D →L[ℂ] H) (alg : Set (D →L[ℂ] D)) (read : alg → ℂ)
    (ha : π.comp (A.comp inc) ∈ alg) (hb : π.comp (B.comp inc) ∈ alg)
    (h : ∀ x ∈ s, ∀ y ∈ s, inner ℂ x (A y) = inner ℂ x (B y)) :
    read ⟨π.comp (A.comp inc),ha⟩ = read ⟨π.comp (B.comp inc),hb⟩ := by
  apply congrArg read
  apply Subtype.ext
  exact congrArg (fun Z : H →L[ℂ] H => π.comp (Z.comp inc)) (mixed_readings s hs A B h)

end YangMillsAdjointSlot
