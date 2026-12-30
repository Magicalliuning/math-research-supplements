import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace FreePair
noncomputable section
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def border (A : E →ₗ[ℝ] E) (c : E →ₗ[ℝ] ℝ) (v : E) (s : ℝ) : E →ₗ[ℝ] E :=
  { toFun := fun x => A x + (s * c x) • v
    map_add' := by
      intro x y
      simp only [map_add, mul_add, add_smul]
      abel
    map_smul' := by
      intro r x
      simp [smul_add, smul_smul, mul_left_comm] }

theorem onto (A : E →ₗ[ℝ] E) (c u : E →ₗ[ℝ] ℝ) (v : E) (s : ℝ)
    (hu : ∀ x, u (A x) = 0) (hv : u v ≠ 0) (hs : s ≠ 0)
    (h : ∀ x, c x = 0 → A x = 0 → x = 0) :
    Function.Surjective (border A c v s) := by
  apply LinearMap.surjective_of_injective
  intro x y hxy
  have hx : A (x-y) + (s*c (x-y)) • v = 0 := by
    change border A c v s (x-y) = 0
    rw [map_sub, hxy, sub_self]
  have hz := congrArg u hx
  simp only [map_add, hu, map_smul, smul_eq_mul, zero_add, map_zero] at hz
  have hc := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hv)).resolve_left hs
  rw [hc, mul_zero, zero_smul, add_zero] at hx
  exact sub_eq_zero.mp (h (x-y) hc hx)

theorem adjust (A B : E →ₗ[ℝ] E) (c d u : E →ₗ[ℝ] ℝ) (v : E)
    (ha : ∀ x, u (A x) = 0) (hb : ∀ x, u (B x) = 0)
    (hv : u v ≠ 0) (hc : c v = 0)
    (h1 : ∀ x, c x = 0 → A x = 0 → x = 0)
    (h2 : ∀ x, d x = 0 → B x = 0 → x = 0) :
    ∃ w, d w = 0 ∧ A v + B w = 0 ∧
      (∀ s : ℝ, A (s • v) + c (s • v) • (s • v) +
        (B (s • w) + d (s • w) • (s • w)) = 0) ∧
      ∀ s : ℝ, s ≠ 0 → Function.Surjective (border A c v s) := by
  obtain ⟨w,hw⟩ := onto B d u v 1 hb hv one_ne_zero h2 (-(A v))
  change B w + (1 * d w) • v = -(A v) at hw
  rw [one_mul] at hw
  have hm := congrArg u hw
  simp only [map_add, hb, map_smul, smul_eq_mul, zero_add, map_neg, ha, neg_zero] at hm
  have hd := (mul_eq_zero.mp hm).resolve_right hv
  rw [hd, zero_smul, add_zero] at hw
  refine ⟨w,hd,by rw [hw, add_neg_cancel],?_,fun s hs => onto A c u v s ha hv hs h1⟩
  intro s
  simp [hc, hd, hw]

theorem polarize (a t x y b c : ℝ) :
    (a + t*b)*(x + t*y) - a*x + t*c =
      t*(b*x+a*y+c) + t^2*(b*y) := by ring

theorem polar_vertex (a b c : ℝ) (hb : -a ≤ b) (hc : -a < c) :
    0 < 2*a+b+c := by linarith

theorem margin (q b c : ℝ) (hq : 0 < q) :
    ∃ t : ℝ, t*q + b > c := by
  use (c-b+1)/q
  rw [div_mul_cancel₀ _ hq.ne']
  linarith

#print axioms onto
#print axioms adjust
#print axioms polarize
#print axioms polar_vertex
#print axioms margin
end
end FreePair
