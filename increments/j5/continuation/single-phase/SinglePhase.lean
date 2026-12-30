import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-operator alternative to averaging over a torus. One isometry T
of a symmetric real bilinear form suffices. We use a second-order
recurrence for T on each block, and two sign symmetries. Positivity
on representatives then suffices on representatives plus their turns.
No global positive definiteness or diagonalizability is assumed. -/
noncomputable section
open scoped BigOperators
namespace Qutrit.SinglePhase
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

abbrev Form (E : Type*) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] E →ₗ[ℝ] ℝ

def Preserves (B : Form E) (T : E →ₗ[ℝ] E) : Prop :=
  ∀ x y, B (T x) (T y) = B x y

def Mode (T : E →ₗ[ℝ] E) (a : ℝ) (x : E) : Prop :=
  T (T x) + x = (2*a) • T x

variable {T J K : E →ₗ[ℝ] E} {B : Form E} {a b e d : ℝ} {x y : E}

theorem Mode.add (hx : Mode T a x) (hy : Mode T a y) : Mode T a (x+y) := by
  unfold Mode at *
  rw [map_add,map_add,smul_add,← hx,← hy]
  abel

theorem Mode.turn (hx : Mode T a x) : Mode T a (T x) := by
  unfold Mode at hx ⊢
  simpa only [map_add,map_smul] using congrArg T hx

theorem Mode.orthogonal (hT : Preserves B T) (hx : Mode T a x) (hy : Mode T b y)
    (hne : a ≠ b) : B x y = 0 := by
  have hl := congrArg (fun z => B z (T y)) hx
  have hr := congrArg (fun z => B (T x) z) hy
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hT _ _] at hl hr
  have hz : (a-b) * B x y = 0 := by linarith only [hl,hr]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

theorem sign_orthogonal (hJ : Preserves B J) (hx : J x = e • x) (hy : J y = d • y)
    (h : e*d ≠ 1) : B x y = 0 := by
  have he := hJ x y
  rw [hx, hy, map_smul B, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at he
  have hz : (e*d-1) * B x y = 0 := by linarith only [he]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)

/-- On a real or imaginary representative space, conjugation reverses
the turn. This identifies the mixed term exactly. -/
theorem cross (hK : Preserves B K) (he : e*e = 1)
    (hx : K x = e • x) (hy : K (T y) = e • ((2*a) • y - T y)) :
    B x (T y) = a * B x y := by
  have h := hK x (T y)
  rw [hx, hy, map_smul B, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, he, one_mul, map_sub, map_smul, smul_eq_mul] at h
  linarith

theorem block_positive (hs : ∀ u v, B u v = B v u)
    (hT : Preserves B T) (hK : Preserves B K)
    (ha : a^2 ≤ 1) (he : e*e = 1)
    (hx : K x = e • x) (hy : K (T y) = e • ((2*a) • y - T y))
    (hq : 0 ≤ B (x + a • y) (x + a • y)) (hp : 0 ≤ B y y) :
    0 ≤ B (x + T y) (x + T y) := by
  have heq : B (x + T y) (x + T y) =
      B (x + a • y) (x + a • y) + (1-a^2)*B y y := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hs (T y) x, hs y x, cross hK he hx hy, hT y y]
    ring
  rw [heq]
  exact add_nonneg hq (mul_nonneg (sub_nonneg.mpr ha) hp)

variable {G : Type*} [Fintype G]

theorem sum_nonneg (B : Form E) (u : G → E)
    (hp : ∀ i, 0 ≤ B (u i) (u i)) (ho : ∀ i j, i ≠ j → B (u i) (u j) = 0) :
    0 ≤ B (∑ i, u i) (∑ i, u i) := by
  classical
  rw [map_sum B, LinearMap.sum_apply]
  apply Finset.sum_nonneg
  intro i _
  rw [map_sum, Finset.sum_eq_single i]
  · exact hp i
  · intro j _ hj; exact ho i j (Ne.symm hj)
  · simp

/-- The three alternatives distinguish frequencies, swap parities,
and real versus imaginary blocks at zero frequency. -/
theorem assemble (hs : ∀ u v, B u v = B v u) (hT : Preserves B T)
    (hJ : Preserves B J) (hK : Preserves B K)
    (a e d : G → ℝ) (U : G → Submodule ℝ E)
    (ha : ∀ i, (a i)^2 ≤ 1) (he : ∀ i, e i * e i = 1)
    (hmode : ∀ i, ∀ x ∈ U i, Mode T (a i) x)
    (hpar : ∀ i, ∀ x ∈ U i, J x = d i • x)
    (hparT : ∀ i, ∀ x ∈ U i, J (T x) = d i • T x)
    (hconj : ∀ i, ∀ x ∈ U i, K x = e i • x)
    (hconjT : ∀ i, ∀ x ∈ U i, K (T x) = e i • ((2*a i) • x - T x))
    (hfix : ∀ i, a i = 1 → ∀ x ∈ U i, T x = x)
    (hdist : ∀ i j, i ≠ j → a i ≠ a j ∨ d i*d j ≠ 1 ∨
       (a i = 1 ∧ a j = 1 ∧ e i*e j ≠ 1))
    (hn : ∀ i, ∀ x ∈ U i, 0 ≤ B x x)
    {w : E} (hspan : ∃ x y : G → E, (∀ i, x i ∈ U i) ∧ (∀ i, y i ∈ U i) ∧
      w = ∑ i, (x i + T (y i))) : 0 ≤ B w w := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hspan
  refine sum_nonneg B (fun i => x i + T (y i)) ?_ ?_
  · intro i
    exact block_positive hs hT hK (ha i) (he i) (hconj i _ (hx i)) (hconjT i _ (hy i))
      (hn i _ ((U i).add_mem (hx i) ((U i).smul_mem (a i) (hy i)))) (hn i _ (hy i))
  · intro i j hij
    rcases hdist i j hij with h|h|⟨hi,hj,h⟩
    · exact Mode.orthogonal hT ((hmode i _ (hx i)).add (hmode i _ (hy i)).turn)
        ((hmode j _ (hx j)).add (hmode j _ (hy j)).turn) h
    · have hsym (k : G) : J (x k + T (y k)) = d k • (x k + T (y k)) := by
        rw [map_add,hpar k _ (hx k),hparT k _ (hy k),smul_add]
      exact sign_orthogonal hJ (hsym i) (hsym j) h
    · rw [hfix i hi _ (hy i),hfix j hj _ (hy j)]
      exact sign_orthogonal hK (hconj i _ ((U i).add_mem (hx i) (hy i)))
        (hconj j _ ((U j).add_mem (hx j) (hy j))) h

#print axioms Mode.orthogonal
#print axioms block_positive
#print axioms assemble
end Qutrit.SinglePhase
