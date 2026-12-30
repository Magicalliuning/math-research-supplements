import TriangleCycle
import Mathlib.Tactic.FieldSimp

/-! Directed triangle integrals. Subdivision is valid on the entire base
line, even outside the segment, including all degenerate cases. -/
noncomputable section
open MeasureTheory Set
namespace SquareFan
def along (a b : Plane) (t : ℝ) : Plane := a + t • (b-a)
def wedge (a b : Plane) : ℝ := a.1*b.2-a.2*b.1
def area (x a b : Plane) := wedge (a-x) (b-x)
def S (g : Plane → ℝ) (x a b : Plane) := area x a b * T g x a b

theorem S_flip (g : Plane → ℝ) (x a b : Plane) : S g x b a = -S g x a b := by
  unfold S area wedge
  rw [T_flip g x a b]
  ring

variable {g : Plane → ℝ}
theorem S_rot (hg : Continuous g) (x a b : Plane) : S g a b x = S g x a b := by
  unfold S
  rw [T_rot hg]
  simp only [area,wedge,Prod.fst_sub,Prod.snd_sub]
  ring

private lemma slice (hg : Continuous g) (x a b : Plane) (t s : ℝ) :
    (∫ u in 0..s, face g x a b u (s-u) (1-s)) =
      t*(∫ u in 0..s, face g x a (along a b t) u (s-u) (1-s)) +
      (1-t)*(∫ u in 0..s, face g x (along a b t) b u (s-u) (1-s)) := by
  let F := fun u : ℝ => face g x a b u (s-u) (1-s)
  have hF : Continuous F := by unfold F face blend; fun_prop
  have h₁ (u : ℝ) : face g x a (along a b t) u (s-u) (1-s) = F (0+t*u) := by
    unfold F face
    congr 1
    ext <;> simp [blend,along] <;> ring
  have h₂ (u : ℝ) : face g x (along a b t) b u (s-u) (1-s) = F (t*s+(1-t)*u) := by
    unfold F face
    congr 1
    ext <;> simp [blend,along] <;> ring
  simp_rw [h₁,h₂]
  rw [scale_interval F t s 0,scale_interval F (1-t) s (t*s),zero_add,
    show t*s+(1-t)*s=s by ring,
    intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _)]

theorem T_split (hg : Continuous g) (x a b : Plane) (t : ℝ) :
    T g x a b = t*T g x a (along a b t)+(1-t)*T g x (along a b t) b := by
  let L := fun p q : Plane => fun s : ℝ => ∫ u in 0..s, face g x p q u (s-u) (1-s)
  have hL (p q : Plane) : Continuous (L p q) := tri_cont (face_cont hg _ _ _)
  let c := along a b t
  have hv : L a b = fun s => t * L a c s + (1-t)*L c b s :=
    funext (slice hg x a b t)
  change 2*(∫ s in (0:ℝ)..1, L a b s) =
    t*(2*(∫ s in (0:ℝ)..1, L a c s)) + (1-t)*(2*(∫ s in (0:ℝ)..1, L c b s))
  have hl : Continuous (fun s => t * L a c s) := continuous_const.mul (hL a c)
  have hr : Continuous (fun s => (1-t) * L c b s) := continuous_const.mul (hL c b)
  rw [hv,intervalIntegral.integral_add (hl.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  ring

theorem S_split (hg : Continuous g) (x a b : Plane) (t : ℝ) :
    S g x a b = S g x a (along a b t) + S g x (along a b t) b := by
  have h₁ : area x a (along a b t) = t*area x a b := by
    simp [area,wedge,along]; ring
  have h₂ : area x (along a b t) b = (1-t)*area x a b := by
    simp [area,wedge,along]; ring
  unfold S
  rw [h₁,h₂,T_split hg x a b t]
  ring

#print axioms S_split
end SquareFan
