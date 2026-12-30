import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Pivot

-- The signed 6-volume change for an axial displacement of the apex.
def det3 (x u v y s t z a b : ℝ) :=
  x*(s*b-t*a)+u*(t*z-y*b)+v*(y*a-s*z)
theorem tiltedDet (k x u v y s t z a b : ℝ) :
    det3 (x+k*v) u v (y+k*t) s t (z+k*b) a b = det3 x u v y s t z a b := by
  unfold det3
  ring

-- Volume fraction equalities at three anchors on a single graph triangle.
-- R has coordinates (-1,0,0), s=(q,m,0), t=(p,n,l).
def sample (c a b x u v : ℝ) := c+a*u+b*v-x
theorem anchors {c a b C A B q p m n l ρ : ℝ}
    (hr : sample C A B (-1) 0 0 = ρ * sample c a b (-1) 0 0)
    (hs : sample C A B q m 0 = ρ * sample c a b q m 0)
    (ht : sample C A B p n l = ρ * sample c a b p n l) :
    C-ρ*c = ρ-1 ∧ (A-ρ*a)*m = -(ρ-1)*(1+q) ∧
    (A-ρ*a)*n+(B-ρ*b)*l = -(ρ-1)*(1+p) := by
  unfold sample at *
  constructor
  · linarith
  constructor <;> linarith

theorem coplanar {M K m n q p : ℝ}
    (hs : M*m = -K*(1+q)) (ht : M*n = -K*(1+p))
    (hne : m*(1+p)-n*(1+q) ≠ 0) :
    K = 0 := by
  have e : K*(m*(1+p)-n*(1+q)) = 0 := by
    linarith only [congrArg (fun x => n*x) hs, congrArg (fun x => m*x) ht]
  exact (mul_eq_zero.mp e).resolve_right hne

theorem affineCenter {C M N ρ q p m n l : ℝ}
    (hc : C = ρ-1) (hs : M*m = -(ρ-1)*(1+q))
    (ht : M*n+N*l = -(ρ-1)*(1+p))
    (hm : m ≠ 0) (hl : l ≠ 0)
    (hmean : C + M*0 + N*0 = 0) :
    ρ = 1 ∧ M = 0 ∧ N = 0 := by
  have hρ : ρ = 1 := by linarith
  have hM : M = 0 := by
    apply (mul_eq_zero.mp (show M*m = 0 by rw [hs,hρ]; ring)).resolve_right hm
  have hN : N = 0 := by
    apply (mul_eq_zero.mp (show N*l = 0 by rw [hM,hρ] at ht; linarith)).resolve_right hl
  exact ⟨hρ,hM,hN⟩

-- Integrals in the two open halves of the transverse projection.
-- A,B are integrals of |v|, C,D of v^2, with respect to planar area.
theorem equalSheets {A B C D P Q : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (hvol : A*P-B*Q = 0) (hmom : C*P+D*Q = 0) :
    P = 0 ∧ Q = 0 := by
  have hp : 0 < A*D+B*C := by nlinarith
  have hz : (A*D+B*C)*P = 0 := by
    linarith only [congrArg (fun x => D*x) hvol, congrArg (fun x => B*x) hmom]
  have hP := (mul_eq_zero.mp hz).resolve_left hp.ne'
  rw [hP] at hvol
  exact ⟨hP,(mul_eq_zero.mp (show B*Q = 0 by linarith)).resolve_left hb.ne'⟩

theorem oneShear {p q A B : ℝ} (ha : 0 < A) (hy : A-B = 0)
    (hx : p*A-q*B = 0) : p = q := by
  rw [show B = A by linarith] at hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (p-q)*A = 0 by linarith)).resolve_right ha.ne')

theorem mixedMoment {k J : ℝ} (hj : 0 < J) (h : k*J = 0) : k = 0 :=
  (mul_eq_zero.mp h).resolve_right hj.ne'

-- The full quadratic, including equality at a change of weak arrow.
theorem arrow (x u v y s t k : ℝ) :
    ((x+k*v)-(y+k*t))*(y+k*t)+(u-s)*s+(v-t)*t =
    ((x-y)*y+(u-s)*s+(v-t)*t) + k*((x-y)*t+(v-t)*y)+k^2*(v-t)*t := by ring

-- One non-axial pivot and fractions only. The fold coefficient is fixed
-- by the mean of the absolute transverse coordinate.
theorem fold {p q A C : ℝ} (ha : 0 < A)
    (h : C+(p-q)*A = 0) :
    p = (p+q)/2-C/(2*A) ∧ q = (p+q)/2+C/(2*A) := by
  constructor <;> field_simp <;> linarith

theorem fixedCoeff {a b c x r : ℝ} (h : a+b*x=c) (hx : x ≠ 0)
    (h2 : a+r*x=c) : b=r := by
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (b-r)*x = 0 by linarith)).resolve_right hx)

theorem twoSmall {d f : ℝ} (hd : 0 < d) (hf : 0 < f) (hs : 2*f < d) :
    1 < 1+f/d ∧ 1/2+f/d < 1 := by
  constructor <;> field_simp <;> linarith

-- Rank two: U is the incidence sum of the interpolated values b_i,
-- Lsum is the incidence sum of the known affine anchor heights.
theorem recoverVolume {V U Lsum : ℝ} (hv : 0 < V)
    (ha : Lsum = -3) (hx : Lsum+6*V*U = 1) :
    0 < U ∧ V = 2/(3*U) ∧ 6*V = 4/U := by
  have hu : 0 < U := by
    by_contra! bad
    linarith only [mul_nonpos_of_nonneg_of_nonpos hv.le bad,ha,hx]
  refine ⟨hu, ?_, ?_⟩ <;> field_simp <;> linarith

-- Rank one: recover the scale from any nonvertical triangle using the
-- three measured cone fractions even before comparing distinct realizations.
theorem layerRatio {r s t V d m n q p c a : ℝ}
    (hr : d*(c+1) = 6*V*r)
    (hs : d*(c+a*m-q) = 6*V*s)
    (ht : d*(c+a*n-p) = 6*V*t) :
    6*V*(m*(t-r)-n*(s-r)) = -d*(m*(1+p)-n*(1+q)) := by
  linarith only [congrArg (fun x => (m-n)*x) hr, congrArg (fun x => n*x) hs,
    congrArg (fun x => m*x) ht]

#print axioms recoverVolume
#print axioms layerRatio
#print axioms fold
#print axioms fixedCoeff
#print axioms twoSmall
#print axioms tiltedDet
#print axioms anchors
#print axioms coplanar
#print axioms affineCenter
#print axioms equalSheets
#print axioms oneShear
#print axioms mixedMoment
#print axioms arrow
end Pivot
