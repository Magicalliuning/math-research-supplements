import Minimum
namespace Pyramid

/-- Signed fans closed along the axis on *both* ends. Projection of
the volume centroid is at zero. Either endpoint can be a vertex or
the midpoint of a vertical side. -/
def graphArea (k : ℕ) (X Y : ℕ → ℝ) :=
  areaFan X Y k + X k*Y k - X 0*Y 0
def graphMoment (k : ℕ) (X Y : ℕ → ℝ) :=
  momentFan X Y k + 2*(X k)^2*Y k - 2*(X 0)^2*Y 0
noncomputable def graphCentre (k : ℕ) (X Y : ℕ → ℝ) :=
  graphMoment k X Y / (3 * graphArea k X Y)
noncomputable def graphProjection (k : ℕ) (X Y : ℕ → ℝ) (a : ℝ) :=
  (∫ t in (0:ℝ)..1, ((1-t)*graphCentre k X Y+t*a)*(1-t)^2) /
  (∫ t in (0:ℝ)..1, (1-t)^2)

/-- Unit of length: greatest planar distance of a base vertex from
the projection of G. Orient the horizontal axis so the left endpoint
is at least as far as the right endpoint. No root is specified. -/
structure Graph (k : ℕ) (X Y : ℕ → ℝ) (a h : ℝ) : Prop where
  length : 0 < k
  inc : ∀ i, i < k → X i < X (i+1)
  y0 : 0 ≤ Y 0
  yk : 0 ≤ Y k
  inside : ∀ i, 0 < i → i < k → 0 < Y i
  last : X (k+1) = X k ∧ Y (k+1) = -Y k
  sides : ∀ i, i < k → ∀ j, j ≤ k → j ≠ i → j ≠ i+1 →
    (X (i+1)-X i)*(Y j-Y i) < (Y (i+1)-Y i)*(X j-X i)
  left : ∀ i, i < k → (X i-X 0)*Y (i+1) ≤ (X (i+1)-X 0)*Y i
  right : ∀ i, i < k → (X k-X (i+1))*Y i ≤ (X k-X i)*Y (i+1)
  mass : 0 < graphArea k X Y
  height : 0 < h
  centered : graphProjection k X Y a = 0
  unit : ∀ i, i ≤ k → X i^2 + Y i^2 ≤ 1
  far : ∃ i, i ≤ k ∧ X i^2 + Y i^2 = 1
  orient : X k^2 + Y k^2 ≤ X 0^2 + Y 0^2

/-- At an endpoint the two reflected neighbors either have the same
product (an axial corner), or the closing vertical edge has product
-2*y^2 < 0. -/
def corner (k : ℕ) (X Y : ℕ → ℝ) (a h : ℝ) (i : ℕ) : Prop :=
  (∀ j, j+1=i → block (X i) (Y i) (X j) (Y j) < 0) ∧
  (i < k → block (X i) (Y i) (X (i+1)) (Y (i+1)) < 0) ∧
  block (X i) (Y i) a 0 < h^2/4

def topCorner (k : ℕ) (X : ℕ → ℝ) (a h : ℝ) : Prop :=
  ∀ i, i ≤ k → a*(X i-a) < 3*h^2/4

/-- If a base corner is unstable, its reflected mate must be itself,
every unstable base corner has its index, and the apex is not unstable.
An apex-only configuration is initially allowed by this predicate. -/
def atMostOne (k : ℕ) (X Y : ℕ → ℝ) (a h : ℝ) : Prop :=
  ∀ i, i ≤ k → corner k X Y a h i →
    Y i = 0 ∧ (∀ j, j ≤ k → corner k X Y a h j → j = i) ∧ ¬ topCorner k X a h

noncomputable def graphCount (k : ℕ) (Y : ℕ → ℝ) : ℕ :=
  2*(k+1)+1-(if Y 0 = 0 then 1 else 0)-(if Y k = 0 then 1 else 0)

namespace Graph
variable {k : ℕ} {X Y : ℕ → ℝ} {a h : ℝ} (g : Graph k X Y a h)
include g
theorem monoX (i j : ℕ) (hi : i ≤ j) (hj : j ≤ k) : X i ≤ X j := by
  induction j, hi using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact (ih (by omega)).trans (g.inc j hj).le

theorem support_left (i : ℕ) (hi : i ≤ k) :
    momentFan X Y i - (X 0+2*X k)*areaFan X Y i +
      X 0*(Y i*(X i-2*X k)-Y 0*(X 0-2*X k)) ≤ 0 := by
  induction i with
  | zero => simp [momentFan,areaFan]
  | succ i ih =>
    have hm := g.monoX (i+1) k hi le_rfl
    have e := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (g.left i hi))
        (show X i + X (i+1) - 2*X k ≤ 0 by linarith [g.inc i hi])
    rw [momentFan,areaFan,crossW]
    linarith only [ih (by omega),e]

theorem support_right (i : ℕ) (hi : i ≤ k) :
    0 ≤ momentFan X Y i - (X k+2*X 0)*areaFan X Y i +
      X k*(Y i*(X i-2*X 0)-Y 0*(X 0-2*X 0)) := by
  induction i with
  | zero => simp [momentFan,areaFan]
  | succ i ih =>
    have hm := g.monoX 0 i (by omega) (by omega)
    have e := mul_nonneg (sub_nonneg.mpr (g.right i hi))
        (show 0 ≤ X i + X (i+1) - 2*X 0 by linarith [g.inc i hi])
    rw [momentFan,areaFan,crossW]
    linarith only [ih (by omega),e]

theorem support : -(X 0+2*X k) ≤ a ∧ a ≤ -(X k+2*X 0) := by
  have hc := g.centered
  unfold graphProjection at hc
  rw [section_centroid] at hc
  have hc' : 3*graphCentre k X Y + a = 0 := by linarith
  have hp := g.mass
  unfold graphCentre at hc'
  field_simp at hc'
  constructor
  · apply le_of_mul_le_mul_left _ hp
    unfold graphArea graphMoment at *
    linarith only [hc',g.support_left k le_rfl]
  · apply le_of_mul_le_mul_left _ hp
    unfold graphArea graphMoment at *
    linarith only [hc',g.support_right k le_rfl]

theorem far_unstable (i : ℕ) (hi : i ≤ k) (he : X i^2+Y i^2=1) :
    corner k X Y a h i := by
  have hmin : -1 ≤ X 0 := by nlinarith [g.unit 0 (by omega),sq_nonneg (Y 0)]
  have hmax : X k ≤ 1 := by nlinarith [g.unit k le_rfl,sq_nonneg (Y k)]
  have hax : X i*a ≤ 1 := by
    rcases le_or_gt 0 (X i) with hn|hn
    · have hb : a ≤ 2-X i := by linarith [g.support.2,g.monoX i k hi le_rfl]
      nlinarith only [mul_le_mul_of_nonneg_left hb hn,sq_nonneg (1-X i)]
    · have hb : -2-X i ≤ a := by linarith [g.support.1,g.monoX 0 i (by omega) hi]
      nlinarith only [mul_le_mul_of_nonpos_left hb hn.le,sq_nonneg (1+X i)]
  refine ⟨?_,?_,?_⟩
  · intro j hj
    subst i
    exact farthest_base _ _ _ _ ((g.unit j (by omega)).trans he.ge)
      (Or.inl (ne_of_lt (g.inc j hi)))
  · intro hj
    exact farthest_base _ _ _ _ ((g.unit _ hj).trans he.ge)
      (Or.inl (ne_of_gt (g.inc i hj)))
  · unfold block
    linarith only [hax,he,sq_pos_of_pos g.height]
end Graph
#print axioms Graph.monoX
#print axioms Graph.support_left
#print axioms Graph.support_right
#print axioms Graph.support
#print axioms Graph.far_unstable
end Pyramid
