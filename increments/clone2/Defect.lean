import PhysicalRank

/-! A bound with explicit loss for suboptimal inputs. -/
noncomputable section
namespace Clone2.Bell
open Matrix
open scoped ComplexOrder MatrixOrder
variable {A B J : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype J]

def Ceiling (L : J → State A B →ₗ[ℝ] State A B) (q : ℝ) : Prop :=
  ∀ (W : State A B) (U : Op (Label × B)), U ∈ unitaryGroup (Label × B) ℂ →
    mass (read (W * U)) / 4 + rest L W ≤ q * mass W

def deficit (X : State A B) (L : J → State A B →ₗ[ℝ] State A B) (q : ℝ) : ℝ :=
  q * mass X - (mass (read X) / 4 + rest L X)

omit [DecidableEq B] in
theorem tangent_rest (L : J → State A B →ₗ[ℝ] State A B) (X W : State A B) :
    2 * ∑ j, pairing (L j X) (L j W) - rest L X ≤ rest L W := by
  rw [rest,rest,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => tangent _ _

omit [DecidableEq B] in
theorem shift_pair (X D : Matrix A B ℂ) (r : ℝ) :
    pairing X (X + r • D) = mass X + r * pairing X D := by
  rw [← scaleP, ← pairing_self]
  simp only [pairing, Matrix.mul_add, trace_add, Complex.add_re]

omit [DecidableEq B] in
theorem rest_shift (L : J → State A B →ₗ[ℝ] State A B) (X D : State A B) (r : ℝ) :
    rest L X + 2 * r * (∑ j, pairing (L j X) (L j D)) ≤ rest L (X + r • D) := by
  have h := tangent_rest L X (X + r • D)
  simp only [map_add, map_smul, shift_pair, Finset.sum_add_distrib,← Finset.mul_sum,rest] at h
  simp only [rest, map_add, map_smul]
  linarith

omit [DecidableEq B] in
theorem mass_shift (X D : Matrix A B ℂ) (r : ℝ) :
    mass (X + r • D) = mass X + r^2 * mass D + 2 * r * pairing X D := by
  rw [plus,scaleM,scaleP,mul_assoc (2:ℝ)]

omit [DecidableEq B] in
theorem endpoint_shift (X W : State A B) :
    mass (read X) / 4 + pairing (insert (read X)) W / 2 ≤ mass (read (X+W)) / 4 := by
  rw [read_add,plus,← adjoint]
  linarith only [mnn (read W)]

variable {L : J → State A B →ₗ[ℝ] State A B} {q : ℝ}

omit [DecidableEq B] in
def slope (X D : State A B) (L : J → State A B →ₗ[ℝ] State A B) (q : ℝ) : ℝ :=
  2*q*pairing X D - 2 * ∑ j, pairing (L j X) (L j D)

theorem shift_cost (h : Ceiling L q) (X D : State A B) (r : ℝ) (U : Op (Label × B))
    (hu : U ∈ unitaryGroup (Label × B) ℂ) :
    pairing (insert (read X)) ((X + r • D)*U-X) / 2 ≤
      deficit X L q + r * slope X D L q + q * r^2 * mass D := by
  have ha := h (X + r • D) U hu
  have hb := endpoint_shift X ((X + r • D)*U-X)
  rw [add_sub_cancel] at hb
  rw [mass_shift] at ha
  unfold deficit slope
  linarith only [ha,hb,rest_shift L X D r]

omit [DecidableEq B] in
theorem projected_pair (Y X : State A B) (P : Op (Label × B)) (p : Projection P) :
    pairing Y (X * P) = pairing (Y * P) (X * P) := by
  rw [← right_projection _ (X*P) _ p,Matrix.mul_assoc,p.idem]

/-- Compare a reflected and an unreflected trial state. The same slope cancels. -/
theorem two_trials (h : Ceiling L q) (X : State A B) (P : Op (Label × B)) (p : Projection P)
    (r u : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    (r*u - q*r*u*(r+u)) * mass (insert (read X)*P) ≤
      u * pairing (insert (read X)*P) (X*P) + (r+u)*deficit X L q := by
  let Y := insert (read X)
  let D := Y*P
  have dp : D*P = D := by simp only [D,Matrix.mul_assoc,p.idem]
  have he : pairing Y D = mass D := by
    rw [show D = Y * P from rfl, projected_pair _ _ _ p, pairing_self]
  have a := shift_cost h X D u 1 (one_mem _)
  have b := shift_cost h X D (-r) _ (reflect_unit p)
  rw [Matrix.mul_one,add_sub_cancel_left,scaleP,he] at a
  have eq : (X + (-r) • D) * (1 - (2:ℝ) • P) - X = r • D - (2:ℝ) • (X * P) := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,
      dp,neg_smul,two_smul,two_smul]
    abel
  have ps (C E : State A B) : pairing Y (C-E) = pairing Y C - pairing Y E := by
    simp only [pairing,Matrix.mul_sub,trace_sub,Complex.sub_re]
  rw [eq,ps,scaleP,he,scaleP,projected_pair _ _ _ p] at b
  change (r*u-q*r*u*(r+u))*mass D ≤ u*pairing (Y*P) (X*P)+(r+u)*deficit X L q
  linarith only [mul_le_mul_of_nonneg_left a hr,mul_le_mul_of_nonneg_left b hu]

end Clone2.Bell
