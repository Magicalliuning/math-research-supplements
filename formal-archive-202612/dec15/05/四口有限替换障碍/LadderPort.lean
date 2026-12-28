import Mathlib

/-!
Four ports, ordered complementary colours.  Algebra only: graph classifications and
the interpretation of the entries are in the accompanying note.
-/
namespace LadderPort

/-- One column: the two all-same assignments and the two unsplit rail assignments.
The four split-rail assignments cancel in pairs. -/
theorem column (q a b j k F : ℝ) (hj : a*j = 0) (hk : b*k = 0) :
    (1-(1-q)*a)*(F+j) - (1-(1-q)*b)*(F-k) + F*(a-1) + F*(1-b)
    = q*F*(a-b)+j+k := by
  linear_combination (q-1)*hj + (q-1)*hk

/-- Reading D and the three-edge extension suffices to recover J. -/
theorem read_probe (x q D J D' J' : ℝ) (hx : 0 < x)
    (h0 : D = D') (h1 : x^3*(q*D+J) = x^3*(q*D'+J')) : J = J' := by
  rw [h0] at h1
  exact add_left_cancel (mul_left_cancel₀ (pow_ne_zero 3 hx.ne') h1)

def geom (q : ℝ) : ℕ → ℝ
| 0 => 0
| n+1 => 1+q*geom q n

theorem gap (q : ℝ) (n : ℕ) :
    1-(1-q)*geom q n = q^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, pow_succ, ← ih]
    ring

theorem lower {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    (n:ℝ) - (1-q)*n*((n:ℝ)-1)/2 ≤ geom q n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom]
    push_cast
    have h : 0 ≤ (n:ℝ)*((n:ℝ)-1) := by
      cases n with
      | zero => norm_num
      | succ n => push_cast; ring_nf; positivity
    linarith only [mul_le_mul_of_nonneg_left ih hq,
      mul_nonneg (sq_nonneg (1-q)) h]

theorem near_one {q : ℝ} {n : ℕ} (hq : 0 ≤ q)
    (h : (1-q)*(n:ℝ)=1) : ((n:ℝ)+1)/2 ≤ geom q n := by
  have h1 := lower hq n
  rw [h] at h1
  linarith

/-- Ratios bounded by a common constant remain bounded in the positive cone.
There is no need to divide by a representative's J. -/
theorem cone {ι : Type*} (A : Finset ι) (c D J : ι → ℝ) (K : ℝ)
    (hc : ∀ i ∈ A, 0 ≤ c i) (hd : ∀ i ∈ A, D i ≤ K*J i) :
    ∑ i ∈ A, c i*D i ≤ K * ∑ i ∈ A, c i*J i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hd i hi) (hc i hi)

/-- Parallel insertion beside a marked edge. -/
theorem mark_parallel (q x D J E : ℝ) (hx : q*x=1) :
    x*(J-(1-q)*E)-(1-q)*(D+x*(J-E))=J-(1-q)*D := by
  linear_combination J*hx

theorem parallel_bound (q x D J E : ℝ) (n : ℕ)
    (hq : 0 < q) (hq1 : q ≤ 1) (hx : q*x=1) (he : 0 ≤ E)
    (hh : q^n*J ≤ J-(1-q)*D) :
    q^(n+1)*(x*(J-(1-q)*E)) ≤
      x*(J-(1-q)*E)-(1-q)*(D+x*(J-E)) := by
  rw [mark_parallel q x D J E hx,pow_succ]
  calc
    _ = q^n*(J-(1-q)*E) := by
      rw [mul_assoc, ← mul_assoc q, hx, one_mul]
    _ ≤ q^n*J := mul_le_mul_of_nonneg_left
      (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hq1) he)) (pow_nonneg hq.le _)
    _ ≤ _ := hh

/-- Product probabilities before the two identifications. t = u*v. -/
theorem glued (h p s u v D E J K : ℝ) :
    let Z := 1-h*u*v
    let A := p*Z + v*(J-h*D)
    let B := s*Z + u*(K-h*E)
    let C := p*s - h*(p*u+D)*(s*v+E) + J*(s*v+E) + K*(p*u+D)
    C*Z - A*B = J*E+K*D-h*D*E-J*K*u*v := by
  dsimp
  ring

theorem step_gap (h r a : ℝ) :
    1-h*(r + a*(1-h*r)) = (1-h*r)*(1-h*a) := by ring

/-- For complementary samples the interface matrix and theta multiply separately.
B,L,R,H,N are the J mass, the two opposite-colour endpoint masses, the
two-colour crossing mass, and the mass of a simultaneous opposite hit. -/
theorem composed (h a b d e l r u v H K N M : ℝ) :
    let bp := a*b-h*r*u
    let dp := d*b+a*e-h*d*e-r*u
    let np := l*v-h*N*M+H*M+K*N
    bp-h*dp = (a-h*d)*(b-h*e) ∧
    H*K-h*np = (K-h*M)*(H-h*N)-h*l*v := by
  dsimp
  constructor <;> ring

theorem vertex_slack (h a l r H N : ℝ) (hh : h ≤ 1)
    (hm : N ≤ l) (hp : l-N ≤ a-r-H) :
    r+(H-h*N) ≤ a-h*l := by
  linarith only [hp,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hm)]

/-- Linear sufficient cone, left-hand bound. Swap and reverse for the other end. -/
theorem cone_product (h a b l r u W t z : ℝ)
    (hh : 0 ≤ h) (hu : 0 ≤ u) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (ha : t ≤ a-h*l) (hb : z ≤ b-h*u) (hs : r+W ≤ a-h*l) :
    t*z ≤ (a*b-h*r*u)-h*(l*b+W*u) := by
  have h0 := mul_le_mul ha hb hz (ht.trans ha)
  linarith only [h0,mul_le_mul_of_nonneg_left hs (mul_nonneg hh hu)]

/-- The two oriented 10 scores, the wired test, and the cost E_R. -/
theorem wire (a X Y j k : ℝ) (ha : a*j = 0) :
    a*((X+j)-(Y+k)) = a*(X-Y)-a*k := by
  linarith only [ha]

/-- Superadditivity of the forward Lorentz length in dimension two:
the scalar identity used to compare two forward vectors. -/
theorem lorentz (h a b c d : ℝ) :
    (a*c-h*b*d)^2 - (a^2-h*b^2)*(c^2-h*d^2) = h*(a*d-b*c)^2 := by
  ring

#print axioms composed
#print axioms vertex_slack
#print axioms cone_product
#print axioms wire
#print axioms lorentz
#print axioms column
#print axioms read_probe
#print axioms gap
#print axioms lower
#print axioms near_one
#print axioms cone
#print axioms mark_parallel
#print axioms parallel_bound
#print axioms glued
#print axioms step_gap
end LadderPort
