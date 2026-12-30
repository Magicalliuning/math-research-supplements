import YangMillsOrbitVariance

namespace YangMillsShortRoot
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsPlaquette YangMillsWilsonLink YangMillsLinkDensity YangMillsCycle
open YangMillsOrbitVariance
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

/-- A macroscopic displacement along a long power costs only its word length. -/
theorem power_displacement {G K : Type*} [Group G] [PseudoMetricSpace K] (f : G → K)
    (iso : ∀ u z, dist (f (u*z)) (f u)=dist (f z) (f 1)) (x : G) (n : ℕ) :
    dist (f (x^n)) (f 1) ≤ n*dist (f x) (f 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      _ ≤ dist (f (x^n*x)) (f (x^n)) + dist (f (x^n)) (f 1) := dist_triangle ..
      _ ≤ dist (f x) (f 1)+n*dist (f x) (f 1) := add_le_add (iso _ _).le ih
      _ = _ := by push_cast; ring

/-- A short square root of a macroscopically moving group element gives a
polynomial, volume-independent single-pivot contraction. The compact Lie
group diameter supplies the root with n of order sqrt(beta). -/
theorem root_contraction {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (hl : 1 < l.val) (C : WilsonFamily g) (U : Configuration g l) (e : Edge l)
    {β : ℝ} (hb : 0 ≤ β) (f : g.image → K) (cf : Continuous f) (hf : ∀ u, ‖f u‖=1)
    (iso : ∀ u z, dist (f (u*z)) (f u) = dist (f z) (f 1))
    (h : g.image) (n : ℕ) (hn : 0 < n) {B : ℝ}
    (small : 6*β*penalty h ≤ B) (moves : 1 ≤ dist (f ((h*h)^n)) (f 1)) :
    ‖barycenter C (conditional C U e β) f‖ ≤ 1-(Real.exp (-B))^2/(8*(n:ℝ)^2) := by
  let d := dist (f (h*h)) (f 1)
  let y := ‖barycenter C (conditional C U e β) f‖
  let a := Real.exp (-B)
  let b := Real.exp (-6*β*penalty h)
  have dn : 0 ≤ d := dist_nonneg
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have ab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  have h₁ : 1 ≤ (n:ℝ)*d := moves.trans (power_displacement f iso (h*h) n)
  have h₂ : (b*d)^2 ≤ 4*(1-y^2) := wilson_orbit hl C U e hb f cf hf iso h
  have h₃ : a ≤ (n:ℝ)*(b*d) := by
    have hmul := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-6*β*penalty h)).le
    dsimp only [b] at ab ⊢
    linarith
  have h₄ := mul_self_le_mul_self (Real.exp_pos (-B)).le h₃
  have h₅ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (n:ℝ))
  change y ≤ 1-a^2/(8*(n:ℝ)^2)
  suffices z : a^2/(8*(n:ℝ)^2) ≤ 1-y by linarith
  apply (div_le_iff₀ (by positivity)).mpr
  change a*a ≤ _ at h₄
  nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg (1-y))]
end
end YangMillsShortRoot
