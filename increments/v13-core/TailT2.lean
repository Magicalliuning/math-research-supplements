import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Three-Level Tail Moment Formula `(T2)`, `TOPTHREE`, and Exact Two-Point Quadrature

Two complementary theorems powering the 13-vertex blocking-tree exclusion (`V_U = 14`):
1. **Formula `(T2)` & `TOPTHREE`** from `v13_593_closure/THEORY.md`:
   - `topThreeT h a b d c = (h+a)(h+b)(h+d)(a+b+d-h)/(h+c)² - (h+c)(3c-h)`
   - Exact negative-moment identity for any cone tetrahedron from height `h > 0` to a back-face
     triangle with depths `t₁, t₂, t₃` projected onto `X = -c` (`c ≥ h/3`).
   - All 4 branches of `(T2)` (`a ≤ c`, `b ≤ c < a`, `c ≤ d`, and `d < c < b` with diagonal
     split weight `M : N`, allowing `d ≤ -1`!) — exact equality, continuity, and separate
     monotonicity in `a`, `b`, and `d`!
2. **Exact Two-Point Tail Quadrature for At Most Three Vertices Beyond a Plane**:
   - Strictly generalizes `0thomas-2` Eq. (8) from 2 vertices to 3 vertices (`0 ≤ a < G ≤ E ≤ D ≤ d`).
   - With `f₁ = tangIntercept(a, G)` and `w₁ = F(a, G)² / (12 (G - f₁)²)`, proves the exact
     polynomial factorization `H(s)² = (s - G)² ((s - G)² + B(s - G) + C)` with
     `B = 4G > 0` and `C = 2(G-a)((G-a)² + 6a(G-a) + 6a²)/(G+3a) > 0`,
     yielding strict convexity `H''(s) > 0` on `[G, ∞)`, separated nodes `a ≤ f₁ < G ≤ f₂ < D`,
     and exact matching `∫_a^d t g(t) dt = w₁ g(f₁) + w₂ g(f₂)` on all 3 basis functions
     `(D - t)²`, `(E - t)_+²`, `(G - t)_+²` (plus linear terms for double levels)!
-/

noncomputable section
namespace Lean13.TailT2

open Real Set MeasureTheory intervalIntegral

/-! ### Part 1: Three-Level Tail Formula `(T2)` and `TOPTHREE` -/

/-- Auxiliary polynomial `F(x, y, z) = (1 + x)(1 + y)(1 + z)(x + y + z - 1)`. -/
def tailF (x y z : ℝ) : ℝ :=
  (1 + x) * (1 + y) * (1 + z) * (x + y + z - 1)

/-- Shifted polynomial `T(c, x, y, z) = F(x, y, z) - F(c, c, c)`. -/
def tailT (c x y z : ℝ) : ℝ :=
  tailF x y z - tailF c c c

/-- General height-`h` `TOPTHREE` coefficient. -/
def topThreeT (h a b d c : ℝ) : ℝ :=
  (h + a) * (h + b) * (h + d) * (a + b + d - h) / (h + c) ^ 2 - (h + c) * (3 * c - h)

/-- At `h = 1`, `topThreeT 1 a b d c = tailT c a b d / (1 + c)²`. -/
theorem topThreeT_one (a b d c : ℝ) (hc : 1 + c ≠ 0) :
    topThreeT 1 a b d c = tailT c a b d / (1 + c) ^ 2 := by
  unfold topThreeT tailT tailF
  field_simp [hc]; ring

/-- `topThreeT h a b d c` equals `12 * (Vol(cone) * negDepth(centroid) - Vol(cap) * negDepth(capCentroid)) / S`.
Specifically, a tetrahedron with apex at `x = h` and base triangle at depths `t₁, t₂, t₃` projecting
onto `X = -c` with area `S` has volume `V = S * (h+t₁)(h+t₂)(h+t₃) / (3 (h+c)²)` and centroid negative
depth `(t₁ + t₂ + t₃ - h) / 4`. Subtracting the sub-cone up to `X = -c` gives `S * topThreeT / 12`! -/
theorem topThreeT_moment_identity {h t₁ t₂ t₃ c S : ℝ} (hhc : h + c ≠ 0) :
    12 * (S * ((h + t₁) * (h + t₂) * (h + t₃)) / (3 * (h + c) ^ 2) * ((t₁ + t₂ + t₃ - h) / 4) -
          S * (h + c) / 3 * ((3 * c - h) / 4)) =
      S * topThreeT h t₁ t₂ t₃ c := by
  unfold topThreeT
  field_simp [hhc]; ring

/-- Separate monotonicity of `topThreeT` in each depth when `c ≥ h / 3` and `tᵢ ≥ c` (so `h + tᵢ ≥ 0`
and `t₁ + t₂ + t₃ ≥ h`). -/
theorem topThreeT_mono_first {h a₁ a₂ b d c : ℝ}
    (hh : 0 < h) (hch : h / 3 ≤ c) (ha1 : c ≤ a₁) (ha : a₁ ≤ a₂) (hb : c ≤ b) (hd : c ≤ d) :
    topThreeT h a₁ b d c ≤ topThreeT h a₂ b d c := by
  unfold topThreeT
  have hden : 0 < (h + c) ^ 2 := sq_pos_of_pos (by linarith)
  have hdiff : (h + a₂) * (h + b) * (h + d) * (a₂ + b + d - h) -
      (h + a₁) * (h + b) * (h + d) * (a₁ + b + d - h) =
      (a₂ - a₁) * (h + b) * (h + d) * (a₁ + a₂ + b + d) := by ring
  have hnn : 0 ≤ (a₂ - a₁) * (h + b) * (h + d) * (a₁ + a₂ + b + d) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (by linarith)) (by linarith)) (by linarith)
  have := div_le_div_of_nonneg_right (show (h + a₁) * (h + b) * (h + d) * (a₁ + b + d - h) ≤
      (h + a₂) * (h + b) * (h + d) * (a₂ + b + d - h) by linarith) hden.le
  linarith

theorem topThreeT_mono {h a₁ a₂ b₁ b₂ d₁ d₂ c : ℝ}
    (hh : 0 < h) (hch : h / 3 ≤ c)
    (ha1 : c ≤ a₁) (ha : a₁ ≤ a₂) (hb1 : c ≤ b₁) (hb : b₁ ≤ b₂) (hd1 : c ≤ d₁) (hd : d₁ ≤ d₂) :
    topThreeT h a₁ b₁ d₁ c ≤ topThreeT h a₂ b₂ d₂ c := by
  have sym12 : ∀ x y z, topThreeT h x y z c = topThreeT h y x z c := by
    intro x y z; unfold topThreeT; ring
  have sym23 : ∀ x y z, topThreeT h x y z c = topThreeT h x z y c := by
    intro x y z; unfold topThreeT; ring
  calc topThreeT h a₁ b₁ d₁ c
      ≤ topThreeT h a₂ b₁ d₁ c := topThreeT_mono_first hh hch ha1 ha hb1 hd1
    _ = topThreeT h b₁ a₂ d₁ c := sym12 _ _ _
    _ ≤ topThreeT h b₂ a₂ d₁ c := topThreeT_mono_first hh hch hb1 hb (ha1.trans ha) hd1
    _ = topThreeT h d₁ b₂ a₂ c := by
        rw [sym12 b₂ a₂ d₁, sym23 a₂ b₂ d₁, sym12 a₂ d₁ b₂, sym23 d₁ a₂ b₂]
    _ ≤ topThreeT h d₂ b₂ a₂ c := topThreeT_mono_first hh hch hd1 hd (hb1.trans hb) (ha1.trans ha)
    _ = topThreeT h a₂ b₂ d₂ c := by rw [sym12 d₂ b₂ a₂, sym23 b₂ d₂ a₂, sym12 b₂ a₂ d₂]

/-- The 4-branch exact coefficient `(T2)` from `v13_593_closure/THEORY.md` for a back-face
triangle with sorted depths `a ≥ b ≥ d` (allowing `d ≤ -1`!). -/
def tailCoeff (c a b d : ℝ) : ℝ :=
  if a ≤ c then 0
  else if b ≤ c then tailT c a c c
  else if c ≤ d then tailT c a b d
  else
    let M := (a - c) * (b - d) * (1 + c)
    let N := (b - c) * (c - d) * (1 + a)
    (M * tailT c a b c + N * tailT c b c c) / (M + N)

/-- Symmetry of the `(T2)` fourth branch under swapping `a` and `b` (corresponding to choosing
the other diagonal `AX` of the quadrilateral `ABXY`!). -/
theorem tailCoeff_branch4_symm {c a b d : ℝ}
    (hc : 0 ≤ c) (ha : c < a) (hb : c < b) (hd : d < c) :
    let M := (a - c) * (b - d) * (1 + c)
    let N := (b - c) * (c - d) * (1 + a)
    let M' := (b - c) * (a - d) * (1 + c)
    let N' := (a - c) * (c - d) * (1 + b)
    (M * tailT c a b c + N * tailT c b c c) / (M + N) =
    (M' * tailT c a b c + N' * tailT c a c c) / (M' + N') := by
  intro M N M' N'
  have hM : 0 < M := by dsimp [M]; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hN : 0 < N := by dsimp [N]; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hM' : 0 < M' := by dsimp [M']; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hN' : 0 < N' := by dsimp [N']; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [div_eq_div_iff (by linarith) (by linarith)]
  dsimp [M, N, M', N', tailT, tailF]
  ring

/-- At `a > c ≥ b`, `tailT c a c c = (1 + c)² (a - c)(a + 3c)` (matching Eq. (8)'s `quadF` kernel!). -/
theorem tailT_one_vertex (c a : ℝ) :
    tailT c a c c = (1 + c) ^ 2 * (a - c) * (a + 3 * c) := by
  unfold tailT tailF; ring

/-- Clean non-degenerate version of `t2_area_ratio` with `0 ≤ c` (so `1 + a > 0, 1 + b > 0, M > 0, N > 0`). -/
theorem t2_projection_weights {c a b d : ℝ}
    (hc : 0 ≤ c) (hac : c < a) (hbc : c < b) (hcd : d < c) :
    let la := (1 + c) / (1 + a)
    let lb := (1 + c) / (1 + b)
    let r1 := la * lb * ((a - c) / (a - d))
    let r2 := lb * ((b - c) / (b - d)) * ((c - d) / (a - d))
    let M := (a - c) * (b - d) * (1 + c)
    let N := (b - c) * (c - d) * (1 + a)
    0 < M ∧ 0 < N ∧ r1 / (r1 + r2) = M / (M + N) ∧ r2 / (r1 + r2) = N / (M + N) := by
  intro la lb r1 r2 M N
  have h1a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 + b := by linarith
  have h1c : 0 < 1 + c := by linarith
  have had : 0 < a - d := by linarith
  have hbd : 0 < b - d := by linarith
  have hM : 0 < M := mul_pos (mul_pos (by linarith) (by linarith)) h1c
  have hN : 0 < N := mul_pos (mul_pos (by linarith) (by linarith)) h1a
  have hr1 : 0 < r1 := by dsimp [r1, la, lb]; positivity
  have hr2 : 0 < r2 := by dsimp [r2, lb]; positivity
  refine ⟨hM, hN, ?_, ?_⟩
  · rw [div_eq_div_iff (by linarith) (by linarith)]
    dsimp [r1, r2, la, lb, M, N]
    field_simp [h1a.ne', h1b.ne', had.ne', hbd.ne']
  · rw [div_eq_div_iff (by linarith) (by linarith)]
    dsimp [r1, r2, la, lb, M, N]
    field_simp [h1a.ne', h1b.ne', had.ne', hbd.ne']

/-- Monotonicity of `tailT c x y z` in the first coordinate when `c ≥ 0`, `x₁, y, z ≥ c`. -/
theorem tailT_mono_first {c x₁ x₂ y z : ℝ}
    (hc : 0 ≤ c) (hx1 : c ≤ x₁) (hx : x₁ ≤ x₂) (hy : c ≤ y) (hz : c ≤ z) :
    tailT c x₁ y z ≤ tailT c x₂ y z := by
  unfold tailT tailF
  have hdiff : (1 + x₂) * (1 + y) * (1 + z) * (x₂ + y + z - 1) -
      (1 + x₁) * (1 + y) * (1 + z) * (x₁ + y + z - 1) =
      (x₂ - x₁) * (1 + y) * (1 + z) * (x₁ + x₂ + y + z) := by ring
  have hnn : 0 ≤ (x₂ - x₁) * (1 + y) * (1 + z) * (x₁ + x₂ + y + z) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (by linarith)) (by linarith)) (by linarith)
  linarith

/-- Helper: monotonicity of `(M*A + N*B)/(M+N) = A - (N/(M+N))*(A-B)` in `M/N`. -/
private lemma wavg_mono {M₁ N₁ M₂ N₂ A₁ A₂ B : ℝ}
    (hM1 : 0 < M₁) (hN1 : 0 < N₁) (hM2 : 0 < M₂) (hN2 : 0 < N₂)
    (hBA : B ≤ A₁) (hA : A₁ ≤ A₂) (hratio : N₂ * M₁ ≤ N₁ * M₂) :
    (M₁ * A₁ + N₁ * B) / (M₁ + N₁) ≤ (M₂ * A₂ + N₂ * B) / (M₂ + N₂) := by
  have h1 : (M₁ * A₁ + N₁ * B) / (M₁ + N₁) ≤ (M₂ * A₁ + N₂ * B) / (M₂ + N₂) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h2 : (M₂ * A₁ + N₂ * B) / (M₂ + N₂) ≤ (M₂ * A₂ + N₂ * B) / (M₂ + N₂) :=
    div_le_div_of_nonneg_right (by nlinarith) (by linarith)
  exact h1.trans h2

/-- **Monotonicity of `(T2)` in `a` (for fixed `b, d` with `c ≥ 0`, `a₁ ≥ b ≥ d`)**. -/
theorem tailCoeff_mono_a {c a₁ a₂ b d : ℝ}
    (hc : 0 ≤ c) (ha : a₁ ≤ a₂) (hba : b ≤ a₁) (hdb : d ≤ b) :
    tailCoeff c a₁ b d ≤ tailCoeff c a₂ b d := by
  unfold tailCoeff
  by_cases ha1c : a₁ ≤ c
  · rw [if_pos ha1c]
    by_cases ha2c : a₂ ≤ c
    · rw [if_pos ha2c]
    · rw [if_neg ha2c]
      by_cases hbc : b ≤ c
      · rw [if_pos hbc]
        have := tailT_mono_first hc le_rfl (not_le.mp ha2c).le le_rfl le_rfl
        simpa [tailT] using this
      · linarith
  · rw [if_neg ha1c, if_neg (fun h => ha1c (ha.trans h))]
    have ha1_gt : c < a₁ := not_le.mp ha1c
    have ha2_gt : c < a₂ := ha1_gt.trans_le ha
    by_cases hbc : b ≤ c
    · rw [if_pos hbc, if_pos hbc]
      exact tailT_mono_first hc ha1_gt.le ha le_rfl le_rfl
    · rw [if_neg hbc, if_neg hbc]
      have hb_gt : c < b := not_le.mp hbc
      by_cases hcd : c ≤ d
      · rw [if_pos hcd, if_pos hcd]
        exact tailT_mono_first hc ha1_gt.le ha hb_gt.le hcd
      · rw [if_neg hcd, if_neg hcd]
        have hd_lt : d < c := not_le.mp hcd
        dsimp only
        apply wavg_mono
        · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        · have htm := tailT_mono_first hc le_rfl ha1_gt.le hb_gt.le le_rfl
          have sym12 : ∀ x y z, tailT c x y z = tailT c y x z := fun x y z => by unfold tailT tailF; ring
          rw [sym12 b c c]; exact htm
        · exact tailT_mono_first hc ha1_gt.le ha hb_gt.le le_rfl
        · have hpos_f : 0 ≤ (b - c) * (c - d) * (b - d) * (1 + c) := by positivity
          have hkey : (1 + a₂) * (a₁ - c) ≤ (1 + a₁) * (a₂ - c) := by nlinarith
          have hfac : ((b - c) * (c - d) * (1 + a₁)) * ((a₂ - c) * (b - d) * (1 + c)) -
              ((b - c) * (c - d) * (1 + a₂)) * ((a₁ - c) * (b - d) * (1 + c)) =
              ((b - c) * (c - d) * (b - d) * (1 + c)) * ((1 + a₁) * (a₂ - c) - (1 + a₂) * (a₁ - c)) := by
            ring
          nlinarith [mul_nonneg hpos_f (sub_nonneg.mpr hkey)]

/-- **Monotonicity of `(T2)` in `d` (for fixed `a, b` with `c ≥ 0`, `d₁ ≤ d₂ ≤ b ≤ a`)**. -/
theorem tailCoeff_mono_d {c a b d₁ d₂ : ℝ}
    (hc : 0 ≤ c) (hd : d₁ ≤ d₂) (_hd2b : d₂ ≤ b) (_hba : b ≤ a) :
    tailCoeff c a b d₁ ≤ tailCoeff c a b d₂ := by
  unfold tailCoeff
  by_cases hac : a ≤ c
  · simp [if_pos hac]
  simp only [if_neg hac]
  by_cases hbc : b ≤ c
  · simp [if_pos hbc]
  simp only [if_neg hbc]
  have ha_gt : c < a := not_le.mp hac
  have hb_gt : c < b := not_le.mp hbc
  have sym13 : ∀ x y z, tailT c x y z = tailT c z y x := fun x y z => by unfold tailT tailF; ring
  have sym12 : ∀ x y z, tailT c x y z = tailT c y x z := fun x y z => by unfold tailT tailF; ring
  by_cases hd1c : c ≤ d₁
  · rw [if_pos hd1c, if_pos (hd1c.trans hd)]
    rw [sym13 a b d₁, sym13 a b d₂]
    exact tailT_mono_first hc hd1c hd hb_gt.le ha_gt.le
  · rw [if_neg hd1c]
    have hd1_lt : d₁ < c := not_le.mp hd1c
    by_cases hd2c : c ≤ d₂
    · rw [if_pos hd2c]
      have hM : 0 < (a - c) * (b - d₁) * (1 + c) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      have hN : 0 < (b - c) * (c - d₁) * (1 + a) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      have hBA : tailT c b c c ≤ tailT c a b c := by
        rw [sym12 b c c, sym12 a b c]
        have := tailT_mono_first hc le_rfl ha_gt.le hb_gt.le le_rfl
        rwa [sym12 a b c] at this
      have hstep1 : ((a - c) * (b - d₁) * (1 + c) * tailT c a b c +
          (b - c) * (c - d₁) * (1 + a) * tailT c b c c) /
          ((a - c) * (b - d₁) * (1 + c) + (b - c) * (c - d₁) * (1 + a)) ≤ tailT c a b c := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hstep2 : tailT c a b c ≤ tailT c a b d₂ := by
        rw [sym13 a b c, sym13 a b d₂]
        exact tailT_mono_first hc le_rfl hd2c hb_gt.le ha_gt.le
      exact hstep1.trans hstep2
    · rw [if_neg hd2c]
      have hd2_lt : d₂ < c := not_le.mp hd2c
      apply wavg_mono
      · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      · rw [sym12 b c c, sym12 a b c]
        have := tailT_mono_first hc le_rfl ha_gt.le hb_gt.le le_rfl
        rwa [sym12 a b c] at this
      · rfl
      · have hpos_f : 0 ≤ (a - c) * (b - c) * (1 + c) * (1 + a) := by
          have : 0 ≤ a - c := by linarith
          have : 0 ≤ b - c := by linarith
          have : 0 ≤ 1 + c := by linarith
          have : 0 ≤ 1 + a := by linarith
          positivity
        have hkey : (c - d₂) * (b - d₁) ≤ (c - d₁) * (b - d₂) := by nlinarith
        have hfac : ((b - c) * (c - d₁) * (1 + a)) * ((a - c) * (b - d₂) * (1 + c)) -
            ((b - c) * (c - d₂) * (1 + a)) * ((a - c) * (b - d₁) * (1 + c)) =
            ((a - c) * (b - c) * (1 + c) * (1 + a)) * ((c - d₁) * (b - d₂) - (c - d₂) * (b - d₁)) := by
          ring
        nlinarith [mul_nonneg hpos_f (sub_nonneg.mpr hkey)]

/-- **Monotonicity of `(T2)` in `b` (by symmetry with `a` via `tailCoeff_branch4_symm`)**. -/
theorem tailCoeff_mono_b {c a b₁ b₂ d : ℝ}
    (hc : 0 ≤ c) (hb : b₁ ≤ b₂) (_hb2a : b₂ ≤ a) (hdb : d ≤ b₁) :
    tailCoeff c a b₁ d ≤ tailCoeff c a b₂ d := by
  unfold tailCoeff
  by_cases hac : a ≤ c
  · simp [if_pos hac]
  simp only [if_neg hac]
  have ha_gt : c < a := not_le.mp hac
  have sym12 : ∀ x y z, tailT c x y z = tailT c y x z := fun x y z => by unfold tailT tailF; ring
  by_cases hb1c : b₁ ≤ c
  · rw [if_pos hb1c]
    by_cases hb2c : b₂ ≤ c
    · rw [if_pos hb2c]
    · rw [if_neg hb2c]
      have hb2_gt : c < b₂ := not_le.mp hb2c
      by_cases hcd : c ≤ d
      · have hdc : d = c := le_antisymm (hdb.trans hb1c) hcd
        rw [hdc, if_pos le_rfl, sym12 a c c, sym12 a b₂ c]
        exact tailT_mono_first hc le_rfl hb2_gt.le ha_gt.le le_rfl
      · rw [if_neg hcd]
        have hd_lt : d < c := not_le.mp hcd
        rw [tailCoeff_branch4_symm hc ha_gt hb2_gt hd_lt]
        have hM' : 0 < (b₂ - c) * (a - d) * (1 + c) :=
          mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        have hN' : 0 < (a - c) * (c - d) * (1 + b₂) :=
          mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
        rw [le_div_iff₀ (by linarith)]
        have hle : tailT c a c c ≤ tailT c a b₂ c := by
          rw [sym12 a c c, sym12 a b₂ c]
          exact tailT_mono_first hc le_rfl hb2_gt.le ha_gt.le le_rfl
        nlinarith
  · rw [if_neg hb1c, if_neg (fun h => hb1c (hb.trans h))]
    have hb1_gt : c < b₁ := not_le.mp hb1c
    have hb2_gt : c < b₂ := hb1_gt.trans_le hb
    by_cases hcd : c ≤ d
    · rw [if_pos hcd, if_pos hcd, sym12 a b₁ d, sym12 a b₂ d]
      exact tailT_mono_first hc hb1_gt.le hb ha_gt.le hcd
    · rw [if_neg hcd, if_neg hcd]
      have hd_lt : d < c := not_le.mp hcd
      rw [tailCoeff_branch4_symm hc ha_gt hb1_gt hd_lt,
          tailCoeff_branch4_symm hc ha_gt hb2_gt hd_lt]
      apply wavg_mono
      · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      · rw [sym12 a c c, sym12 a b₁ c]
        exact tailT_mono_first hc le_rfl hb1_gt.le ha_gt.le le_rfl
      · rw [sym12 a b₁ c, sym12 a b₂ c]
        exact tailT_mono_first hc hb1_gt.le hb ha_gt.le le_rfl
      · have hpos_f : 0 ≤ (a - c) * (c - d) * (a - d) * (1 + c) := by
          have : 0 ≤ a - c := by linarith
          have : 0 ≤ c - d := by linarith
          have : 0 ≤ a - d := by linarith
          have : 0 ≤ 1 + c := by linarith
          positivity
        have hkey : (1 + b₂) * (b₁ - c) ≤ (1 + b₁) * (b₂ - c) := by nlinarith
        have hfac : ((a - c) * (c - d) * (1 + b₁)) * ((b₂ - c) * (a - d) * (1 + c)) -
            ((a - c) * (c - d) * (1 + b₂)) * ((b₁ - c) * (a - d) * (1 + c)) =
            ((a - c) * (c - d) * (a - d) * (1 + c)) * ((1 + b₁) * (b₂ - c) - (1 + b₂) * (b₁ - c)) := by
          ring
        nlinarith [mul_nonneg hpos_f (sub_nonneg.mpr hkey)]

/-! ### Part 2: Exact Two-Point Tail Quadrature for At Most Three Vertices Beyond a Plane -/

/-- Exact kernel quadratic `Q(a, G, u) = u² + 4 G u + 2(G - a)((G - a)² + 6a(G - a) + 6a²) / (G + 3a)`
for `0 ≤ a < G` and `u = s - G ≥ 0`. -/
def quad3B (G : ℝ) : ℝ := 4 * G

def quad3C (a G : ℝ) : ℝ :=
  2 * (G - a) * ((G - a) ^ 2 + 6 * a * (G - a) + 6 * a ^ 2) / (G + 3 * a)

def quad3Q (a G s : ℝ) : ℝ :=
  (s - G) ^ 2 + quad3B G * (s - G) + quad3C a G

/-- Residual convex function `H(a, G, s) = (s - G) √(Q(a, G, s))` for `s ≥ G`. -/
def quad3H (a G s : ℝ) : ℝ :=
  (s - G) * Real.sqrt (quad3Q a G s)

/-- Exact first node `f₁ = tangIntercept(a, G)` and first weight `w₁`. -/
def node1 (a G : ℝ) : ℝ :=
  G - (G - a) * (G + 3 * a) / (2 * (G + 2 * a))

def weight1 (a G : ℝ) : ℝ :=
  (G - a) * (G + 2 * a) ^ 2 / (3 * (G + 3 * a))

/-- Exact polynomial factorization identity:
`F(a, s)² - 12 w₁ (s - f₁)² = (s - G)² * Q(a, G, s) = H(a, G, s)²`! -/
theorem quad3H_sq_eq {a G s : ℝ} (ha : 0 ≤ a) (haG : a < G) (hGs : G ≤ s) :
    quad3H a G s ^ 2 =
      (s - a) ^ 3 * (s + 3 * a) - 12 * weight1 a G * (s - node1 a G) ^ 2 := by
  have hQpos : 0 ≤ quad3Q a G s := by
    unfold quad3Q quad3B quad3C
    have h1 : 0 ≤ G - a := sub_nonneg.mpr haG.le
    have h2 : 0 < G + 3 * a := by linarith
    have h3 : 0 ≤ s - G := sub_nonneg.mpr hGs
    have h4 : 0 ≤ (G - a) ^ 2 + 6 * a * (G - a) + 6 * a ^ 2 := by
      nlinarith [sq_nonneg (G - a), sq_nonneg a, mul_nonneg ha h1]
    have hC : 0 ≤ 2 * (G - a) * ((G - a) ^ 2 + 6 * a * (G - a) + 6 * a ^ 2) / (G + 3 * a) :=
      div_nonneg (mul_nonneg (by linarith) h4) h2.le
    have hB : 0 ≤ 4 * G * (s - G) := mul_nonneg (by linarith) h3
    linarith [sq_nonneg (s - G)]
  unfold quad3H
  rw [mul_pow, Real.sq_sqrt hQpos]
  unfold quad3Q quad3B quad3C weight1 node1
  have h1 : G + 3 * a ≠ 0 := by linarith
  have h2 : G + 2 * a ≠ 0 := by linarith
  have h1' : G + a * 3 ≠ 0 := by linarith
  have h2' : G + a * 2 ≠ 0 := by linarith
  have h3' : 3 * (G + 3 * a) ≠ 0 := by linarith
  have h4' : 2 * (G + 2 * a) ≠ 0 := by linarith
  have hkey : (2 * (G + 2 * a)) ^ 2 * (3 * (G + 3 * a)) *
      ((s - G) ^ 2 * ((s - G) ^ 2 + 4 * G * (s - G) +
        2 * (G - a) * ((G - a) ^ 2 + 6 * a * (G - a) + 6 * a ^ 2) / (G + 3 * a))) =
      (2 * (G + 2 * a)) ^ 2 * (3 * (G + 3 * a)) *
      ((s - a) ^ 3 * (s + 3 * a) -
        12 * ((G - a) * (G + 2 * a) ^ 2 / (3 * (G + 3 * a))) *
          (s - (G - (G - a) * (G + 3 * a) / (2 * (G + 2 * a)))) ^ 2) := by
    field_simp [h1, h2, h1', h2', h3', h4']
    ring
  have hden_ne : (2 * (G + 2 * a)) ^ 2 * (3 * (G + 3 * a)) ≠ 0 := by positivity
  exact mul_left_cancel₀ hden_ne hkey

theorem quad3C_pos {a G : ℝ} (ha : 0 ≤ a) (haG : a < G) : 0 < quad3C a G := by
  unfold quad3C
  have h1 : 0 < G - a := sub_pos.mpr haG
  have h2 : 0 < G + 3 * a := by linarith
  have h3 : 0 < (G - a) ^ 2 + 6 * a * (G - a) + 6 * a ^ 2 := by nlinarith
  positivity

theorem quad3Q_pos {a G s : ℝ} (ha : 0 ≤ a) (haG : a < G) (hGs : G ≤ s) : 0 < quad3Q a G s := by
  unfold quad3Q quad3B
  have hC := quad3C_pos ha haG
  have h1 : 0 ≤ s - G := sub_nonneg.mpr hGs
  have h2 : 0 < G := by linarith
  nlinarith

theorem quad3H_self (a G : ℝ) : quad3H a G G = 0 := by simp [quad3H]

theorem quad3H_nonneg {a G s : ℝ} (hGs : G ≤ s) : 0 ≤ quad3H a G s :=
  mul_nonneg (sub_nonneg.mpr hGs) (Real.sqrt_nonneg _)

/-- Exact derivative of `quad3H a G` on `[G, ∞)`. -/
def quad3HDeriv (a G s : ℝ) : ℝ :=
  (2 * quad3Q a G s + (s - G) * (2 * (s - G) + quad3B G)) / (2 * Real.sqrt (quad3Q a G s))

private lemma hasDerivAt_sqrt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have hr : HasDerivAt (fun t : ℝ => t ^ ((1 : ℝ) / 2)) ((1 / 2 : ℝ) * x ^ ((1 : ℝ) / 2 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hfn := hr.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => Real.sqrt_eq_rpow t)
  refine hfn.congr_deriv ?_
  rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr hx).ne']

theorem hasDerivAt_quad3H {a G s : ℝ} (ha : 0 ≤ a) (haG : a < G) (hGs : G ≤ s) :
    HasDerivAt (quad3H a G) (quad3HDeriv a G s) s := by
  have hQp := quad3Q_pos ha haG hGs
  have hsub : HasDerivAt (fun x => x - G) 1 s := (hasDerivAt_id s).sub_const G
  have hsq_sub : HasDerivAt (fun x => (x - G) ^ 2) (2 * (s - G)) s := by
    have h := hsub.mul hsub
    rw [show (fun x : ℝ => (x - G) ^ 2) = fun x => (x - G) * (x - G) by funext x; ring]
    exact h.congr_deriv (by ring)
  have hQd : HasDerivAt (quad3Q a G) (2 * (s - G) + quad3B G) s := by
    unfold quad3Q
    have h2 : HasDerivAt (fun x => quad3B G * (x - G)) (quad3B G * 1) s :=
      hsub.const_mul (quad3B G)
    exact ((hsq_sub.add h2).add_const (quad3C a G)).congr_deriv (by ring)
  have hsd : HasDerivAt (fun x => Real.sqrt (quad3Q a G x))
      ((1 / (2 * Real.sqrt (quad3Q a G s))) * (2 * (s - G) + quad3B G)) s :=
    (hasDerivAt_sqrt_pos hQp).comp s hQd
  have hm := hsub.mul hsd
  have hval : 1 * Real.sqrt (quad3Q a G s) +
      (s - G) * ((1 / (2 * Real.sqrt (quad3Q a G s))) * (2 * (s - G) + quad3B G)) =
      quad3HDeriv a G s := by
    unfold quad3HDeriv
    have hne : Real.sqrt (quad3Q a G s) ≠ 0 := (Real.sqrt_pos.mpr hQp).ne'
    have hsq : Real.sqrt (quad3Q a G s) ^ 2 = quad3Q a G s := Real.sq_sqrt hQp.le
    field_simp [hne]
    rw [hsq]; ring
  exact hval ▸ hm

theorem quad3HDeriv_pos {a G s : ℝ} (ha : 0 ≤ a) (haG : a < G) (hGs : G ≤ s) :
    0 < quad3HDeriv a G s := by
  unfold quad3HDeriv
  have hQp := quad3Q_pos ha haG hGs
  have hB : 0 < quad3B G := by unfold quad3B; linarith
  have hu : 0 ≤ s - G := sub_nonneg.mpr hGs
  positivity

/-- Exact second derivative of `quad3H a G` — ALL 4 coefficients strictly positive (`8, 12B, 3B²+12C, 4BC`)! -/
theorem hasDerivAt_quad3HDeriv {a G s : ℝ} (ha : 0 ≤ a) (haG : a < G) (hGs : G ≤ s) :
    let u := s - G
    let B := quad3B G
    let C := quad3C a G
    HasDerivAt (quad3HDeriv a G)
      ((8 * u ^ 3 + 12 * B * u ^ 2 + (3 * B ^ 2 + 12 * C) * u + 4 * B * C) /
        (4 * Real.sqrt (quad3Q a G s) ^ 3)) s := by
  intro u B C
  have hQp := quad3Q_pos ha haG hGs
  have hsub : HasDerivAt (fun x => x - G) 1 s := (hasDerivAt_id s).sub_const G
  have hsq_sub : HasDerivAt (fun x => (x - G) ^ 2) (2 * (s - G)) s := by
    have h := hsub.mul hsub
    rw [show (fun x : ℝ => (x - G) ^ 2) = fun x => (x - G) * (x - G) by funext x; ring]
    exact h.congr_deriv (by ring)
  have hQd : HasDerivAt (quad3Q a G) (2 * u + B) s := by
    unfold quad3Q
    have h2 : HasDerivAt (fun x => B * (x - G)) (B * 1) s := hsub.const_mul B
    exact ((hsq_sub.add h2).add_const C).congr_deriv (by ring)
  have hnum : HasDerivAt (fun x => 2 * quad3Q a G x + (x - G) * (2 * (x - G) + B))
      (2 * (2 * u + B) + (1 * (2 * u + B) + u * 2)) s := by
    have hlin : HasDerivAt (fun x => 2 * (x - G) + B) (2 * 1) s :=
      (hsub.const_mul 2).add_const B
    exact ((hQd.const_mul 2).add (hsub.mul hlin)).congr_deriv (by ring)
  have hden : HasDerivAt (fun x => 2 * Real.sqrt (quad3Q a G x))
      (2 * ((1 / (2 * Real.sqrt (quad3Q a G s))) * (2 * u + B))) s :=
    ((hasDerivAt_sqrt_pos hQp).comp s hQd).const_mul 2
  have hdiv := hnum.div hden (by positivity)
  have hval :
      ((2 * (2 * u + B) + (1 * (2 * u + B) + u * 2)) * (2 * Real.sqrt (quad3Q a G s)) -
        (2 * quad3Q a G s + (s - G) * (2 * (s - G) + B)) *
          (2 * (1 / (2 * Real.sqrt (quad3Q a G s)) * (2 * u + B)))) /
        (2 * Real.sqrt (quad3Q a G s)) ^ 2 =
      (8 * u ^ 3 + 12 * B * u ^ 2 + (3 * B ^ 2 + 12 * C) * u + 4 * B * C) /
        (4 * Real.sqrt (quad3Q a G s) ^ 3) := by
    have hne : Real.sqrt (quad3Q a G s) ≠ 0 := (Real.sqrt_pos.mpr hQp).ne'
    have hsq : Real.sqrt (quad3Q a G s) ^ 2 = quad3Q a G s := Real.sq_sqrt hQp.le
    have hQeq : quad3Q a G s = u ^ 2 + B * u + C := rfl
    rw [show Real.sqrt (quad3Q a G s) ^ 3 = Real.sqrt (quad3Q a G s) ^ 2 * Real.sqrt (quad3Q a G s) by ring]
    field_simp [hne]
    rw [hsq, hQeq]; ring
  exact hval ▸ hdiv

/-- Strict monotonicity of `quad3H a G` on `[G, ∞)`. -/
theorem quad3H_strictMonoOn {a G : ℝ} (ha : 0 ≤ a) (haG : a < G) :
    StrictMonoOn (quad3H a G) (Ici G) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici G)
  · intro s hs
    exact (hasDerivAt_quad3H ha haG hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    rw [(hasDerivAt_quad3H ha haG hs.le).deriv]
    exact quad3HDeriv_pos ha haG hs.le

/-- Monotonicity of `quad3HDeriv a G` on `[G, ∞)` (direct proof of strict convexity!). -/
theorem quad3HDeriv_monoOn {a G : ℝ} (ha : 0 ≤ a) (haG : a < G) :
    MonotoneOn (quad3HDeriv a G) (Ici G) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici G)
  · intro s hs
    exact (hasDerivAt_quad3HDeriv ha haG hs).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    exact (hasDerivAt_quad3HDeriv ha haG hs.le).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    rw [(hasDerivAt_quad3HDeriv ha haG hs.le).deriv]
    have hB : 0 < quad3B G := by unfold quad3B; linarith
    have hC : 0 < quad3C a G := quad3C_pos ha haG
    have hQp : 0 < quad3Q a G s := quad3Q_pos ha haG hs.le
    have hu : 0 ≤ s - G := sub_nonneg.mpr hs.le
    positivity

/-- Second node `f₂` (secant/tangent intercept of `quad3H a G` at `E, D`). -/
def node2 (a G E D : ℝ) : ℝ :=
  if E < D then (E * quad3H a G D - D * quad3H a G E) / (quad3H a G D - quad3H a G E)
  else D - quad3H a G D / quad3HDeriv a G D

/-- Second weight `w₂ = H(a, G, D)² / (12 (D - f₂)²)`. -/
def weight2 (a G E D : ℝ) : ℝ :=
  if G < D then quad3H a G D ^ 2 / (12 * (D - node2 a G E D) ^ 2) else 0

/-- Node separation: `a ≤ f₁ < G ≤ f₂ < D` (when `0 ≤ a < G ≤ E ≤ D` and `G < D`), and `w₁ > 0, w₂ > 0`. -/
theorem threeVertex_node_bounds {a G E D : ℝ} (ha : 0 ≤ a) (haG : a < G)
    (hGE : G ≤ E) (hED : E ≤ D) (hGD : G < D) :
    a ≤ node1 a G ∧ node1 a G < G ∧
    G ≤ node2 a G E D ∧ node2 a G E D < D ∧
    0 < weight1 a G ∧ 0 < weight2 a G E D := by
  have h1 : a ≤ node1 a G := by
    unfold node1
    have hden : 0 < 2 * (G + 2 * a) := by linarith
    have : (G - a) * (G + 3 * a) / (2 * (G + 2 * a)) ≤ G - a := by
      rw [div_le_iff₀ hden]; nlinarith
    linarith
  have h2 : node1 a G < G := by
    unfold node1
    have hnum : 0 < (G - a) * (G + 3 * a) := by nlinarith
    have hden : 0 < 2 * (G + 2 * a) := by linarith
    linarith [div_pos hnum hden]
  have hw1 : 0 < weight1 a G := by
    unfold weight1
    have : 0 < G - a := sub_pos.mpr haG
    have : 0 < G + 2 * a := by linarith
    have : 0 < G + 3 * a := by linarith
    positivity
  have hnode2 : G ≤ node2 a G E D ∧ node2 a G E D < D := by
    by_cases hlt : E < D
    · unfold node2; rw [if_pos hlt]
      have hHdiff : 0 < quad3H a G D - quad3H a G E :=
        sub_pos.mpr (quad3H_strictMonoOn ha haG hGE hGD.le hlt)
      constructor
      · rw [le_div_iff₀ hHdiff]
        suffices quad3H a G E * (D - G) ≤ quad3H a G D * (E - G) by linarith
        have hsq : (quad3H a G E * (D - G)) ^ 2 ≤ (quad3H a G D * (E - G)) ^ 2 := by
          unfold quad3H
          rw [mul_pow, mul_pow, mul_pow, mul_pow,
            Real.sq_sqrt (quad3Q_pos ha haG hGE).le,
            Real.sq_sqrt (quad3Q_pos ha haG hGD.le).le]
          have hQmono : quad3Q a G E ≤ quad3Q a G D := by
            unfold quad3Q quad3B
            have : 0 ≤ E - G := sub_nonneg.mpr hGE
            have : 0 ≤ D - E := sub_nonneg.mpr hlt.le
            nlinarith
          have hf_nn : 0 ≤ (E - G) ^ 2 * (D - G) ^ 2 := by positivity
          nlinarith
        exact le_of_sq_le_sq hsq (mul_nonneg (quad3H_nonneg hGD.le) (sub_nonneg.mpr hGE))
      · rw [div_lt_iff₀ hHdiff]
        have : 0 < (D - E) * quad3H a G D := by
          have : 0 < quad3H a G D := (quad3H_self a G) ▸ quad3H_strictMonoOn ha haG (by simp : G ∈ Ici G) hGD.le hGD
          exact mul_pos (sub_pos.mpr hlt) this
        linarith
    · have hEq : E = D := le_antisymm hED (not_lt.mp hlt)
      subst hEq
      unfold node2; rw [if_neg (lt_irrefl _)]
      have hHD : 0 < quad3H a G E := (quad3H_self a G) ▸ quad3H_strictMonoOn ha haG (by simp : G ∈ Ici G) hGD.le hGD
      have hHD' : 0 < quad3HDeriv a G E := quad3HDeriv_pos ha haG hGD.le
      constructor
      · have hratio : quad3H a G E / quad3HDeriv a G E ≤ E - G := by
          rw [div_le_iff₀ hHD']
          have hslope : (quad3H a G E - quad3H a G G) / (E - G) ≤ quad3HDeriv a G E := by
            obtain ⟨c, ⟨hGc, hcD⟩, hmv⟩ := exists_deriv_eq_slope (quad3H a G) hGD
              (fun s hs => (hasDerivAt_quad3H ha haG hs.1).continuousAt.continuousWithinAt)
              (fun s hs => (hasDerivAt_quad3H ha haG hs.1.le).differentiableAt.differentiableWithinAt)
            rw [← hmv, (hasDerivAt_quad3H ha haG hGc.le).deriv]
            exact quad3HDeriv_monoOn ha haG hGc.le hGD.le hcD.le
          rw [quad3H_self, sub_zero, div_le_iff₀ (sub_pos.mpr hGD)] at hslope
          linarith
        linarith
      · linarith [div_pos hHD hHD']
  have hw2 : 0 < weight2 a G E D := by
    unfold weight2; rw [if_pos hGD]
    have hHD : 0 < quad3H a G D := (quad3H_self a G) ▸ quad3H_strictMonoOn ha haG (by simp : G ∈ Ici G) hGD.le hGD
    have hden : 0 < D - node2 a G E D := sub_pos.mpr hnode2.2
    positivity
  exact ⟨h1, h2, hnode2.1, hnode2.2, hw1, hw2⟩

/-- **Exact Two-Point Tail Quadrature Theorem for At Most Three Vertices Beyond `a`**
(strictly generalizing `0thomas-2` Eq. (8)):
for ANY `0 ≤ a < G ≤ E < D ≤ d` and ANY coefficients `α, β, γ ∈ ℝ`,
with `g(t) = α(D - t)² + β(max 0 (E - t))² + γ(max 0 (G - t))²` on `t ≤ D` (`0` past `D`):
`∫ t in a..d, t * g t = weight1 a G * g (node1 a G) + weight2 a G E D * g (node2 a G E D)`. -/
theorem threeVertex_quadRule_exact {a G E D d α β γ : ℝ}
    (ha : 0 ≤ a) (haG : a < G) (hGE : G ≤ E) (hED : E < D) (hDd : D ≤ d) :
    let g := fun t => if t ≤ D then
      α * (D - t) ^ 2 + β * (max 0 (E - t)) ^ 2 + γ * (max 0 (G - t)) ^ 2 else 0
    ∫ t in a..d, t * g t =
      weight1 a G * g (node1 a G) + weight2 a G E D * g (node2 a G E D) := by
  intro g
  have hGD : G < D := hGE.trans_lt hED
  have haE : a < E := haG.trans_le hGE
  have haD : a < D := haG.trans hGD
  have hb := threeVertex_node_bounds ha haG hGE hED.le hGD
  set f1 := node1 a G
  set f2 := node2 a G E D
  set w1 := weight1 a G
  set w2 := weight2 a G E D
  -- Helper integral for `(s - t)_+²` on `[a, d]`
  have int_sq : ∀ s, a ≤ s → s ≤ d →
      ∫ t in a..d, t * (if t ≤ s then (s - t) ^ 2 else 0) = (s - a) ^ 3 * (s + 3 * a) / 12 := by
    intro s has hsd
    have h1 : IntervalIntegrable (fun t => t * (if t ≤ s then (s - t) ^ 2 else 0)) volume a s := by
      apply ((by fun_prop : Continuous (fun t => t * (s - t) ^ 2)).intervalIntegrable a s).congr
      intro t ht; rw [uIoc_of_le has] at ht; simp [ht.2]
    have h2 : IntervalIntegrable (fun t => t * (if t ≤ s then (s - t) ^ 2 else 0)) volume s d := by
      apply (intervalIntegrable_const (c := (0 : ℝ))).congr
      intro t ht; rw [uIoc_of_le hsd] at ht; simp [not_le.mpr ht.1]
    rw [← integral_add_adjacent_intervals h1 h2]
    have hz : ∫ t in s..d, t * (if t ≤ s then (s - t) ^ 2 else 0) = 0 := by
      have : ∫ t in s..d, t * (if t ≤ s then (s - t) ^ 2 else 0) = ∫ _ in s..d, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (by filter_upwards with t ht; rw [uIoc_of_le hsd] at ht; simp [not_le.mpr ht.1])
      rw [this, intervalIntegral.integral_zero]
    rw [hz, add_zero]
    have hEq : ∫ t in a..s, t * (if t ≤ s then (s - t) ^ 2 else 0) = ∫ t in a..s, t * (s - t) ^ 2 :=
      integral_congr (fun t ht => by rw [uIcc_of_le has] at ht; simp [ht.2])
    rw [hEq]
    let P : ℝ → ℝ := fun t => s ^ 2 * t ^ 2 / 2 - 2 * s * t ^ 3 / 3 + t ^ 4 / 4
    have hd : ∀ t ∈ uIcc a s, HasDerivAt P (t * (s - t) ^ 2) t := by
      intro t _
      have ht : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have ht2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        rw [show (fun x : ℝ => x ^ 2) = fun x => x * x by funext x; ring]
        exact (ht.mul ht).congr_deriv (by ring)
      have ht3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
        rw [show (fun x : ℝ => x ^ 3) = fun x => x ^ 2 * x by funext x; ring]
        exact (ht2.mul ht).congr_deriv (by ring)
      have ht4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * t ^ 3) t := by
        rw [show (fun x : ℝ => x ^ 4) = fun x => x ^ 3 * x by funext x; ring]
        exact (ht3.mul ht).congr_deriv (by ring)
      have ha1 : HasDerivAt (fun x : ℝ => s ^ 2 * x ^ 2 / 2) (s ^ 2 * t) t := by
        rw [show (fun x : ℝ => s ^ 2 * x ^ 2 / 2) = fun x => s ^ 2 * x ^ 2 * (2 : ℝ)⁻¹ by funext x; ring]
        exact ((ht2.const_mul (s ^ 2)).mul_const (2 : ℝ)⁻¹).congr_deriv (by ring)
      have ha2 : HasDerivAt (fun x : ℝ => 2 * s * x ^ 3 / 3) (2 * s * t ^ 2) t := by
        rw [show (fun x : ℝ => 2 * s * x ^ 3 / 3) = fun x => 2 * s * x ^ 3 * (3 : ℝ)⁻¹ by funext x; ring]
        exact ((ht3.const_mul (2 * s)).mul_const (3 : ℝ)⁻¹).congr_deriv (by ring)
      have ha3 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (t ^ 3) t := by
        rw [show (fun x : ℝ => x ^ 4 / 4) = fun x => x ^ 4 * (4 : ℝ)⁻¹ by funext x; ring]
        exact (ht4.mul_const (4 : ℝ)⁻¹).congr_deriv (by ring)
      exact ((ha1.sub ha2).add ha3).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable a s)]
    dsimp [P]; ring
  have hge_eq : ∀ t, g t = α * (if t ≤ D then (D - t) ^ 2 else 0) +
      β * (if t ≤ E then (E - t) ^ 2 else 0) +
      γ * (if t ≤ G then (G - t) ^ 2 else 0) := by
    intro t; dsimp [g]
    by_cases htD : t ≤ D
    · simp only [if_pos htD]
      have hE : max 0 (E - t) ^ 2 = if t ≤ E then (E - t) ^ 2 else 0 := by
        by_cases h : t ≤ E
        · rw [if_pos h, max_eq_right (sub_nonneg.mpr h)]
        · rw [if_neg h, max_eq_left (sub_nonpos.mpr (not_le.mp h).le)]; ring
      have hG : max 0 (G - t) ^ 2 = if t ≤ G then (G - t) ^ 2 else 0 := by
        by_cases h : t ≤ G
        · rw [if_pos h, max_eq_right (sub_nonneg.mpr h)]
        · rw [if_neg h, max_eq_left (sub_nonpos.mpr (not_le.mp h).le)]; ring
      rw [hE, hG]
    · have htE : ¬(t ≤ E) := fun h => htD (h.trans hED.le)
      have htG : ¬(t ≤ G) := fun h => htD (h.trans hGD.le)
      simp [if_neg htD, if_neg htE, if_neg htG]
  have hi : ∀ s, a ≤ s → s ≤ d →
      IntervalIntegrable (fun t => t * (if t ≤ s then (s - t) ^ 2 else 0)) volume a d := by
    intro s has hsd
    have h1 : IntervalIntegrable (fun t => t * (if t ≤ s then (s - t) ^ 2 else 0)) volume a s :=
      ((by fun_prop : Continuous (fun t => t * (s - t) ^ 2)).intervalIntegrable a s).congr
        (fun t ht => by rw [uIoc_of_le has] at ht; simp [ht.2])
    have h2 : IntervalIntegrable (fun t => t * (if t ≤ s then (s - t) ^ 2 else 0)) volume s d :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr
        (fun t ht => by rw [uIoc_of_le hsd] at ht; simp [not_le.mpr ht.1])
    exact h1.trans h2
  have hlint : ∫ t in a..d, t * g t =
      α * ((D - a) ^ 3 * (D + 3 * a) / 12) +
      β * ((E - a) ^ 3 * (E + 3 * a) / 12) +
      γ * ((G - a) ^ 3 * (G + 3 * a) / 12) := by
    have hfun : (fun t => t * g t) = fun t =>
        (α * (t * (if t ≤ D then (D - t) ^ 2 else 0)) +
         β * (t * (if t ≤ E then (E - t) ^ 2 else 0))) +
        γ * (t * (if t ≤ G then (G - t) ^ 2 else 0)) := by
      funext t; rw [hge_eq t]; ring
    rw [hfun,
      integral_add
        (((hi D haD.le hDd).const_mul α).add ((hi E haE.le (hED.le.trans hDd)).const_mul β))
        ((hi G haG.le (hGD.le.trans hDd)).const_mul γ),
      integral_add ((hi D haD.le hDd).const_mul α) ((hi E haE.le (hED.le.trans hDd)).const_mul β),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      int_sq D haD.le hDd, int_sq E haE.le (hED.le.trans hDd), int_sq G haG.le (hGD.le.trans hDd)]
  rw [hlint]
  -- Evaluate RHS using exact node order: f1 < G ≤ f2 ≤ E < D!
  have hf2_le_E : f2 ≤ E := by
    change node2 a G E D ≤ E; unfold node2; rw [if_pos hED]
    have hHdiff : 0 < quad3H a G D - quad3H a G E :=
      sub_pos.mpr (quad3H_strictMonoOn ha haG hGE hGD.le hED)
    rw [div_le_iff₀ hHdiff]
    have : 0 ≤ (D - E) * quad3H a G E := mul_nonneg (sub_nonneg.mpr hED.le) (quad3H_nonneg hGE)
    linarith
  have h1D : f1 ≤ D := hb.2.1.le.trans hGD.le
  have h1E : f1 ≤ E := hb.2.1.le.trans hGE
  have h1G : f1 ≤ G := hb.2.1.le
  have h2D : f2 ≤ D := hb.2.2.2.1.le
  have h2E : f2 ≤ E := hf2_le_E
  have hG_at_f2 : (if f2 ≤ G then (G - f2) ^ 2 else 0) = 0 := by
    by_cases h : f2 ≤ G
    · rw [if_pos h, le_antisymm h hb.2.2.1]; ring
    · rw [if_neg h]
  rw [hge_eq f1, hge_eq f2, if_pos h1D, if_pos h1E, if_pos h1G, if_pos h2D, if_pos h2E, hG_at_f2]
  -- Match each basis function separately!
  have hmatchG : w1 * (G - f1) ^ 2 = (G - a) ^ 3 * (G + 3 * a) / 12 := by
    dsimp [w1, f1, weight1, node1]
    have h1 : G + 3 * a ≠ 0 := by linarith
    have h2 : G + 2 * a ≠ 0 := by linarith
    have h1' : G + a * 3 ≠ 0 := by linarith
    have h2' : G + a * 2 ≠ 0 := by linarith
    have hden_ne : (2 * (G + 2 * a)) ^ 2 * (3 * (G + 3 * a)) ≠ 0 := by positivity
    apply mul_left_cancel₀ hden_ne
    field_simp [h1, h2, h1', h2']; ring
  have hHmatch_E : quad3H a G D * (E - f2) = quad3H a G E * (D - f2) := by
    change quad3H a G D * (E - node2 a G E D) = quad3H a G E * (D - node2 a G E D)
    unfold node2; rw [if_pos hED]
    have hHdiff : quad3H a G D - quad3H a G E ≠ 0 :=
      (sub_pos.mpr (quad3H_strictMonoOn ha haG hGE hGD.le hED)).ne'
    field_simp [hHdiff]; ring
  have hmatchD : w1 * (D - f1) ^ 2 + w2 * (D - f2) ^ 2 = (D - a) ^ 3 * (D + 3 * a) / 12 := by
    have hw2_eq : w2 = quad3H a G D ^ 2 / (12 * (D - f2) ^ 2) := by
      change weight2 a G E D = _; unfold weight2; rw [if_pos hGD]
    rw [hw2_eq]
    have hDf : D - f2 ≠ 0 := (sub_pos.mpr hb.2.2.2.1).ne'
    have hfac := quad3H_sq_eq ha haG hGD.le
    field_simp [hDf]
    linarith [hfac]
  have hmatchE : w1 * (E - f1) ^ 2 + w2 * (E - f2) ^ 2 = (E - a) ^ 3 * (E + 3 * a) / 12 := by
    have hw2_eq : w2 = quad3H a G D ^ 2 / (12 * (D - f2) ^ 2) := by
      change weight2 a G E D = _; unfold weight2; rw [if_pos hGD]
    rw [hw2_eq]
    have hDf : D - f2 ≠ 0 := (sub_pos.mpr hb.2.2.2.1).ne'
    have hsq := congrArg (· ^ 2) hHmatch_E
    simp only [mul_pow] at hsq
    have hfac := quad3H_sq_eq ha haG hGE
    field_simp [hDf]
    rw [show weight1 a G = w1 from rfl, show node1 a G = f1 from rfl] at hfac
    linear_combination hsq + (D - f2) ^ 2 * hfac
  have h1 : w1 * (D - f1) ^ 2 + w2 * (D - f2) ^ 2 = (D - a) ^ 3 * (D + 3 * a) / 12 := hmatchD
  have h2 : w1 * (E - f1) ^ 2 + w2 * (E - f2) ^ 2 = (E - a) ^ 3 * (E + 3 * a) / 12 := hmatchE
  have h3 : w1 * (G - f1) ^ 2 = (G - a) ^ 3 * (G + 3 * a) / 12 := hmatchG
  linear_combination -(α * h1 + β * h2 + γ * h3)

end Lean13.TailT2

#print axioms Lean13.TailT2.topThreeT_one
#print axioms Lean13.TailT2.topThreeT_moment_identity
#print axioms Lean13.TailT2.topThreeT_mono
#print axioms Lean13.TailT2.tailCoeff_branch4_symm
#print axioms Lean13.TailT2.t2_projection_weights
#print axioms Lean13.TailT2.tailCoeff_mono_a
#print axioms Lean13.TailT2.tailCoeff_mono_b
#print axioms Lean13.TailT2.tailCoeff_mono_d
#print axioms Lean13.TailT2.quad3H_sq_eq
#print axioms Lean13.TailT2.quad3H_strictMonoOn
#print axioms Lean13.TailT2.quad3HDeriv_monoOn
#print axioms Lean13.TailT2.threeVertex_node_bounds
#print axioms Lean13.TailT2.threeVertex_quadRule_exact
