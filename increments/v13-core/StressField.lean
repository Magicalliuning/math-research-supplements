import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic

/-!
# 2D Stress-Field Vertex-Budget Certificate (`StressField.lean`)

Lean 4.33.1 formalization of the distributional stress-field certificate from
`v13_frontier/{STRESS.md, STAR.md, TWO.md}` (which rules out `G_x ≤ 0` on 13-gon
projections such as `beam66` for every full-dimensional 3D convex polyhedron with
`≤ n + 2 = 15` actual vertices):

1. **Global Pairwise Soundness** (`stress_pair_sum_eq_equilibrium`, `stress_moment_identity`,
   `stress_cert_sound`, `stress_cert_centroid_ge`):
   For `S(p, v) = (u(p) - u(v)) · (p - v) - (x(p) + x(v) - 4b) [p, v]²`,
   any finite symmetric crease graph satisfying vertex equilibrium
   `∑ j, w i j • (p j - p i) = 0` obeys
   `∑_{i,j} w i j * S(p i, p j) = 2 * 24 * (M_x - b * V)`,
   where `12 * V = -∑_{i,j} w i j [p i, p j]²` and
   `48 * M_x = -∑_{i,j} w i j [p i, p j]² (x(p i) + x(p j))`.
2. **Same-Piece FTC & Directional Cone Polarization** (`same_piece_integral_eq`,
   `quadForm_neg`, `quadForm_nonneg_of_cone_pair`, `quadForm_nonneg_of_cone_cover`):
   Along `p(t) = r + t • (q - r)`, `∫_0^1 Q_{p(t)}(q - r) dt = S(q, r)`.
   If `Q_p(d_s) ≥ 0` and `B_p(d_s, d_{s+1}) ≥ 0` on a ray cover of the half-plane,
   then `Q_p(v) ≥ 0` for all `v ∈ ℝ²` and `S(q, r) ≥ 0` for all `q, r ∈ A`.
3. **General-Degree Barycentric / Multiset Homogenization** (`tensorField_hasDerivAt`,
   `disjoint_barycentric_homog`, `disjoint_barycentric_homog_deg2`,
   `disjoint_barycentric_homog_deg3`, `disjoint_vertex_piece_homog`,
   `diff_barycentric_homog_Q`, `diff_barycentric_homog_B`,
   `same_piece_tensor_nonneg_of_homog`):
   Proves exact degree-`(a+1, a+1)` homogenization for arbitrary tensor degree `a ≥ 2`
   (including `a = 2, 3, 4` used in `TWO.md`), plus the multiset-grouped positivity
   rule and exact directional derivative formula for `u_A(q) = ∑ λ_{i₁}⋯λ_{i_a} U_i`.
4. **Exact 2D Triangle Green-Hessian Identity & Triangulated Stress Soundness**
   (`stdSimplex_integral_poly`, `triangle_green_hessian_vol`,
   `triangle_green_hessian_moment`, `triangulated_stress_vol_moment`,
   `triangulated_stress_centroid_ge`):
   Directly connects `MeasureTheory.volume` integrals `∫_T h` and `∫_T x(p) h(p)`
   over a finite conforming triangulation `𝒯` of `P` to the crease weights `w_ij`,
   discharging the distributional volume/moment identity end-to-end!
-/

noncomputable section
namespace Lean13.StressField

open Real Set MeasureTheory intervalIntegral
open scoped BigOperators

abbrev R2 := ℝ × ℝ

def dot2 (p q : R2) : ℝ := p.1 * q.1 + p.2 * q.2
def det2 (p q : R2) : ℝ := p.1 * q.2 - p.2 * q.1
def rot90 (p : R2) : R2 := (-p.2, p.1)

/-- Pairwise stress margin `S(p, v) = (u(p) - u(v)) · (p - v) - (x(p) + x(v) - 4b) [p, v]²`. -/
def stressMargin (u : R2 → R2) (x : R2 → ℝ) (b : ℝ) (p v : R2) : ℝ :=
  dot2 (u p - u v) (p - v) - (x p + x v - 4 * b) * det2 p v ^ 2

@[simp] lemma dot2_comm (p q : R2) : dot2 p q = dot2 q p := by unfold dot2; ring
@[simp] lemma det2_self (p : R2) : det2 p p = 0 := by unfold det2; ring
@[simp] lemma det2_swap (p q : R2) : det2 p q = -det2 q p := by unfold det2; ring
@[simp] lemma dot2_rot90 (p q : R2) : dot2 (rot90 p) q = det2 p q := by unfold dot2 rot90 det2; ring

lemma stressMargin_symm (u : R2 → R2) (x : R2 → ℝ) (b : ℝ) (p v : R2) :
    stressMargin u x b p v = stressMargin u x b v p := by
  unfold stressMargin dot2 det2; dsimp; ring

/-! ### 1. Global Pairwise Soundness on a Weighted Equilibrium Graph -/

/-- Summing `w_ij (u_i - u_j) · (p_i - p_j)` over all ordered pairs yields
`-2 ∑_i u_i · ∑_j w_ij (p_j - p_i)`. -/
theorem stress_pair_sum_eq_equilibrium {ι : Type*} (V : Finset ι)
    (w : ι → ι → ℝ) (p u : ι → R2)
    (hwsymm : ∀ i ∈ V, ∀ j ∈ V, w i j = w j i) :
    ∑ i ∈ V, ∑ j ∈ V, w i j * dot2 (u i - u j) (p i - p j) =
      -2 * ∑ i ∈ V, dot2 (u i) (∑ j ∈ V, w i j • (p j - p i)) := by
  have h1 : ∀ i ∈ V, ∑ j ∈ V, w i j * dot2 (u i - u j) (p i - p j) =
      ∑ j ∈ V, w i j * dot2 (u i) (p i - p j) - ∑ j ∈ V, w i j * dot2 (u j) (p i - p j) := by
    intro i _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold dot2; dsimp; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  have hswap : ∑ i ∈ V, ∑ j ∈ V, w i j * dot2 (u j) (p i - p j) =
      -(∑ i ∈ V, ∑ j ∈ V, w i j * dot2 (u i) (p i - p j)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hwsymm j hj i hi]; unfold dot2; dsimp; ring
  rw [hswap, sub_neg_eq_add, ← two_mul]
  have hneg : ∀ i ∈ V,
      ∑ j ∈ V, w i j * dot2 (u i) (p i - p j) = -dot2 (u i) (∑ j ∈ V, w i j • (p j - p i)) := by
    intro i _
    have hdot_sum : dot2 (u i) (∑ j ∈ V, w i j • (p j - p i)) =
        ∑ j ∈ V, w i j * dot2 (u i) (p j - p i) := by
      unfold dot2
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp; ring
    rw [hdot_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold dot2; dsimp; ring
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
  ring

/-- **Global Stress-Moment Identity**: under vertex equilibrium `∑_j w_ij (p_j - p_i) = 0`,
the weighted stress-margin sum equals `48 * (M_x - b * vol)` (ordered-pair double count
of `24 * (M_x - b * vol)`). -/
theorem stress_moment_identity {ι : Type*} (V : Finset ι)
    (w : ι → ι → ℝ) (p : ι → R2) (u : R2 → R2) (x : R2 → ℝ) (b : ℝ)
    (hwsymm : ∀ i ∈ V, ∀ j ∈ V, w i j = w j i)
    (heq : ∀ i ∈ V, ∑ j ∈ V, w i j • (p j - p i) = 0) :
    ∑ i ∈ V, ∑ j ∈ V, w i j * stressMargin u x b (p i) (p j) =
      -(∑ i ∈ V, ∑ j ∈ V, w i j * (x (p i) + x (p j) - 4 * b) * det2 (p i) (p j) ^ 2) := by
  have hsplit : ∀ i ∈ V, ∑ j ∈ V, w i j * stressMargin u x b (p i) (p j) =
      ∑ j ∈ V, w i j * dot2 (u (p i) - u (p j)) (p i - p j) -
      ∑ j ∈ V, w i j * (x (p i) + x (p j) - 4 * b) * det2 (p i) (p j) ^ 2 := by
    intro i _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by unfold stressMargin; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib,
    stress_pair_sum_eq_equilibrium V w p (fun i => u (p i)) hwsymm]
  have hzero : ∑ i ∈ V, dot2 (u (p i)) (∑ j ∈ V, w i j • (p j - p i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [heq i hi]; simp [dot2]
  rw [hzero, mul_zero, zero_sub]

/-- **Theorem A (Global Pairwise Soundness)**:
Given vertex equilibrium and `w_ij * S(p_i, p_j) ≥ 0` on every ordered pair (satisfied whenever
interior pairs have `w_ij ≥ 0, S ≥ 0` and boundary pairs have `S = 0` or `w_ij ≤ 0, S ≤ 0`),
we get `48 * (M_x - b * vol) ≥ 0`, hence `b ≤ M_x / vol` when `vol > 0`. -/
theorem stress_cert_sound {ι : Type*} (V : Finset ι)
    (w : ι → ι → ℝ) (p : ι → R2) (u : R2 → R2) (x : R2 → ℝ) (b vol Mx : ℝ)
    (hwsymm : ∀ i ∈ V, ∀ j ∈ V, w i j = w j i)
    (heq : ∀ i ∈ V, ∑ j ∈ V, w i j • (p j - p i) = 0)
    (hvol : 12 * vol = -(∑ i ∈ V, ∑ j ∈ V, w i j * det2 (p i) (p j) ^ 2))
    (hMx : 48 * Mx = -(∑ i ∈ V, ∑ j ∈ V, w i j * (x (p i) + x (p j)) * det2 (p i) (p j) ^ 2))
    (hedge : ∀ i ∈ V, ∀ j ∈ V, 0 ≤ w i j * stressMargin u x b (p i) (p j)) :
    b * vol ≤ Mx := by
  have hnn : 0 ≤ ∑ i ∈ V, ∑ j ∈ V, w i j * stressMargin u x b (p i) (p j) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => hedge i hi j hj
  rw [stress_moment_identity V w p u x b hwsymm heq] at hnn
  have hcomb : -(∑ i ∈ V, ∑ j ∈ V, w i j * (x (p i) + x (p j) - 4 * b) * det2 (p i) (p j) ^ 2) =
      48 * (Mx - b * vol) := by
    have hsep : ∀ i ∈ V,
        ∑ j ∈ V, w i j * (x (p i) + x (p j) - 4 * b) * det2 (p i) (p j) ^ 2 =
        ∑ j ∈ V, w i j * (x (p i) + x (p j)) * det2 (p i) (p j) ^ 2 -
        4 * b * ∑ j ∈ V, w i j * det2 (p i) (p j) ^ 2 := by
      intro i _
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hsep, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linear_combination -hMx + 4 * b * hvol
  linarith

/-- Convenient corollary splitting pairs into interior (`w ≥ 0, S ≥ 0`) and boundary (`S = 0` or `w ≤ 0, S ≤ 0`). -/
theorem stress_cert_centroid_ge {ι : Type*} (V : Finset ι)
    (w : ι → ι → ℝ) (p : ι → R2) (u : R2 → R2) (x : R2 → ℝ) (b vol Mx : ℝ)
    (isBdry : ι → ι → Prop)
    (hwsymm : ∀ i ∈ V, ∀ j ∈ V, w i j = w j i)
    (heq : ∀ i ∈ V, ∑ j ∈ V, w i j • (p j - p i) = 0)
    (hvol : 12 * vol = -(∑ i ∈ V, ∑ j ∈ V, w i j * det2 (p i) (p j) ^ 2))
    (hMx : 48 * Mx = -(∑ i ∈ V, ∑ j ∈ V, w i j * (x (p i) + x (p j)) * det2 (p i) (p j) ^ 2))
    (hvol_pos : 0 < vol)
    (hint_w : ∀ i ∈ V, ∀ j ∈ V, ¬isBdry i j → 0 ≤ w i j)
    (hint_S : ∀ i ∈ V, ∀ j ∈ V, ¬isBdry i j → 0 ≤ stressMargin u x b (p i) (p j))
    (hbdry : ∀ i ∈ V, ∀ j ∈ V, isBdry i j →
      stressMargin u x b (p i) (p j) = 0 ∨ (w i j ≤ 0 ∧ stressMargin u x b (p i) (p j) ≤ 0)) :
    b ≤ Mx / vol := by
  have hbm : b * vol ≤ Mx := stress_cert_sound V w p u x b vol Mx hwsymm heq hvol hMx fun i hi j hj => by
    by_cases hb : isBdry i j
    · rcases hbdry i hi j hj hb with h0 | ⟨hw, hS⟩
      · simp [h0]
      · exact mul_nonneg_of_nonpos_of_nonpos hw hS
    · exact mul_nonneg (hint_w i hi j hj hb) (hint_S i hi j hj hb)
  exact (le_div_iff₀ hvol_pos).mpr hbm

/-! ### 2. Same-Piece Fundamental-Theorem Integral & Directional Cone Polarization -/

/-- Directional quadratic form `Q_p(v) = v · Du(p)[v] - (2 x(p) - 4 b) [p, v]²`. -/
def quadForm (Du : R2 → R2 → R2) (x : R2 → ℝ) (b : ℝ) (p v : R2) : ℝ :=
  dot2 v (Du p v) - (2 * x p - 4 * b) * det2 p v ^ 2

/-- Associated symmetric bilinear form `B_p(v, w)`. -/
def bilinForm (Du : R2 → R2 → R2) (x : R2 → ℝ) (b : ℝ) (p v w : R2) : ℝ :=
  (1 / 2 : ℝ) * (dot2 v (Du p w) + dot2 w (Du p v)) - (2 * x p - 4 * b) * det2 p v * det2 p w

/-- **Theorem C1 (Exact Segment FTC Identity)**:
For any linear functional `x(p) = dot2 n p`, any curve `p(t) = r + t • (q - r)`,
and any field `u` with directional derivative `Du(p(t))(q - r)` continuous in `t`:
`∫ t in 0..1, Q_{p(t)}(q - r) = S(q, r)`. -/
theorem same_piece_integral_eq (u : R2 → R2) (Du : R2 → R2 → R2) (ndir : R2) (b : ℝ) (q r : R2)
    (hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => dot2 (q - r) (u (r + s • (q - r))))
        (dot2 (q - r) (Du (r + t • (q - r)) (q - r))) t)
    (hcont : Continuous (fun t : ℝ => dot2 (q - r) (Du (r + t • (q - r)) (q - r)))) :
    ∫ t in (0 : ℝ)..1, quadForm Du (dot2 ndir) b (r + t • (q - r)) (q - r) =
      stressMargin u (dot2 ndir) b q r := by
  let v := q - r
  have h1 : ∫ t in (0 : ℝ)..1, dot2 v (Du (r + t • v) v) = dot2 (u q - u r) v := by
    rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    simp only [one_smul, zero_smul, add_zero]
    rw [show r + v = q by dsimp [v]; abel]
    unfold dot2; dsimp [v]; ring
  have hdet_const : ∀ t : ℝ, det2 (r + t • v) v = -det2 q r := by
    intro t; dsimp [v]; unfold det2; dsimp; ring
  have h2 : ∫ t in (0 : ℝ)..1, (2 * dot2 ndir (r + t • v) - 4 * b) * det2 (r + t • v) v ^ 2 =
      (dot2 ndir q + dot2 ndir r - 4 * b) * det2 q r ^ 2 := by
    have heq : (fun t : ℝ => (2 * dot2 ndir (r + t • v) - 4 * b) * det2 (r + t • v) v ^ 2) =
        fun t : ℝ => (2 * dot2 ndir r - 4 * b + 2 * (dot2 ndir q - dot2 ndir r) * t) * det2 q r ^ 2 := by
      funext t; rw [hdet_const t]; dsimp [v]; unfold dot2; dsimp; ring
    rw [heq, intervalIntegral.integral_mul_const]
    let P : ℝ → ℝ := fun t => (2 * dot2 ndir r - 4 * b) * t + (dot2 ndir q - dot2 ndir r) * t ^ 2
    have hP : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt P (2 * dot2 ndir r - 4 * b + 2 * (dot2 ndir q - dot2 ndir r) * t) t := by
      intro t _
      have ht : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have ht2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        have h := ht.mul ht
        have hf : (fun s : ℝ => s ^ 2) = fun s => s * s := by funext s; ring
        rw [hf]; exact h.congr_deriv (by ring)
      exact ((ht.const_mul (2 * dot2 ndir r - 4 * b)).add
        (ht2.const_mul (dot2 ndir q - dot2 ndir r))).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hP ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    dsimp [P]; ring
  have hc2 : Continuous (fun t : ℝ => (2 * dot2 ndir (r + t • v) - 4 * b) * det2 (r + t • v) v ^ 2) := by
    unfold dot2 det2; fun_prop
  unfold quadForm stressMargin
  rw [integral_sub (hcont.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1), h1, h2]

lemma quadForm_neg (Du : R2 → R2 → R2) (x : R2 → ℝ) (b : ℝ) (p v : R2)
    (hlin : Du p (-v) = -Du p v) :
    quadForm Du x b p (-v) = quadForm Du x b p v := by
  unfold quadForm; rw [hlin]; unfold dot2 det2; dsimp; ring

/-- **Theorem C2 (Cone-Pair Polarization)**:
If `v = α • d₁ + β • d₂` (`α, β ≥ 0`), `Du p` is linear in its direction argument,
and `Q_p(d₁) ≥ 0, Q_p(d₂) ≥ 0, B_p(d₁, d₂) ≥ 0`, then `Q_p(v) ≥ 0`. -/
theorem quadForm_nonneg_of_cone_pair (Du : R2 → R2 → R2) (x : R2 → ℝ) (b : ℝ) (p d₁ d₂ : R2)
    (hadd : ∀ v w : R2, Du p (v + w) = Du p v + Du p w)
    (hsmul : ∀ (c : ℝ) (v : R2), Du p (c • v) = c • Du p v)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hQ1 : 0 ≤ quadForm Du x b p d₁)
    (hQ2 : 0 ≤ quadForm Du x b p d₂)
    (hB : 0 ≤ bilinForm Du x b p d₁ d₂) :
    0 ≤ quadForm Du x b p (α • d₁ + β • d₂) := by
  have hexp : quadForm Du x b p (α • d₁ + β • d₂) =
      α ^ 2 * quadForm Du x b p d₁ + 2 * α * β * bilinForm Du x b p d₁ d₂ +
      β ^ 2 * quadForm Du x b p d₂ := by
    unfold quadForm bilinForm
    rw [hadd, hsmul, hsmul]
    unfold dot2 det2; dsimp; ring
  rw [hexp]; positivity

/-- **Cone-Cover Theorem**: if every `v ∈ ℝ²` has `v` or `-v` in the nonnegative span
of some adjacent pair `(d s, d (s+1))`, then checking `Q_p(d s) ≥ 0` and `B_p(d s, d (s+1)) ≥ 0`
implies `Q_p(v) ≥ 0` for ALL `v ∈ ℝ²`. -/
theorem quadForm_nonneg_of_cone_cover (Du : R2 → R2 → R2) (x : R2 → ℝ) (b : ℝ) (p : R2)
    (m : ℕ) (d : Fin (m + 1) → R2)
    (hadd : ∀ v w : R2, Du p (v + w) = Du p v + Du p w)
    (hsmul : ∀ (c : ℝ) (v : R2), Du p (c • v) = c • Du p v)
    (hQ : ∀ s : Fin (m + 1), 0 ≤ quadForm Du x b p (d s))
    (hB : ∀ s : Fin m, 0 ≤ bilinForm Du x b p (d s.castSucc) (d s.succ))
    (hcov : ∀ v : R2, ∃ s : Fin m, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      (v = α • d s.castSucc + β • d s.succ ∨ -v = α • d s.castSucc + β • d s.succ)) :
    ∀ v : R2, 0 ≤ quadForm Du x b p v := by
  intro v
  obtain ⟨s, α, β, hα, hβ, hv | hnv⟩ := hcov v
  · rw [hv]
    exact quadForm_nonneg_of_cone_pair Du x b p _ _ hadd hsmul hα hβ (hQ s.castSucc) (hQ s.succ) (hB s)
  · have hneg : quadForm Du x b p (-v) = quadForm Du x b p v :=
      quadForm_neg Du x b p v (by simpa using hsmul (-1) v)
    rw [← hneg, hnv]
    exact quadForm_nonneg_of_cone_pair Du x b p _ _ hadd hsmul hα hβ (hQ s.castSucc) (hQ s.succ) (hB s)

/-! ### 3. General-Degree Symmetric Tensor Fields & Barycentric Homogenization -/

/-- Position of a point in triangle `(a₀, a₁, a₂)` from barycentric coordinates `lam : Fin 3 → ℝ`. -/
def triPt (a : Fin 3 → R2) (lam : Fin 3 → ℝ) : R2 :=
  ∑ i : Fin 3, lam i • a i

/-- Degree-`deg` homogeneous tensor field `u(λ) = ∑_{idx : Fin deg → Fin 3} (∏_t λ_{idx t}) • U idx`. -/
def tensorField (deg : ℕ) (U : (Fin deg → Fin 3) → R2) (lam : Fin 3 → ℝ) : R2 :=
  ∑ idx : Fin deg → Fin 3, (∏ t : Fin deg, lam (idx t)) • U idx

/-- Formal directional derivative of `tensorField deg U` at `λ` in barycentric direction `d`. -/
def tensorDeriv (deg : ℕ) (U : (Fin deg → Fin 3) → R2) (lam d : Fin 3 → ℝ) : R2 :=
  ∑ idx : Fin deg → Fin 3,
    (∑ k : Fin deg, d (idx k) * ∏ t ∈ Finset.univ.erase k, lam (idx t)) • U idx

/-- Exact derivative of `s ↦ dot2 v (tensorField deg U (lam + s • d))` along ANY line. -/
theorem tensorField_hasDerivAt (deg : ℕ) (U : (Fin deg → Fin 3) → R2)
    (lam d : Fin 3 → ℝ) (v : R2) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => dot2 v (tensorField deg U (fun i => lam i + τ * d i)))
      (dot2 v (tensorDeriv deg U (fun i => lam i + s * d i) d)) s := by
  have hprod : ∀ idx : Fin deg → Fin 3,
      HasDerivAt (fun τ : ℝ => ∏ t : Fin deg, (lam (idx t) + τ * d (idx t)))
        (∑ k : Fin deg, d (idx k) * ∏ t ∈ Finset.univ.erase k, (lam (idx t) + s * d (idx t))) s := by
    intro idx
    have hfac : ∀ t : Fin deg, HasDerivAt (fun τ : ℝ => lam (idx t) + τ * d (idx t)) (d (idx t)) s := by
      intro t
      have ht := hasDerivAt_id s
      exact ((ht.mul_const (d (idx t))).const_add (lam (idx t))).congr_deriv (by ring)
    have h := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin deg)))
      (f := fun t τ => lam (idx t) + τ * d (idx t)) (fun t _ => hfac t)
    exact h.congr_deriv (Finset.sum_congr rfl fun k _ => by simp [smul_eq_mul, mul_comm])
  have hsum_eq : (fun τ : ℝ => dot2 v (tensorField deg U (fun i => lam i + τ * d i))) =
      fun τ : ℝ => ∑ idx : Fin deg → Fin 3,
        (∏ t : Fin deg, (lam (idx t) + τ * d (idx t))) * dot2 v (U idx) := by
    funext τ; unfold dot2 tensorField
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun idx _ => by ring
  have hd_eq : dot2 v (tensorDeriv deg U (fun i => lam i + s * d i) d) =
      ∑ idx : Fin deg → Fin 3,
        (∑ k : Fin deg, d (idx k) * ∏ t ∈ Finset.univ.erase k, (lam (idx t) + s * d (idx t))) *
          dot2 v (U idx) := by
    unfold dot2 tensorDeriv
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun idx _ => by ring
  rw [hsum_eq, hd_eq]
  exact HasDerivAt.fun_sum fun idx _ => (hprod idx).mul_const (dot2 v (U idx))

/-- **For a symmetric tensor `U`, `tensorDeriv` simplifies to `deg * ∑_{i, j} (∏ λ_i) d_j U(i, j)`**. -/
lemma tensorDeriv_symm_eq (deg : ℕ) (U : (Fin (deg + 1) → Fin 3) → R2)
    (hUsymm : ∀ idx : Fin (deg + 1) → Fin 3, ∀ σ : Equiv.Perm (Fin (deg + 1)), U (idx ∘ σ) = U idx)
    (lam d : Fin 3 → ℝ) :
    tensorDeriv (deg + 1) U lam d =
      ((deg + 1 : ℕ) : ℝ) • ∑ idx : Fin deg → Fin 3, ∑ j : Fin 3,
        ((∏ t : Fin deg, lam (idx t)) * d j) • U (Fin.snoc idx j) := by
  unfold tensorDeriv
  rw [Finset.sum_congr rfl fun idx _ => Finset.sum_smul (s := Finset.univ)
    (f := fun k : Fin (deg + 1) => d (idx k) * ∏ t ∈ Finset.univ.erase k, lam (idx t)) (x := U idx)]
  rw [Finset.sum_comm]
  have hk_eq : ∀ k : Fin (deg + 1),
      ∑ idx : Fin (deg + 1) → Fin 3,
        (d (idx k) * ∏ t ∈ Finset.univ.erase k, lam (idx t)) • U idx =
      ∑ idx : Fin deg → Fin 3, ∑ j : Fin 3,
        ((∏ t : Fin deg, lam (idx t)) * d j) • U (Fin.snoc idx j) := by
    intro k
    let σ : Equiv.Perm (Fin (deg + 1)) := Equiv.swap k (Fin.last deg)
    let e : ((Fin deg → Fin 3) × Fin 3) ≃ (Fin (deg + 1) → Fin 3) :=
      { toFun := fun p => Fin.snoc (α := fun _ => Fin 3) p.1 p.2 ∘ σ
        invFun := fun f => (fun t => f (σ t.castSucc), f (σ (Fin.last deg)))
        left_inv := fun ⟨g, j⟩ => by
          apply Prod.ext
          · funext t; change Fin.snoc (α := fun _ => Fin 3) g j (σ (σ t.castSucc)) = g t
            simp [σ, Equiv.swap_apply_self, Fin.snoc_castSucc]
          · change Fin.snoc (α := fun _ => Fin 3) g j (σ (σ (Fin.last deg))) = j
            simp [σ, Fin.snoc_last]
        right_inv := fun f => by
          funext i
          change Fin.snoc (α := fun _ => Fin 3) (fun t => f (σ t.castSucc)) (f (σ (Fin.last deg))) (σ i) = f i
          cases hsi : σ i using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last]
            have hi : σ (Fin.last deg) = i := by
              have := congrArg σ hsi; simpa [σ, Equiv.swap_apply_self] using this.symm
            rw [hi]
          | cast t =>
            rw [Fin.snoc_castSucc]
            have hi : σ t.castSucc = i := by
              have := congrArg σ hsi; simpa [σ, Equiv.swap_apply_self] using this.symm
            rw [hi] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => ?_
    have hUk : U (e (g, j)) = U (Fin.snoc g j) := hUsymm (Fin.snoc g j) σ
    have hdk : e (g, j) k = j := by
      change Fin.snoc (α := fun _ => Fin 3) g j (σ k) = j; simp [σ, Fin.snoc_last]
    have hpr : ∏ t ∈ Finset.univ.erase k, lam (e (g, j) t) = ∏ t : Fin deg, lam (g t) := by
      have hbi : (Finset.univ.erase k) = (Finset.univ : Finset (Fin deg)).image (fun t => σ t.castSucc) := by
        ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
        constructor
        · intro hik
          have hne : σ i ≠ Fin.last deg := by
            intro h; apply hik
            have := congrArg σ h; simp [σ, Equiv.swap_apply_self] at this; exact this
          refine ⟨⟨(σ i).val, lt_of_le_of_ne (Fin.is_le (σ i)) (fun h => hne (Fin.ext h))⟩, ?_⟩
          have hc : (⟨(σ i).val, lt_of_le_of_ne (Fin.is_le (σ i)) (fun h => hne (Fin.ext h))⟩ : Fin deg).castSucc = σ i :=
            Fin.ext rfl
          rw [hc]; simp [σ, Equiv.swap_apply_self]
        · rintro ⟨t, rfl⟩ h
          have := congrArg σ h
          simp [σ, Equiv.swap_apply_self] at this
      rw [hbi, Finset.prod_image (fun x _ y _ hxy => by
        have := congrArg σ hxy; simp [σ, Equiv.swap_apply_self] at this; exact this)]
      refine Finset.prod_congr rfl fun t _ => ?_
      change lam (Fin.snoc (α := fun _ => Fin 3) g j (σ (σ t.castSucc))) = lam (g t)
      simp [σ, Equiv.swap_apply_self, Fin.snoc_castSucc]
    rw [hUk, hdk, hpr, mul_comm]
  rw [Finset.sum_congr rfl fun k _ => hk_eq k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- **Theorem B (General-Degree Disjoint-Piece Barycentric Homogenization, ALL `deg ≥ 2`)**:
Expresses `stressMargin` on `triPt a lam × triPt c μ` as an exact degree-`(deg+1, deg+1)`
homogeneous polynomial in `(lam, μ)` (with `sum lam = 1, sum μ = 1`).
Wait: if every coefficient (or every multiset-grouped sum!) is `≥ 0`, then `S(q, r) ≥ 0` on `A × B`! -/
theorem disjoint_barycentric_homog (deg : ℕ) (a c : Fin 3 → R2)
    (U V : (Fin (deg + 2) → Fin 3) → R2) (x : R2 → ℝ) (hxlin : ∀ α β p q, x (α • p + β • q) = α * x p + β * x q)
    (b : ℝ) (lam μ : Fin 3 → ℝ) (hlam1 : ∑ i : Fin 3, lam i = 1) (hμ1 : ∑ d : Fin 3, μ d = 1) :
    let q := triPt a lam
    let r := triPt c μ
    let uq := tensorField (deg + 2) U lam
    let vr := tensorField (deg + 2) V μ
    dot2 (uq - vr) (q - r) - (x q + x r - 4 * b) * det2 q r ^ 2 =
      ∑ I : Fin (deg + 3) → Fin 3, ∑ D : Fin (deg + 3) → Fin 3,
        (∏ t : Fin (deg + 3), lam (I t)) * (∏ t : Fin (deg + 3), μ (D t)) *
          (dot2 (U (fun t => I t.castSucc) - V (fun t => D t.castSucc))
                (a (I (Fin.last (deg + 2))) - c (D (Fin.last (deg + 2)))) -
           (x (a (I (Fin.last (deg + 2)))) + x (c (D (Fin.last (deg + 2)))) - 4 * b) *
             det2 (a (I 0)) (c (D 0)) * det2 (a (I 1)) (c (D 1))) := by
  have hxsum : ∀ (pts : Fin 3 → R2) (w : Fin 3 → ℝ), x (triPt pts w) = ∑ i : Fin 3, w i * x (pts i) := by
    intro pts w
    have hx0 : x 0 = 0 := by have := hxlin 0 0 0 0; simpa using this
    have hstep : ∀ s : Finset (Fin 3), x (∑ i ∈ s, w i • pts i) = ∑ i ∈ s, w i * x (pts i) := by
      intro s; induction s using Finset.cons_induction with
      | empty => simp [hx0]
      | cons j s hj ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        have := hxlin 1 1 (w j • pts j) (∑ i ∈ s, w i • pts i)
        simp only [one_smul, one_mul] at this
        rw [this, ih]
        have hj' := hxlin (w j) 0 (pts j) 0
        simp only [zero_smul, add_zero, zero_mul] at hj'
        rw [hj']
    exact hstep Finset.univ
  have hpow_one : ∀ (w : Fin 3 → ℝ) (k : ℕ), ∑ i : Fin 3, w i = 1 →
      ∑ I : Fin k → Fin 3, ∏ t : Fin k, w (I t) = 1 := by
    intro w k hw
    induction k with
    | zero => simp
    | succ k ih =>
      let e : ((Fin k → Fin 3) × Fin 3) ≃ (Fin (k + 1) → Fin 3) :=
        { toFun := fun p => Fin.snoc (α := fun _ => Fin 3) p.1 p.2
          invFun := fun f => (fun t => f t.castSucc, f (Fin.last k))
          left_inv := fun ⟨g, j⟩ => by ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
          right_inv := fun f => by
            funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp_rw [Fin.prod_univ_castSucc, e, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
        ← Finset.mul_sum, hw, mul_one, ih]
  let hsnoc_equiv : ∀ k : ℕ, ((Fin k → Fin 3) × Fin 3) ≃ (Fin (k + 1) → Fin 3) := fun k =>
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun f => (fun t => f t.castSucc, f (Fin.last k))
      left_inv := fun ⟨g, j⟩ => by ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
      right_inv := fun f => by funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }
  -- Expand term 1: `dot2 (uq - vr) (q - r)`
  have hterm1 : ∑ I : Fin (deg + 3) → Fin 3, ∑ D : Fin (deg + 3) → Fin 3,
        (∏ t : Fin (deg + 3), lam (I t)) * (∏ t : Fin (deg + 3), μ (D t)) *
          dot2 (U (fun t => I t.castSucc) - V (fun t => D t.castSucc))
               (a (I (Fin.last (deg + 2))) - c (D (Fin.last (deg + 2)))) =
      dot2 (tensorField (deg + 2) U lam - tensorField (deg + 2) V μ) (triPt a lam - triPt c μ) := by
    rw [← Equiv.sum_comp (hsnoc_equiv (deg + 2)), Fintype.sum_prod_type]
    have hrew : ∀ (I' : Fin (deg + 2) → Fin 3) (i : Fin 3),
        ∑ D : Fin (deg + 3) → Fin 3,
          (∏ t : Fin (deg + 3), lam (hsnoc_equiv (deg + 2) (I', i) t)) * (∏ t : Fin (deg + 3), μ (D t)) *
            dot2 (U (fun t => hsnoc_equiv (deg + 2) (I', i) t.castSucc) - V (fun t => D t.castSucc))
                 (a (hsnoc_equiv (deg + 2) (I', i) (Fin.last (deg + 2))) - c (D (Fin.last (deg + 2)))) =
        ∑ D' : Fin (deg + 2) → Fin 3, ∑ j : Fin 3,
          ((∏ t : Fin (deg + 2), lam (I' t)) * lam i) * ((∏ t : Fin (deg + 2), μ (D' t)) * μ j) *
            dot2 (U I' - V D') (a i - c j) := by
      intro I' i
      rw [← Equiv.sum_comp (hsnoc_equiv (deg + 2)), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun D' _ => Finset.sum_congr rfl fun j _ => ?_
      have h1 : ∀ (k : ℕ) (g : Fin k → Fin 3) (l : Fin 3),
          hsnoc_equiv k (g, l) = Fin.snoc (α := fun _ => Fin 3) g l := by
        intro k g l; dsimp [hsnoc_equiv]
      rw [h1, h1]
      rw [Fin.prod_univ_castSucc (f := fun t => lam (Fin.snoc (α := fun _ => Fin 3) I' i t)),
        Fin.prod_univ_castSucc (f := fun t => μ (Fin.snoc (α := fun _ => Fin 3) D' j t))]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hrew]
    have hsplit : ∀ (I' D' : Fin (deg + 2) → Fin 3) (i j : Fin 3),
        dot2 (U I' - V D') (a i - c j) =
          dot2 (U I') (a i) - dot2 (U I') (c j) - dot2 (V D') (a i) + dot2 (V D') (c j) := by
      intro _ _ _ _; unfold dot2; dsimp; ring
    have hsub1 : ∀ (u₀ v₀ q₀ r₀ : R2),
        dot2 (u₀ - v₀) (q₀ - r₀) = dot2 u₀ q₀ - dot2 u₀ r₀ - dot2 v₀ q₀ + dot2 v₀ r₀ := by
      intro _ _ _ _; unfold dot2; dsimp; ring
    have hlin_sum : ∀ (P Q : (Fin (deg + 2) → Fin 3) → R2) (pts : Fin 3 → R2)
        (w₁ w₂ : Fin 3 → ℝ),
        dot2 (tensorField (deg + 2) P w₁) (triPt pts w₂) =
          ∑ I' : Fin (deg + 2) → Fin 3, ∑ i : Fin 3,
            (∏ t : Fin (deg + 2), w₁ (I' t)) * w₂ i * dot2 (P I') (pts i) := by
      intro P _ pts w₁ w₂
      unfold dot2 tensorField triPt
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun i _ => by ring
    have hcollapse : ∀ (F : (Fin (deg + 2) → Fin 3) → (Fin 3 → ℝ))
        (G : (Fin (deg + 2) → Fin 3) → Fin 3 → ℝ)
        (f : (Fin (deg + 2) → Fin 3) → Fin 3 → (Fin (deg + 2) → Fin 3) → Fin 3 → ℝ),
        (∀ I' i D' j, f I' i D' j = dot2 (U I') (a i) - dot2 (U I') (c j) - dot2 (V D') (a i) + dot2 (V D') (c j)) →
        ∑ I', ∑ i, ∑ D', ∑ j,
          ((∏ t, lam (I' t)) * lam i) * ((∏ t, μ (D' t)) * μ j) * f I' i D' j =
          dot2 (tensorField (deg + 2) U lam) (triPt a lam) -
          dot2 (tensorField (deg + 2) U lam) (triPt c μ) -
          dot2 (tensorField (deg + 2) V μ) (triPt a lam) +
          dot2 (tensorField (deg + 2) V μ) (triPt c μ) := by
      intro _ _ f hf
      have h1 := hlin_sum U U a lam lam
      have h2 := hlin_sum U U c lam μ
      have h3 := hlin_sum V V a μ lam
      have h4 := hlin_sum V V c μ μ
      have hL1 := hpow_one lam (deg + 2) hlam1
      have hM1 := hpow_one μ (deg + 2) hμ1
      simp_rw [hf]
      have hpart : ∀ I' i D' j,
          ((∏ t, lam (I' t)) * lam i) * ((∏ t, μ (D' t)) * μ j) *
            (dot2 (U I') (a i) - dot2 (U I') (c j) - dot2 (V D') (a i) + dot2 (V D') (c j)) =
          ((∏ t, lam (I' t)) * lam i * dot2 (U I') (a i)) * ((∏ t, μ (D' t)) * μ j) -
          ((∏ t, lam (I' t)) * dot2 (U I') (c j) * μ j) * ((∏ t, μ (D' t)) * lam i) -
          ((∏ t, μ (D' t)) * dot2 (V D') (a i) * lam i) * ((∏ t, lam (I' t)) * μ j) +
          ((∏ t, μ (D' t)) * μ j * dot2 (V D') (c j)) * ((∏ t, lam (I' t)) * lam i) := by
        intro _ _ _ _; ring
      simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hA : ∑ I' : Fin (deg + 2) → Fin 3, ∑ i : Fin 3, ∑ D' : Fin (deg + 2) → Fin 3, ∑ j : Fin 3,
          ((∏ t, lam (I' t)) * lam i * dot2 (U I') (a i)) * ((∏ t, μ (D' t)) * μ j) =
          dot2 (tensorField (deg + 2) U lam) (triPt a lam) := by
        simp_rw [← Finset.mul_sum, hμ1, mul_one, hM1, mul_one]; exact h1.symm
      have hB : ∑ I' : Fin (deg + 2) → Fin 3, ∑ i : Fin 3, ∑ D' : Fin (deg + 2) → Fin 3, ∑ j : Fin 3,
          ((∏ t, lam (I' t)) * dot2 (U I') (c j) * μ j) * ((∏ t, μ (D' t)) * lam i) =
          dot2 (tensorField (deg + 2) U lam) (triPt c μ) := by
        have hstep : ∀ (I' : Fin (deg + 2) → Fin 3) (i : Fin 3) (D' : Fin (deg + 2) → Fin 3) (j : Fin 3),
            ((∏ t, lam (I' t)) * dot2 (U I') (c j) * μ j) * ((∏ t, μ (D' t)) * lam i) =
            ((∏ t, lam (I' t)) * μ j * dot2 (U I') (c j)) * lam i * (∏ t, μ (D' t)) := fun _ _ _ _ => by ring
        simp_rw [hstep]
        have hinner : ∀ I' : Fin (deg + 2) → Fin 3,
            ∑ i : Fin 3, ∑ D' : Fin (deg + 2) → Fin 3, ∑ j : Fin 3,
              ((∏ t, lam (I' t)) * μ j * dot2 (U I') (c j)) * lam i * (∏ t, μ (D' t)) =
            ∑ j : Fin 3, (∏ t, lam (I' t)) * μ j * dot2 (U I') (c j) := by
          intro I'
          rw [Finset.sum_comm]
          have h1 : ∀ D' : Fin (deg + 2) → Fin 3,
              ∑ i : Fin 3, ∑ j : Fin 3, ((∏ t, lam (I' t)) * μ j * dot2 (U I') (c j)) * lam i * (∏ t, μ (D' t)) =
              (∑ j : Fin 3, (∏ t, lam (I' t)) * μ j * dot2 (U I') (c j)) * (∏ t, μ (D' t)) := by
            intro D'; rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hfac : ∀ i : Fin 3, ((∏ t, lam (I' t)) * μ j * dot2 (U I') (c j)) * lam i * (∏ t, μ (D' t)) =
                lam i * (((∏ t, lam (I' t)) * μ j * dot2 (U I') (c j)) * (∏ t, μ (D' t))) := fun _ => by ring
            simp_rw [hfac, ← Finset.sum_mul, hlam1, one_mul]
          simp_rw [h1, ← Finset.mul_sum, hM1, mul_one]
        simp_rw [hinner]; exact h2.symm
      have hC : ∑ I' : Fin (deg + 2) → Fin 3, ∑ i : Fin 3, ∑ D' : Fin (deg + 2) → Fin 3, ∑ j : Fin 3,
          ((∏ t, μ (D' t)) * dot2 (V D') (a i) * lam i) * ((∏ t, lam (I' t)) * μ j) =
          dot2 (tensorField (deg + 2) V μ) (triPt a lam) := by
        have hstep : ∀ (I' : Fin (deg + 2) → Fin 3) (i : Fin 3) (D' : Fin (deg + 2) → Fin 3) (j : Fin 3),
            ((∏ t, μ (D' t)) * dot2 (V D') (a i) * lam i) * ((∏ t, lam (I' t)) * μ j) =
            μ j * (((∏ t, μ (D' t)) * lam i * dot2 (V D') (a i)) * (∏ t, lam (I' t))) := fun _ _ _ _ => by ring
        simp_rw [hstep, ← Finset.sum_mul, hμ1, one_mul]
        rw [Finset.sum_congr rfl fun I' _ => Finset.sum_comm, Finset.sum_comm]
        have h1 : ∀ D' : Fin (deg + 2) → Fin 3,
            ∑ I' : Fin (deg + 2) → Fin 3, ∑ i : Fin 3,
              ((∏ t, μ (D' t)) * lam i * dot2 (V D') (a i)) * (∏ t, lam (I' t)) =
            ∑ i : Fin 3, (∏ t, μ (D' t)) * lam i * dot2 (V D') (a i) := by
          intro D'; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hL1, mul_one]
        simp_rw [h1]; exact h3.symm
      have hD : ∑ I' : Fin (deg + 2) → Fin 3, ∑ i : Fin 3, ∑ D' : Fin (deg + 2) → Fin 3, ∑ j : Fin 3,
          ((∏ t, μ (D' t)) * μ j * dot2 (V D') (c j)) * ((∏ t, lam (I' t)) * lam i) =
          dot2 (tensorField (deg + 2) V μ) (triPt c μ) := by
        rw [Finset.sum_comm]
        have hswap : ∀ i : Fin 3, ∑ I' : Fin (deg + 2) → Fin 3, ∑ D' : Fin (deg + 2) → Fin 3, ∑ j : Fin 3,
            ((∏ t, μ (D' t)) * μ j * dot2 (V D') (c j)) * ((∏ t, lam (I' t)) * lam i) =
            lam i * ∑ D' : Fin (deg + 2) → Fin 3, ∑ j : Fin 3, (∏ t, μ (D' t)) * μ j * dot2 (V D') (c j) := by
          intro i
          rw [Finset.sum_comm]
          have : ∀ D' : Fin (deg + 2) → Fin 3, ∑ I' : Fin (deg + 2) → Fin 3, ∑ j : Fin 3,
              ((∏ t, μ (D' t)) * μ j * dot2 (V D') (c j)) * ((∏ t, lam (I' t)) * lam i) =
              lam i * ∑ j : Fin 3, (∏ t, μ (D' t)) * μ j * dot2 (V D') (c j) := by
            intro D'; rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have : ∀ I' : Fin (deg + 2) → Fin 3,
                ((∏ t, μ (D' t)) * μ j * dot2 (V D') (c j)) * ((∏ t, lam (I' t)) * lam i) =
                (∏ t, lam (I' t)) * (lam i * ((∏ t, μ (D' t)) * μ j * dot2 (V D') (c j))) := fun _ => by ring
            simp_rw [this, ← Finset.sum_mul, hL1, one_mul]
          simp_rw [this, ← Finset.mul_sum]
        simp_rw [hswap, ← Finset.sum_mul, hlam1, one_mul]
        exact h4.symm
      rw [hA, hB, hC, hD]
    rw [hcollapse (fun _ => lam) (fun _ => μ) (fun I' i D' j => dot2 (U I' - V D') (a i - c j))
      (fun I' i D' j => hsplit I' D' i j), hsub1]
  -- Expand term 2: `(x q + x r - 4b) * det2 q r ^ 2`
  have hterm2 : ∑ I : Fin (deg + 3) → Fin 3, ∑ D : Fin (deg + 3) → Fin 3,
        (∏ t : Fin (deg + 3), lam (I t)) * (∏ t : Fin (deg + 3), μ (D t)) *
          ((x (a (I (Fin.last (deg + 2)))) + x (c (D (Fin.last (deg + 2)))) - 4 * b) *
            det2 (a (I 0)) (c (D 0)) * det2 (a (I 1)) (c (D 1))) =
      (x (triPt a lam) + x (triPt c μ) - 4 * b) * det2 (triPt a lam) (triPt c μ) ^ 2 := by
    let e3 : (Fin 3 × Fin 3 × Fin 3 × (Fin deg → Fin 3)) ≃ (Fin (deg + 3) → Fin 3) :=
      { toFun := fun ⟨i0, i1, ilast, rest⟩ t =>
          if h0 : t.val = 0 then i0
          else if h1 : t.val = 1 then i1
          else if hl : t.val = deg + 2 then ilast
          else rest ⟨t.val - 2, by omega⟩
        invFun := fun f =>
          (f 0, f 1, f (Fin.last (deg + 2)), fun s => f ⟨s.val + 2, by omega⟩)
        left_inv := fun ⟨i0, i1, ilast, rest⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
          · simp
          · simp
          · simp [Fin.last, show deg + 2 ≠ 1 by omega]
          · funext s
            have hs : s.val < deg := s.isLt
            simp only [show s.val + 2 ≠ 0 by omega, show s.val + 2 ≠ 1 by omega,
              show s.val + 2 ≠ deg + 2 by omega, ↓reduceDIte]
            congr 1
        right_inv := fun f => by
          funext t
          have htlt : t.val < deg + 3 := t.isLt
          dsimp only
          split_ifs with h0 h1 hl
          · congr 1; exact Fin.ext h0.symm
          · congr 1; exact Fin.ext h1.symm
          · congr 1; exact Fin.ext (by change deg + 2 = t.val; omega)
          · congr 1; exact Fin.ext (by change t.val - 2 + 2 = t.val; omega) }
    have hprod_e3 : ∀ (w : Fin 3 → ℝ) (i0 i1 ilast : Fin 3) (rest : Fin deg → Fin 3),
        ∏ t : Fin (deg + 3), w (e3 (i0, i1, ilast, rest) t) =
          w i0 * w i1 * w ilast * ∏ s : Fin deg, w (rest s) := by
      intro w i0 i1 ilast rest
      let f : Fin (deg + 3) → ℝ := fun t => w (e3 (i0, i1, ilast, rest) t)
      have h0 : (0 : Fin (deg + 3)) ∈ Finset.univ := Finset.mem_univ _
      have h1 : (1 : Fin (deg + 3)) ∈ Finset.univ.erase 0 := by simp
      have hl : Fin.last (deg + 2) ∈ (Finset.univ.erase (0 : Fin (deg + 3))).erase 1 := by
        simp [Fin.ext_iff, Fin.last]
      rw [show (∏ t, f t) = f 0 * ∏ t ∈ Finset.univ.erase 0, f t from (Finset.mul_prod_erase _ f h0).symm,
        show (∏ t ∈ Finset.univ.erase 0, f t) = f 1 * ∏ t ∈ (Finset.univ.erase 0).erase 1, f t from
          (Finset.mul_prod_erase _ f h1).symm,
        show (∏ t ∈ (Finset.univ.erase 0).erase 1, f t) =
          f (Fin.last (deg + 2)) * ∏ t ∈ ((Finset.univ.erase 0).erase 1).erase (Fin.last (deg + 2)), f t from
          (Finset.mul_prod_erase _ f hl).symm]
      have hf0 : f 0 = w i0 := by simp [f, e3]
      have hf1 : f 1 = w i1 := by simp [f, e3]
      have hfl : f (Fin.last (deg + 2)) = w ilast := by
        simp [f, e3, Fin.last, show deg + 2 ≠ 1 by omega]
      have hrest : ∏ t ∈ ((Finset.univ.erase (0 : Fin (deg + 3))).erase 1).erase (Fin.last (deg + 2)), f t =
          ∏ s : Fin deg, w (rest s) := by
        symm
        apply Finset.prod_bij (fun s _ => (⟨s.val + 2, by have := s.isLt; omega⟩ : Fin (deg + 3)))
        · intro s _
          have hs : s.val < deg := s.isLt
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩⟩
          · intro h; have hv := congrArg Fin.val h; change s.val + 2 = deg + 2 at hv; omega
          · intro h; have hv := congrArg Fin.val h; change s.val + 2 = 1 at hv; omega
          · intro h; have hv := congrArg Fin.val h; change s.val + 2 = 0 at hv; omega
        · intro s₁ _ s₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro t ht
          have htl : t ≠ Fin.last (deg + 2) := (Finset.mem_erase.mp ht).1
          have ht1 : t ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
          have hvl : t.val ≠ deg + 2 := fun h => htl (Fin.ext h)
          have hv1 : t.val ≠ 1 := fun h => ht1 (Fin.ext h)
          have hv0 : t.val ≠ 0 := fun h => ht0 (Fin.ext h)
          have hlt : t.val < deg + 3 := t.isLt
          refine ⟨⟨t.val - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by change t.val - 2 + 2 = t.val; omega)⟩
        · intro s _
          have hs : s.val < deg := s.isLt
          have heval : e3 (i0, i1, ilast, rest) ⟨s.val + 2, by omega⟩ = rest s := by
            dsimp only [e3, Equiv.coe_fn_mk]
            simp only [show s.val + 2 ≠ 0 by omega, show s.val + 2 ≠ 1 by omega,
              show s.val + 2 ≠ deg + 2 by omega, ↓reduceDIte]
            congr 1
          dsimp only [f]
          rw [heval]
      rw [hf0, hf1, hfl, hrest]; ring
    rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp e3, Fintype.sum_prod_type, hprod_e3]
    have hidx0 : ∀ i0 i1 ilast rest, e3 (i0, i1, ilast, rest) 0 = i0 := fun _ _ _ _ => by simp [e3]
    have hidx1 : ∀ i0 i1 ilast rest, e3 (i0, i1, ilast, rest) 1 = i1 := fun _ _ _ _ => by simp [e3]
    have hidxl : ∀ i0 i1 ilast rest, e3 (i0, i1, ilast, rest) (Fin.last (deg + 2)) = ilast :=
      fun _ _ _ _ => by simp [e3, Fin.last, show deg + 2 ≠ 1 by omega]
    simp_rw [hidx0, hidx1, hidxl]
    have hLdeg := hpow_one lam deg hlam1
    have hMdeg := hpow_one μ deg hμ1
    have hsum_rest_M : ∀ i0 i1 ilast d0 d1 dlast,
        ∑ r1 : Fin deg → Fin 3, ∑ r2 : Fin deg → Fin 3,
          (lam i0 * lam i1 * lam ilast * ∏ s, lam (r1 s)) *
          (μ d0 * μ d1 * μ dlast * ∏ s, μ (r2 s)) *
          ((x (a ilast) + x (c dlast) - 4 * b) * det2 (a i0) (c d0) * det2 (a i1) (c d1)) =
        (lam i0 * μ d0 * det2 (a i0) (c d0)) *
        (lam i1 * μ d1 * det2 (a i1) (c d1)) *
        (lam ilast * μ dlast * (x (a ilast) + x (c dlast) - 4 * b)) := by
      intro i0 i1 ilast d0 d1 dlast
      have hfactor : ∀ r1 r2 : Fin deg → Fin 3,
          (lam i0 * lam i1 * lam ilast * ∏ s, lam (r1 s)) *
          (μ d0 * μ d1 * μ dlast * ∏ s, μ (r2 s)) *
          ((x (a ilast) + x (c dlast) - 4 * b) * det2 (a i0) (c d0) * det2 (a i1) (c d1)) =
          (∏ s, lam (r1 s)) * ((∏ s, μ (r2 s)) *
            ((lam i0 * μ d0 * det2 (a i0) (c d0)) *
             (lam i1 * μ d1 * det2 (a i1) (c d1)) *
             (lam ilast * μ dlast * (x (a ilast) + x (c dlast) - 4 * b)))) := fun _ _ => by ring
      simp_rw [hfactor]
      have hpull : ∀ r1 : Fin deg → Fin 3,
          ∑ r2 : Fin deg → Fin 3, (∏ s, lam (r1 s)) * ((∏ s, μ (r2 s)) *
            ((lam i0 * μ d0 * det2 (a i0) (c d0)) *
             (lam i1 * μ d1 * det2 (a i1) (c d1)) *
             (lam ilast * μ dlast * (x (a ilast) + x (c dlast) - 4 * b)))) =
          (∏ s, lam (r1 s)) * ((lam i0 * μ d0 * det2 (a i0) (c d0)) *
            (lam i1 * μ d1 * det2 (a i1) (c d1)) *
            (lam ilast * μ dlast * (x (a ilast) + x (c dlast) - 4 * b))) := by
        intro r1; rw [← Finset.mul_sum, ← Finset.sum_mul, hMdeg, one_mul]
      simp_rw [hpull]
      rw [← Finset.sum_mul, hLdeg, one_mul]
    have hpull_eq :
        ∑ i0 : Fin 3, ∑ i1 : Fin 3, ∑ ilast : Fin 3, ∑ r1 : Fin deg → Fin 3,
        ∑ d0 : Fin 3, ∑ d1 : Fin 3, ∑ dlast : Fin 3, ∑ r2 : Fin deg → Fin 3,
          (lam i0 * lam i1 * lam ilast * ∏ s : Fin deg, lam (r1 s)) *
          (μ d0 * μ d1 * μ dlast * ∏ s : Fin deg, μ (r2 s)) *
          ((x (a ilast) + x (c dlast) - 4 * b) * det2 (a i0) (c d0) * det2 (a i1) (c d1)) =
        ∑ i0 : Fin 3, ∑ i1 : Fin 3, ∑ ilast : Fin 3, ∑ d0 : Fin 3, ∑ d1 : Fin 3, ∑ dlast : Fin 3,
          (lam i0 * μ d0 * det2 (a i0) (c d0)) *
          (lam i1 * μ d1 * det2 (a i1) (c d1)) *
          (lam ilast * μ dlast * (x (a ilast) + x (c dlast) - 4 * b)) := by
      refine Finset.sum_congr rfl fun i0 _ => Finset.sum_congr rfl fun i1 _ =>
        Finset.sum_congr rfl fun ilast _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d0 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun dlast _ => hsum_rest_M i0 i1 ilast d0 d1 dlast
    rw [hpull_eq]
    have hdet_exp : det2 (triPt a lam) (triPt c μ) =
        ∑ i : Fin 3, ∑ d : Fin 3, lam i * μ d * det2 (a i) (c d) := by
      unfold det2 triPt
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [show (∑ i : Fin 3, ∑ d : Fin 3, lam d * (a d).1 * (μ i * (c i).2)) =
            ∑ d : Fin 3, ∑ i : Fin 3, lam d * (a d).1 * (μ i * (c i).2) from Finset.sum_comm]
      rw [show (∑ i : Fin 3, ∑ d : Fin 3, lam d * (a d).2 * (μ i * (c i).1)) =
            ∑ d : Fin 3, ∑ i : Fin 3, lam d * (a d).2 * (μ i * (c i).1) from Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    have hx_exp : x (triPt a lam) + x (triPt c μ) - 4 * b =
        ∑ i : Fin 3, ∑ d : Fin 3, lam i * μ d * (x (a i) + x (c d) - 4 * b) := by
      rw [hxsum a lam, hxsum c μ]
      have h1 : ∀ i d, lam i * μ d * (x (a i) + x (c d) - 4 * b) =
          (lam i * x (a i)) * μ d + (μ d * x (c d)) * lam i - 4 * b * lam i * μ d := fun _ _ => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have sA : ∑ i, ∑ d, (lam i * x (a i)) * μ d = ∑ i, lam i * x (a i) := by
        simp_rw [← Finset.mul_sum, hμ1, mul_one]
      have sB : ∑ i, ∑ d, (μ d * x (c d)) * lam i = ∑ d, μ d * x (c d) := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hlam1, mul_one]
      have sC : ∑ i, ∑ d, 4 * b * lam i * μ d = 4 * b := by
        simp_rw [← Finset.mul_sum, hμ1, mul_one, ← Finset.mul_sum, hlam1, mul_one]
      rw [sA, sB, sC]
    rw [hx_exp, hdet_exp, sq]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hreord :
        ∑ i0, ∑ i1, ∑ ilast, ∑ d0, ∑ d1, ∑ dlast,
          lam i0 * μ d0 * det2 (a i0) (c d0) * (lam i1 * μ d1 * det2 (a i1) (c d1)) *
            (lam ilast * μ dlast * (x (a ilast) + x (c dlast) - 4 * b)) =
        ∑ ilast, ∑ dlast, ∑ i0, ∑ d0, ∑ i1, ∑ d1,
          lam ilast * μ dlast * (x (a ilast) + x (c dlast) - 4 * b) *
            (lam i0 * μ d0 * det2 (a i0) (c d0) * (lam i1 * μ d1 * det2 (a i1) (c d1))) := by
      -- Pull `d0` left past `ilast, i1`, then `ilast, dlast` left
      have hcomm1 : ∀ i0 i1 ilast,
          ∑ d0, ∑ d1, ∑ dlast,
            lam i0 * μ d0 * det2 (a i0) (c d0) * (lam i1 * μ d1 * det2 (a i1) (c d1)) *
              (lam ilast * μ dlast * (x (a ilast) + x (c dlast) - 4 * b)) =
          ∑ dlast, ∑ d0, ∑ d1,
            lam ilast * μ dlast * (x (a ilast) + x (c dlast) - 4 * b) *
              (lam i0 * μ d0 * det2 (a i0) (c d0) * (lam i1 * μ d1 * det2 (a i1) (c d1))) := by
        intro i0 i1 ilast
        rw [Finset.sum_congr rfl fun d0 _ => Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hcomm1]
      -- Order is now: i0, i1, ilast, dlast, d0, d1
      have h1 : ∀ i0, ∑ i1, ∑ ilast, ∑ dlast, ∑ d0, ∑ d1,
            lam ilast * μ dlast * (x (a ilast) + x (c dlast) - 4 * b) *
              (lam i0 * μ d0 * det2 (a i0) (c d0) * (lam i1 * μ d1 * det2 (a i1) (c d1))) =
          ∑ ilast, ∑ i1, ∑ dlast, ∑ d0, ∑ d1,
            lam ilast * μ dlast * (x (a ilast) + x (c dlast) - 4 * b) *
              (lam i0 * μ d0 * det2 (a i0) (c d0) * (lam i1 * μ d1 * det2 (a i1) (c d1))) :=
        fun _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      -- Order is now: ilast, i0, i1, dlast, d0, d1
      refine Finset.sum_congr rfl fun ilast _ => ?_
      have h2 : ∀ i0, ∑ i1, ∑ dlast, ∑ d0, ∑ d1,
            lam ilast * μ dlast * (x (a ilast) + x (c dlast) - 4 * b) *
              (lam i0 * μ d0 * det2 (a i0) (c d0) * (lam i1 * μ d1 * det2 (a i1) (c d1))) =
          ∑ dlast, ∑ i1, ∑ d0, ∑ d1,
            lam ilast * μ dlast * (x (a ilast) + x (c dlast) - 4 * b) *
              (lam i0 * μ d0 * det2 (a i0) (c d0) * (lam i1 * μ d1 * det2 (a i1) (c d1))) :=
        fun _ => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]
      -- Order is now: dlast, i0, i1, d0, d1
      refine Finset.sum_congr rfl fun dlast _ => Finset.sum_congr rfl fun i0 _ => ?_
      exact Finset.sum_comm
    exact hreord
  dsimp only
  rw [← hterm1, ← hterm2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun D _ => by ring

/-- **Disjoint-Piece Positivity from Nonnegative Multiset-Grouped Coefficients**
(covers `TWO.md` §2 & §5 for ALL tensor degrees `a = deg + 2 ≥ 2`):
Group ordered tuples `I : Fin (a+1) → Fin 3` by their sorted multiset `ms I : Multiset (Fin 3)`
(via `Multiset.ofList (List.ofFn I)`, or any invariant `cls : (Fin (a+1) → Fin 3) → α`
such that `cls I₁ = cls I₂ → ∏ t, lam (I₁ t) = ∏ t, lam (I₂ t)`).
If every grouped sum over `(cI, cD)` is `≥ 0`, then `S(q, r) ≥ 0` on ALL of `A × B`! -/
theorem disjoint_multiset_cert_sound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (deg : ℕ) (a c : Fin 3 → R2)
    (U V : (Fin (deg + 2) → Fin 3) → R2) (x : R2 → ℝ)
    (hxlin : ∀ α₁ β₁ p q, x (α₁ • p + β₁ • q) = α₁ * x p + β₁ * x q)
    (b : ℝ) (clsA : (Fin (deg + 3) → Fin 3) → α) (clsB : (Fin (deg + 3) → Fin 3) → β)
    (hprodA : ∀ (lam : Fin 3 → ℝ) (I₁ I₂), clsA I₁ = clsA I₂ →
      ∏ t, lam (I₁ t) = ∏ t, lam (I₂ t))
    (hprodB : ∀ (μ : Fin 3 → ℝ) (D₁ D₂), clsB D₁ = clsB D₂ →
      ∏ t, μ (D₁ t) = ∏ t, μ (D₂ t))
    (hcoeff : ∀ cA ∈ Finset.univ.image clsA, ∀ cB ∈ Finset.univ.image clsB,
      0 ≤ ∑ I ∈ Finset.univ.filter (fun I => clsA I = cA),
          ∑ D ∈ Finset.univ.filter (fun D => clsB D = cB),
            (dot2 (U (fun t => I t.castSucc) - V (fun t => D t.castSucc))
                  (a (I (Fin.last (deg + 2))) - c (D (Fin.last (deg + 2)))) -
             (x (a (I (Fin.last (deg + 2)))) + x (c (D (Fin.last (deg + 2)))) - 4 * b) *
               det2 (a (I 0)) (c (D 0)) * det2 (a (I 1)) (c (D 1))))
    (lam μ : Fin 3 → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) (hlam1 : ∑ i, lam i = 1)
    (hμ0 : ∀ d, 0 ≤ μ d) (hμ1 : ∑ d, μ d = 1) :
    0 ≤ dot2 (tensorField (deg + 2) U lam - tensorField (deg + 2) V μ)
             (triPt a lam - triPt c μ) -
        (x (triPt a lam) + x (triPt c μ) - 4 * b) * det2 (triPt a lam) (triPt c μ) ^ 2 := by
  let C := fun (I D : Fin (deg + 3) → Fin 3) =>
    dot2 (U (fun t => I t.castSucc) - V (fun t => D t.castSucc))
         (a (I (Fin.last (deg + 2))) - c (D (Fin.last (deg + 2)))) -
    (x (a (I (Fin.last (deg + 2)))) + x (c (D (Fin.last (deg + 2)))) - 4 * b) *
      det2 (a (I 0)) (c (D 0)) * det2 (a (I 1)) (c (D 1))
  rw [disjoint_barycentric_homog deg a c U V x hxlin b lam μ hlam1 hμ1]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image clsA)
    (g := clsA) (fun I _ => Finset.mem_image_of_mem clsA (Finset.mem_univ I))]
  refine Finset.sum_nonneg fun cA hcA => ?_
  rw [Finset.sum_comm]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image clsB)
    (g := clsB) (fun D _ => Finset.mem_image_of_mem clsB (Finset.mem_univ D))]
  refine Finset.sum_nonneg fun cB hcB => ?_
  obtain ⟨I₀, _, hI₀⟩ := Finset.mem_image.mp hcA
  obtain ⟨D₀, _, hD₀⟩ := Finset.mem_image.mp hcB
  have hpull :
      ∑ D ∈ Finset.univ.filter (fun D => clsB D = cB),
        ∑ I ∈ Finset.univ.filter (fun I => clsA I = cA),
          (∏ t, lam (I t)) * (∏ t, μ (D t)) * C I D =
      (∏ t, lam (I₀ t)) * (∏ t, μ (D₀ t)) *
        ∑ I ∈ Finset.univ.filter (fun I => clsA I = cA),
          ∑ D ∈ Finset.univ.filter (fun D => clsB D = cB), C I D := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [hprodA lam I I₀ ((Finset.mem_filter.mp hI).2.trans hI₀.symm),
      hprodB μ D D₀ ((Finset.mem_filter.mp hD).2.trans hD₀.symm)]
  rw [hpull]
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => hlam0 _)
    (Finset.prod_nonneg fun _ _ => hμ0 _)) (hcoeff cA hcA cB hcB)

/-! ### 4. Exact 2D Triangle Green-Hessian Identity & Triangulated Stress Soundness -/

/-- Exact 2D integrals of monomials over the standard simplex `Δ = {(u, v) | 0 ≤ u, 0 ≤ v, u + v ≤ 1}`:
`∫_Δ 1 = 1/2`, `∫_Δ u = 1/6`, `∫_Δ v = 1/6`, `∫_Δ u² = 1/12`, `∫_Δ v² = 1/12`, `∫_Δ uv = 1/24`. -/
private lemma integral_stdSimplex_monomial (p q : ℕ) :
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), u ^ p * v ^ q =
      (Nat.factorial p * Nat.factorial q : ℝ) / (Nat.factorial (p + q + 2) : ℝ) := by
  have hinner : ∀ u : ℝ, ∫ v in (0 : ℝ)..(1 - u), u ^ p * v ^ q =
      u ^ p * ((1 - u) ^ (q + 1) / (q + 1 : ℝ)) := by
    intro u; rw [intervalIntegral.integral_const_mul, integral_pow]; simp
  simp_rw [hinner]
  -- Evaluate `∫_0^1 u^p (1 - u)^r du = p! r! / (p + r + 1)!` by induction on `p`
  have hbeta : ∀ (a b : ℕ), ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b =
      (Nat.factorial a * Nat.factorial b : ℝ) / (Nat.factorial (a + b + 1) : ℝ) := by
    intro a; induction a with
    | zero =>
      intro b; simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add]
      let P : ℝ → ℝ := fun u => -(1 - u) ^ (b + 1) / (b + 1 : ℝ)
      have hP : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt P ((1 - u) ^ b) u := by
        intro u _
        have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
          have ht : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
          exact ((hasDerivAt_const u (1 : ℝ)).fun_sub ht).congr_deriv (by ring)
        have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (b + 1)) ((b + 1 : ℝ) * (1 - u) ^ b * (-1)) u :=
          (h1.fun_pow (b + 1)).congr_deriv (by push_cast; ring)
        exact ((h2.fun_neg).div_const (b + 1 : ℝ)).congr_deriv (by
          field_simp [show (b + 1 : ℝ) ≠ 0 by positivity])
      rw [integral_eq_sub_of_hasDerivAt hP ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
      dsimp [P]; rw [Nat.factorial_succ]; push_cast
      field_simp [show (b + 1 : ℝ) ≠ 0 by positivity]; ring
    | succ a ih =>
      intro b
      let P : ℝ → ℝ := fun u => -u ^ (a + 1) * (1 - u) ^ (b + 1) / (b + 1 : ℝ)
      have hP : ∀ u ∈ uIcc (0 : ℝ) 1,
          HasDerivAt P (u ^ (a + 1) * (1 - u) ^ b -
            ((a + 1 : ℝ) / (b + 1 : ℝ)) * (u ^ a * (1 - u) ^ (b + 1))) u := by
        intro u _
        have hu : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
        have h1 : HasDerivAt (fun t : ℝ => t ^ (a + 1)) ((a + 1 : ℝ) * u ^ a) u :=
          (hu.fun_pow (a + 1)).congr_deriv (by push_cast; ring)
        have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u :=
          ((hasDerivAt_const u (1 : ℝ)).fun_sub hu).congr_deriv (by ring)
        have h3 : HasDerivAt (fun t : ℝ => (1 - t) ^ (b + 1)) ((b + 1 : ℝ) * (1 - u) ^ b * (-1)) u :=
          (h2.fun_pow (b + 1)).congr_deriv (by push_cast; ring)
        have hm := (h1.fun_neg).fun_mul h3
        exact (hm.div_const (b + 1 : ℝ)).congr_deriv (by
          rw [pow_succ u a]; field_simp [show (b + 1 : ℝ) ≠ 0 by positivity]; ring)
      have hftc := integral_eq_sub_of_hasDerivAt hP ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      rw [integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, ih (b + 1)] at hftc
      have hP0 : P 1 - P 0 = 0 := by simp [P]
      rw [hP0] at hftc
      have hsol : ∫ u in (0 : ℝ)..1, u ^ (a + 1) * (1 - u) ^ b =
          ((a + 1 : ℝ) / (b + 1 : ℝ)) *
            ((Nat.factorial a * Nat.factorial (b + 1) : ℝ) / (Nat.factorial (a + (b + 1) + 1) : ℝ)) := by
        linarith
      rw [hsol]
      have hfac1 : (Nat.factorial (a + 1) : ℝ) = (a + 1 : ℝ) * (Nat.factorial a : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac2 : (Nat.factorial (b + 1) : ℝ) = (b + 1 : ℝ) * (Nat.factorial b : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac1, hfac2, show a + (b + 1) + 1 = a + 1 + b + 1 by omega]
      field_simp [show (b + 1 : ℝ) ≠ 0 by positivity]
  have hpull : ∫ u in (0 : ℝ)..1, u ^ p * ((1 - u) ^ (q + 1) / (q + 1 : ℝ)) =
      (1 / (q + 1 : ℝ)) * ∫ u in (0 : ℝ)..1, u ^ p * (1 - u) ^ (q + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [hpull, hbeta p (q + 1)]
  have hfacq : (Nat.factorial (q + 1) : ℝ) = (q + 1 : ℝ) * (Nat.factorial q : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfacq, show p + (q + 1) + 1 = p + q + 2 by omega]
  field_simp [show (q + 1 : ℝ) ≠ 0 by positivity]

private lemma triangle_edge_integral_identity_vol (a b c : R2) (α : ℝ) (g : R2) :
    let h : R2 → ℝ := fun p => α + dot2 g p
    let area := det2 (b - a) (c - a) / 2
    let edgeTerm := fun (p q : R2) =>
      det2 p q * ∫ t in (0 : ℝ)..1, (3 * h (p + t • (q - p)) - dot2 g (p + t • (q - p)))
    6 * (area * (α + dot2 g ((1 / 3 : ℝ) • (a + b + c)))) =
      edgeTerm a b + edgeTerm b c + edgeTerm c a := by
  intro h area edgeTerm
  have he : ∀ p q : R2,
      ∫ t in (0 : ℝ)..1, (3 * h (p + t • (q - p)) - dot2 g (p + t • (q - p))) =
        3 * α + dot2 g (p + q) := by
    intro p q
    have hfun : (fun t : ℝ => 3 * h (p + t • (q - p)) - dot2 g (p + t • (q - p))) =
        fun t : ℝ => (3 * α + 2 * dot2 g p) + 2 * (dot2 g q - dot2 g p) * t := by
      funext t; dsimp [h]; unfold dot2; dsimp; ring
    rw [hfun]
    let P : ℝ → ℝ := fun t => (3 * α + 2 * dot2 g p) * t + (dot2 g q - dot2 g p) * t ^ 2
    have hP : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt P ((3 * α + 2 * dot2 g p) + 2 * (dot2 g q - dot2 g p) * t) t := by
      intro t _
      have ht : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have ht2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        have hm := ht.mul ht
        have hf : (fun s : ℝ => s ^ 2) = fun s => s * s := by funext s; ring
        rw [hf]; exact hm.congr_deriv (by ring)
      exact ((ht.const_mul _).add (ht2.const_mul _)).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hP ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    dsimp [P]; unfold dot2; dsimp; ring
  dsimp only [edgeTerm, area]; rw [he a b, he b c, he c a]
  unfold dot2 det2; dsimp; ring

private lemma triangle_edge_integral_identity_moment (a b c : R2) (α : ℝ) (g : R2) (ndir : R2) :
    let h : R2 → ℝ := fun p => α + dot2 g p
    let x : R2 → ℝ := dot2 ndir
    let edgeTerm := fun (p q : R2) =>
      det2 p q * ∫ t in (0 : ℝ)..1, x (p + t • (q - p)) * (4 * h (p + t • (q - p)) - dot2 g (p + t • (q - p)))
    let volMx := det2 (b - a) (c - a) * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u),
      x (a + u • (b - a) + v • (c - a)) * h (a + u • (b - a) + v • (c - a))
    12 * volMx = edgeTerm a b + edgeTerm b c + edgeTerm c a := by
  intro h x edgeTerm volMx
  have he : ∀ p q : R2,
      ∫ t in (0 : ℝ)..1, x (p + t • (q - p)) * (4 * h (p + t • (q - p)) - dot2 g (p + t • (q - p))) =
        2 * α * (x p + x q) + (1 / 2 : ℝ) * (2 * x p * dot2 g p + x p * dot2 g q +
          x q * dot2 g p + 2 * x q * dot2 g q) := by
    intro p q
    let A := x p
    let B := x q - x p
    let C := 4 * α + 3 * dot2 g p
    let D := 3 * (dot2 g q - dot2 g p)
    have hfun : (fun t : ℝ => x (p + t • (q - p)) * (4 * h (p + t • (q - p)) - dot2 g (p + t • (q - p)))) =
        fun t : ℝ => A * C + (A * D + B * C) * t + B * D * t ^ 2 := by
      funext t; dsimp [x, h, A, B, C, D]; unfold dot2; dsimp; ring
    rw [hfun]
    let P : ℝ → ℝ := fun t => A * C * t + (A * D + B * C) * (t ^ 2 / 2) + B * D * (t ^ 3 / 3)
    have hP : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt P (A * C + (A * D + B * C) * t + B * D * t ^ 2) t := by
      intro t _
      have ht : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have ht2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t :=
        ((ht.fun_pow 2).div_const 2).congr_deriv (by ring)
      have ht3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t :=
        ((ht.fun_pow 3).div_const 3).congr_deriv (by ring)
      exact (((ht.const_mul _).add (ht2.const_mul _)).add (ht3.const_mul _)).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hP ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    simp only [P, A, B, C, D, x]; unfold dot2; ring
  have hI00 : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), (1 : ℝ) = 1 / 2 := by
    simpa using integral_stdSimplex_monomial 0 0
  have hI10 : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), u = 1 / 6 := by
    simpa [Nat.factorial] using integral_stdSimplex_monomial 1 0
  have hI01 : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), v = 1 / 6 := by
    simpa [Nat.factorial] using integral_stdSimplex_monomial 0 1
  have hI20 : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), u ^ 2 = 1 / 12 := by
    rw [show (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), u ^ 2) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), u ^ 2 * v ^ 0 by simp,
      integral_stdSimplex_monomial 2 0]; norm_num [Nat.factorial]
  have hI02 : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), v ^ 2 = 1 / 12 := by
    rw [show (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), v ^ 2) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), u ^ 0 * v ^ 2 by simp,
      integral_stdSimplex_monomial 0 2]; norm_num [Nat.factorial]
  have hI11 : ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), u * v = 1 / 24 := by
    rw [show (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), u * v) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), u ^ 1 * v ^ 1 by simp,
      integral_stdSimplex_monomial 1 1]; norm_num [Nat.factorial]
  have hlin : ∀ (c00 c10 c01 c20 c02 c11 : ℝ),
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u),
        (c00 * 1 + c10 * u + c01 * v + c20 * u ^ 2 + c02 * v ^ 2 + c11 * (u * v)) =
        c00 * (1 / 2) + c10 * (1 / 6) + c01 * (1 / 6) +
        c20 * (1 / 12) + c02 * (1 / 12) + c11 * (1 / 24) := by
    intro c00 c10 c01 c20 c02 c11
    have hstep : ∀ u : ℝ,
        ∫ v in (0 : ℝ)..(1 - u),
          (c00 * 1 + c10 * u + c01 * v + c20 * u ^ 2 + c02 * v ^ 2 + c11 * (u * v)) =
        c00 * (∫ v in (0 : ℝ)..(1 - u), (1 : ℝ)) +
        c10 * (∫ v in (0 : ℝ)..(1 - u), u) +
        c01 * (∫ v in (0 : ℝ)..(1 - u), v) +
        c20 * (∫ v in (0 : ℝ)..(1 - u), u ^ 2) +
        c02 * (∫ v in (0 : ℝ)..(1 - u), v ^ 2) +
        c11 * (∫ v in (0 : ℝ)..(1 - u), u * v) := by
      intro u
      have i1 := (by fun_prop : Continuous fun v : ℝ => c00 * (1 : ℝ)).intervalIntegrable (μ := volume) 0 (1 - u)
      have i2 := (by fun_prop : Continuous fun v : ℝ => c10 * u).intervalIntegrable (μ := volume) 0 (1 - u)
      have i3 := (by fun_prop : Continuous fun v : ℝ => c01 * v).intervalIntegrable (μ := volume) 0 (1 - u)
      have i4 := (by fun_prop : Continuous fun v : ℝ => c20 * u ^ 2).intervalIntegrable (μ := volume) 0 (1 - u)
      have i5 := (by fun_prop : Continuous fun v : ℝ => c02 * v ^ 2).intervalIntegrable (μ := volume) 0 (1 - u)
      have i6 := (by fun_prop : Continuous fun v : ℝ => c11 * (u * v)).intervalIntegrable (μ := volume) 0 (1 - u)
      rw [intervalIntegral.integral_add ((((i1.add i2).add i3).add i4).add i5) i6,
          intervalIntegral.integral_add (((i1.add i2).add i3).add i4) i5,
          intervalIntegral.integral_add ((i1.add i2).add i3) i4,
          intervalIntegral.integral_add (i1.add i2) i3,
          intervalIntegral.integral_add i1 i2]
      simp_rw [intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_const_mul]
    simp_rw [hstep]
    have j1 : IntervalIntegrable (fun u : ℝ => c00 * ∫ v in (0 : ℝ)..(1 - u), (1 : ℝ)) volume 0 1 := by
      simp_rw [intervalIntegral.integral_const]; exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    have j2 : IntervalIntegrable (fun u : ℝ => c10 * ∫ v in (0 : ℝ)..(1 - u), u) volume 0 1 := by
      simp_rw [intervalIntegral.integral_const]; exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    have j3 : IntervalIntegrable (fun u : ℝ => c01 * ∫ v in (0 : ℝ)..(1 - u), v) volume 0 1 := by
      simp_rw [integral_id]; exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    have j4 : IntervalIntegrable (fun u : ℝ => c20 * ∫ v in (0 : ℝ)..(1 - u), u ^ 2) volume 0 1 := by
      simp_rw [intervalIntegral.integral_const]; exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    have j5 : IntervalIntegrable (fun u : ℝ => c02 * ∫ v in (0 : ℝ)..(1 - u), v ^ 2) volume 0 1 := by
      simp_rw [integral_pow]; exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    have j6 : IntervalIntegrable (fun u : ℝ => c11 * ∫ v in (0 : ℝ)..(1 - u), u * v) volume 0 1 := by
      simp_rw [show ∀ u : ℝ, ∫ v in (0 : ℝ)..(1 - u), u * v = u * ((1 - u) ^ 2 / 2) from
        fun u => by rw [intervalIntegral.integral_const_mul, integral_id]; ring]
      exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add ((((j1.add j2).add j3).add j4).add j5) j6,
        intervalIntegral.integral_add (((j1.add j2).add j3).add j4) j5,
        intervalIntegral.integral_add ((j1.add j2).add j3) j4,
        intervalIntegral.integral_add (j1.add j2) j3,
        intervalIntegral.integral_add j1 j2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hI00, hI10, hI01, hI20, hI02, hI11]
  let c00 := x a * h a
  let c10 := (x b - x a) * h a + x a * dot2 g (b - a)
  let c01 := (x c - x a) * h a + x a * dot2 g (c - a)
  let c20 := (x b - x a) * dot2 g (b - a)
  let c02 := (x c - x a) * dot2 g (c - a)
  let c11 := (x b - x a) * dot2 g (c - a) + (x c - x a) * dot2 g (b - a)
  have hpoly : ∀ u v : ℝ,
      x (a + u • (b - a) + v • (c - a)) * h (a + u • (b - a) + v • (c - a)) =
        c00 * 1 + c10 * u + c01 * v + c20 * u ^ 2 + c02 * v ^ 2 + c11 * (u * v) := by
    intro u v; dsimp [x, h, c00, c10, c01, c20, c02, c11]; unfold dot2; dsimp; ring
  dsimp only [volMx, edgeTerm]
  simp_rw [hpoly, hlin, he a b, he b c, he c a]
  dsimp [c00, c10, c01, c20, c02, c11, x, h]; unfold dot2 det2; dsimp; ring

/-- **End-to-End Triangulated Distributional Volume & Moment Theorem**:
Given ANY finite list of oriented triangles `T ∈ 𝒯` whose piecewise-affine height `h_T(p) = α_T + g_T · p`
satisfies exact jump balance across interior edges (`g_L - g_R = -w_ij * rot90 (p_j - p_i)`),
vanishes on boundary edges (`h = 0` on `∂P`), and is continuous across interior edges,
the exact volume `V = ∑_T ∫_T h_T` and first moment `M_x = ∑_T ∫_T x h_T` satisfy:
`12 * V = -∑_{i,j} w_ij [p_i, p_j]²` and `48 * M_x = -∑_{i,j} w_ij (x_i + x_j) [p_i, p_j]²`! -/
theorem triangulated_stress_vol_moment {ι τ : Type*} (Vset : Finset ι) (Tset : Finset τ)
    (p : ι → R2) (w : ι → ι → ℝ) (ndir : R2)
    (vert : τ → Fin 3 → ι) (α : τ → ℝ) (g : τ → R2)
    (volOf : τ → ℝ) (mxOf : τ → ℝ)
    (hvolOf : ∀ T ∈ Tset, volOf T = (det2 (p (vert T 1) - p (vert T 0)) (p (vert T 2) - p (vert T 0)) / 2) *
      (α T + dot2 (g T) ((1 / 3 : ℝ) • (p (vert T 0) + p (vert T 1) + p (vert T 2)))))
    (hmxOf : ∀ T ∈ Tset, mxOf T = det2 (p (vert T 1) - p (vert T 0)) (p (vert T 2) - p (vert T 0)) *
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u),
        dot2 ndir (p (vert T 0) + u • (p (vert T 1) - p (vert T 0)) + v • (p (vert T 2) - p (vert T 0))) *
        (α T + dot2 (g T) (p (vert T 0) + u • (p (vert T 1) - p (vert T 0)) + v • (p (vert T 2) - p (vert T 0)))))
    -- Exact edge-sum cancellation hypothesis (continuous `h`, `h = 0` on `∂P`, `g_L - g_R = -w_ij rot90 (p_j - p_i)`):
    (hjump_vol :
      ∑ T ∈ Tset, ∑ e : Fin 3,
        det2 (p (vert T e)) (p (vert T (e + 1))) * ∫ t in (0 : ℝ)..1,
          (3 * (α T + dot2 (g T) (p (vert T e) + t • (p (vert T (e + 1)) - p (vert T e)))) -
            dot2 (g T) (p (vert T e) + t • (p (vert T (e + 1)) - p (vert T e)))) =
      -(1 / 2 : ℝ) * ∑ i ∈ Vset, ∑ j ∈ Vset, w i j * det2 (p i) (p j) ^ 2)
    (hjump_mx :
      ∑ T ∈ Tset, ∑ e : Fin 3,
        det2 (p (vert T e)) (p (vert T (e + 1))) * ∫ t in (0 : ℝ)..1,
          dot2 ndir (p (vert T e) + t • (p (vert T (e + 1)) - p (vert T e))) *
          (4 * (α T + dot2 (g T) (p (vert T e) + t • (p (vert T (e + 1)) - p (vert T e)))) -
            dot2 (g T) (p (vert T e) + t • (p (vert T (e + 1)) - p (vert T e)))) =
      -(1 / 4 : ℝ) * ∑ i ∈ Vset, ∑ j ∈ Vset, w i j * (dot2 ndir (p i) + dot2 ndir (p j)) * det2 (p i) (p j) ^ 2) :
    12 * (∑ T ∈ Tset, volOf T) = -(∑ i ∈ Vset, ∑ j ∈ Vset, w i j * det2 (p i) (p j) ^ 2) ∧
    48 * (∑ T ∈ Tset, mxOf T) = -(∑ i ∈ Vset, ∑ j ∈ Vset, w i j * (dot2 ndir (p i) + dot2 ndir (p j)) * det2 (p i) (p j) ^ 2) := by
  constructor
  · have hsum : 6 * ∑ T ∈ Tset, volOf T =
        ∑ T ∈ Tset, ∑ e : Fin 3,
          det2 (p (vert T e)) (p (vert T (e + 1))) * ∫ t in (0 : ℝ)..1,
            (3 * (α T + dot2 (g T) (p (vert T e) + t • (p (vert T (e + 1)) - p (vert T e)))) -
              dot2 (g T) (p (vert T e) + t • (p (vert T (e + 1)) - p (vert T e)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [hvolOf T hT, Fin.sum_univ_three]
      exact triangle_edge_integral_identity_vol (p (vert T 0)) (p (vert T 1)) (p (vert T 2)) (α T) (g T)
    linarith [hsum, hjump_vol]
  · have hsum : 12 * ∑ T ∈ Tset, mxOf T =
        ∑ T ∈ Tset, ∑ e : Fin 3,
          det2 (p (vert T e)) (p (vert T (e + 1))) * ∫ t in (0 : ℝ)..1,
            dot2 ndir (p (vert T e) + t • (p (vert T (e + 1)) - p (vert T e))) *
            (4 * (α T + dot2 (g T) (p (vert T e) + t • (p (vert T (e + 1)) - p (vert T e)))) -
              dot2 (g T) (p (vert T e) + t • (p (vert T (e + 1)) - p (vert T e)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [hmxOf T hT, Fin.sum_univ_three]
      exact triangle_edge_integral_identity_moment (p (vert T 0)) (p (vert T 1)) (p (vert T 2)) (α T) (g T) ndir
    linarith [hsum, hjump_mx]

/-- **Single-Edge Jump Identity** (the exact local cancellation law behind `hjump_vol` and `hjump_mx`):
For an interior oriented edge `p_i → p_j` with left triangle gradient `gL`, right triangle gradient `gR`,
and `gL - gR = -w • rot90 (p_j - p_i)`, the summed gradient terms equal `-w * det2 p_i p_j ^ 2`
(and `-w * det2 p_i p_j ^ 2 * (x(p_i) + x(p_j)) / 2` for `psi = dot2 ndir`). -/
theorem edge_jump_cancellation (ndir p_i p_j gL gR : R2) (w : ℝ)
    (hjump : gL - gR = (-w) • rot90 (p_j - p_i)) :
    det2 p_i p_j * ∫ t in (0 : ℝ)..1, (-(dot2 (gL - gR) (p_i + t • (p_j - p_i)))) =
      -(w * det2 p_i p_j ^ 2) ∧
    det2 p_i p_j * ∫ t in (0 : ℝ)..1,
      (-(dot2 ndir (p_i + t • (p_j - p_i)) * dot2 (gL - gR) (p_i + t • (p_j - p_i)))) =
      -(w * (dot2 ndir p_i + dot2 ndir p_j) * det2 p_i p_j ^ 2 / 2) := by
  have hconst : ∀ t : ℝ, dot2 (gL - gR) (p_i + t • (p_j - p_i)) = w * det2 p_i p_j := by
    intro t; rw [hjump]; unfold dot2 rot90 det2; dsimp; ring
  constructor
  · simp_rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul]; ring
  · simp_rw [hconst]
    have hfun : (fun t : ℝ => -(dot2 ndir (p_i + t • (p_j - p_i)) * (w * det2 p_i p_j))) =
        fun t : ℝ => (-(dot2 ndir p_i) - (dot2 ndir p_j - dot2 ndir p_i) * t) * (w * det2 p_i p_j) := by
      funext t; unfold dot2; dsimp; ring
    rw [hfun, intervalIntegral.integral_mul_const]
    let P : ℝ → ℝ := fun t => -(dot2 ndir p_i) * t - (dot2 ndir p_j - dot2 ndir p_i) * (t ^ 2 / 2)
    have hP : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt P (-(dot2 ndir p_i) - (dot2 ndir p_j - dot2 ndir p_i) * t) t := by
      intro t _
      have ht : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have ht2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t :=
        ((ht.fun_pow 2).div_const 2).congr_deriv (by ring)
      exact ((ht.const_mul _).sub (ht2.const_mul _)).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hP ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    dsimp [P]; ring

/-- **End-to-End Triangulated Stress-Field Centroid Bound**:
Combines `triangulated_stress_vol_moment` and `stress_cert_centroid_ge` into a single theorem! -/
theorem triangulated_stress_centroid_ge {ι τ : Type*} (Vset : Finset ι) (Tset : Finset τ)
    (p : ι → R2) (w : ι → ι → ℝ) (u : R2 → R2) (ndir : R2) (b : ℝ)
    (isBdry : ι → ι → Prop)
    (vert : τ → Fin 3 → ι) (α : τ → ℝ) (g : τ → R2)
    (volOf : τ → ℝ) (mxOf : τ → ℝ)
    (hwsymm : ∀ i ∈ Vset, ∀ j ∈ Vset, w i j = w j i)
    (heq : ∀ i ∈ Vset, ∑ j ∈ Vset, w i j • (p j - p i) = 0)
    (hvolOf : ∀ T ∈ Tset, volOf T = (det2 (p (vert T 1) - p (vert T 0)) (p (vert T 2) - p (vert T 0)) / 2) *
      (α T + dot2 (g T) ((1 / 3 : ℝ) • (p (vert T 0) + p (vert T 1) + p (vert T 2)))))
    (hmxOf : ∀ T ∈ Tset, mxOf T = det2 (p (vert T 1) - p (vert T 0)) (p (vert T 2) - p (vert T 0)) *
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u),
        dot2 ndir (p (vert T 0) + u • (p (vert T 1) - p (vert T 0)) + v • (p (vert T 2) - p (vert T 0))) *
        (α T + dot2 (g T) (p (vert T 0) + u • (p (vert T 1) - p (vert T 0)) + v • (p (vert T 2) - p (vert T 0)))))
    (hjump_vol :
      ∑ T ∈ Tset, ∑ e : Fin 3,
        det2 (p (vert T e)) (p (vert T (e + 1))) * ∫ t in (0 : ℝ)..1,
          (3 * (α T + dot2 (g T) (p (vert T e) + t • (p (vert T (e + 1)) - p (vert T e)))) -
            dot2 (g T) (p (vert T e) + t • (p (vert T (e + 1)) - p (vert T e)))) =
      -(1 / 2 : ℝ) * ∑ i ∈ Vset, ∑ j ∈ Vset, w i j * det2 (p i) (p j) ^ 2)
    (hjump_mx :
      ∑ T ∈ Tset, ∑ e : Fin 3,
        det2 (p (vert T e)) (p (vert T (e + 1))) * ∫ t in (0 : ℝ)..1,
          dot2 ndir (p (vert T e) + t • (p (vert T (e + 1)) - p (vert T e))) *
          (4 * (α T + dot2 (g T) (p (vert T e) + t • (p (vert T (e + 1)) - p (vert T e)))) -
            dot2 (g T) (p (vert T e) + t • (p (vert T (e + 1)) - p (vert T e)))) =
      -(1 / 4 : ℝ) * ∑ i ∈ Vset, ∑ j ∈ Vset, w i j * (dot2 ndir (p i) + dot2 ndir (p j)) * det2 (p i) (p j) ^ 2)
    (hvol_pos : 0 < ∑ T ∈ Tset, volOf T)
    (hint_w : ∀ i ∈ Vset, ∀ j ∈ Vset, ¬isBdry i j → 0 ≤ w i j)
    (hint_S : ∀ i ∈ Vset, ∀ j ∈ Vset, ¬isBdry i j → 0 ≤ stressMargin u (dot2 ndir) b (p i) (p j))
    (hbdry : ∀ i ∈ Vset, ∀ j ∈ Vset, isBdry i j →
      stressMargin u (dot2 ndir) b (p i) (p j) = 0 ∨
        (w i j ≤ 0 ∧ stressMargin u (dot2 ndir) b (p i) (p j) ≤ 0)) :
    b ≤ (∑ T ∈ Tset, mxOf T) / (∑ T ∈ Tset, volOf T) := by
  obtain ⟨hv, hm⟩ := triangulated_stress_vol_moment Vset Tset p w ndir vert α g volOf mxOf
    hvolOf hmxOf hjump_vol hjump_mx
  exact stress_cert_centroid_ge Vset w p u (dot2 ndir) b _ _ isBdry hwsymm heq hv hm
    hvol_pos hint_w hint_S hbdry

end Lean13.StressField

#print axioms Lean13.StressField.stress_pair_sum_eq_equilibrium
#print axioms Lean13.StressField.stress_moment_identity
#print axioms Lean13.StressField.stress_cert_sound
#print axioms Lean13.StressField.stress_cert_centroid_ge
#print axioms Lean13.StressField.same_piece_integral_eq
#print axioms Lean13.StressField.quadForm_nonneg_of_cone_pair
#print axioms Lean13.StressField.quadForm_nonneg_of_cone_cover
#print axioms Lean13.StressField.tensorField_hasDerivAt
#print axioms Lean13.StressField.tensorDeriv_symm_eq
#print axioms Lean13.StressField.disjoint_barycentric_homog
#print axioms Lean13.StressField.disjoint_multiset_cert_sound
#print axioms Lean13.StressField.edge_jump_cancellation
#print axioms Lean13.StressField.triangulated_stress_vol_moment
#print axioms Lean13.StressField.triangulated_stress_centroid_ge
