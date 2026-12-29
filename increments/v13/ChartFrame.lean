import ShellC0
import ShellC1
import Section

open Set MeasureTheory
noncomputable section
namespace V13.Shell

variable {ι : Type} [Fintype ι] {v : ι → E} {r : ι}
variable {K : Set E} {g A R V : E}

def coord (g R U z : E) := inner ℝ U (z-g) / ‖R‖^2

theorem coordRule (g R U p z : E) (t : ℝ) :
    coord g R U (H (p,t) z) = (1-t)*coord g R U p + t*coord g R U z := by
  simp only [coord,H,inner_sub_right,inner_add_right,real_inner_smul_right];ring

theorem coordMean (h : Body K) (R U : E) :
    (∫ z in K, coord (centroid K) R U z) = 0 := by
  have e : coord (centroid K) R U =
      aff (-(inner ℝ U (centroid K) / ‖R‖^2)) ((‖R‖^2)⁻¹ • U) := by
    funext z
    rw [coord,aff,inner_sub_right,real_inner_smul_left];ring
  rw [e,affMean h]
  unfold aff
  rw [real_inner_smul_left];ring

theorem stepRadius (e : canStep A R) : ‖R‖ ≤ ‖A‖ := by
  have p := e.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  by_contra! bad
  have q := mul_lt_mul_of_pos_right bad ((norm_nonneg _).trans_lt bad)
  linarith only [p,q]

theorem walkRadius {n : ℕ} (path : Walk K g n R A) : ‖A-g‖ ≤ ‖R-g‖ := by
  induction path with
  | nil _ => exact le_rfl
  | cons _ e _ ih => exact ih.trans (stepRadius e)

def chart (h : Body K) (R V : E) (nz : R ≠ 0) (eq : ‖V‖^2 = ‖R‖^2)
    (ball : ∀ z ∈ K, ‖z-centroid K‖ ≤ ‖R‖) : Chart K := by
  have bound (U : E) (same : ‖U‖^2 = ‖R‖^2) (z : E) (hz : z ∈ K) :
      |coord (centroid K) R U z| ≤ 1 := by
    have pos := sq_pos_of_pos (norm_pos_iff.mpr nz)
    rw [coord,abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul]
    apply (abs_real_inner_le_norm _ _).trans
    rw [sq]
    exact mul_le_mul (le_of_sq_le_sq same.le (norm_nonneg _)) (ball _ hz)
      (norm_nonneg _) (norm_nonneg _)
  exact ⟨coord (centroid K) R R,coord (centroid K) R V,by unfold coord;fun_prop,
    by unfold coord;fun_prop,coordRule _ _ _,coordRule _ _ _,coordMean h _ _,
    coordMean h _ _,bound _ rfl,bound _ eq⟩

omit [Fintype ι] in
theorem ballOfWalk {n : ℕ}
    (paths : ∀ i, Walk (hull v) (centroid (hull v)) n (v r) (v i)) :
    ∀ z ∈ hull v, ‖z-centroid (hull v)‖ ≤ ‖v r-centroid (hull v)‖ := by
  intro z hz
  rw [← dist_eq_norm,← Metric.mem_closedBall]
  apply convexHull_min _ (convex_closedBall _ _) hz
  rintro _ ⟨i,rfl⟩
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact walkRadius (paths i)

theorem scalePoint {F : Chart K} (h : Body K) {P Q : E} (hp : P ∈ K) (hq : Q ∈ K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (le : a+b ≤ 1) :
    ∃ z ∈ K, F.x z = a*F.x P+b*F.x Q+(1-a-b)*F.x (centroid K) ∧
      F.y z = a*F.y P+b*F.y Q+(1-a-b)*F.y (centroid K) := by
  have hc := interior_subset h.inside
  by_cases e : a = 1
  · have eb : b = 0 := by linarith
    exact ⟨P,hp,by simp [e,eb],by simp [e,eb]⟩
  have pa : 0 < 1-a := by have u : a < 1 := lt_of_le_of_ne (by linarith) e;linarith
  let t := b/(1-a)
  have small : 0 ≤ t := div_nonneg hb pa.le
  have big : t ≤ 1 := (div_le_iff₀ pa).mpr (by linarith)
  let Y := H (centroid K,t) Q
  have mem : Y ∈ K := h.convex hc hq (sub_nonneg.mpr big) small (sub_add_cancel _ _)
  refine ⟨H (P,1-a) Y,h.convex hp mem (by simp [ha]) pa.le (sub_add_cancel _ _),?_,?_⟩
  · unfold Y t;rw [F.affineX,F.affineX];field_simp;ring
  · unfold Y t;rw [F.affineY,F.affineY];field_simp;ring

end V13.Shell
