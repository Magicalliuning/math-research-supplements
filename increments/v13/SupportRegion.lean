import ChartFrame
open Set
noncomputable section
namespace V13.Shell

def boundOK (l : Plane) :=
  ∃ a b c : ℝ, Bound 4 a b c ∧
    a-b*(l.2.1:ℝ)+c*((l.2.1:ℝ)^2+(l.2.2:ℝ)^2) ≤ (l.1:ℝ)

variable {ι : Type} {v : ι → E} {r : ι}
theorem fromTip {K : Set E} {g R V Y : E}
    (path : Walk K g 4 R Y)
    (ne : R-g ≠ 0) (ort : inner ℝ (R-g) V = 0) (eq : ‖V‖^2 = ‖R-g‖^2)
    {l : Plane} (q : boundOK l) :
    0 ≤ value l (coord g (R-g) (R-g) Y) (coord g (R-g) V Y) := by
  obtain ⟨a,b,c,bd,hi⟩ := q
  have pos := sq_pos_of_pos (norm_pos_iff.mpr ne)
  have val := bd path ((l.2.1:ℝ) • (R-g)+(l.2.2:ℝ) • V)
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,real_inner_comm (R-g) V,ort,
    norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ort,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
    sq_abs,sq_abs,eq] at val
  unfold value coord
  field_simp
  linarith only [val,mul_le_mul_of_nonneg_right hi pos.le]

theorem supportAll (paths : ∀ i, Walk (hull v) (centroid (hull v)) 4 (v r) (v i))
    (h : Body (hull v)) (nz : v r-centroid (hull v) ≠ 0) {V : E}
    (ort : inner ℝ (v r-centroid (hull v)) V = 0)
    (eq : ‖V‖^2 = ‖v r-centroid (hull v)‖^2)
    (valid : ∀ l ∈ faces, boundOK l) :
    (chart h _ V nz eq (ballOfWalk paths)).supports faces := by
  let F := chart h _ V nz eq (ballOfWalk paths)
  intro z hz l hl
  let C := {w | 0 ≤ value l (F.x w) (F.y w)}
  have cv : Convex ℝ C := by
    intro x hx y hy a b ha hb ab
    change 0 ≤ value l (F.x _) (F.y _)
    rw [show a • x + b • y = H (x,b) y by
      change _ = (1-b) • x + b • y;rw [show 1-b = a by linarith],F.affineX,F.affineY]
    have lin : value l ((1-b)*F.x x+b*F.x y) ((1-b)*F.y x+b*F.y y) =
        (1-b)*value l (F.x x) (F.y x)+b*value l (F.x y) (F.y y) := by unfold value;ring
    rw [lin]
    exact add_nonneg (mul_nonneg (by linarith) hx) (mul_nonneg hb hy)
  have gen : range v ⊆ C := by
    rintro _ ⟨i,rfl⟩
    exact fromTip (paths i) nz ort eq (valid l hl)
  exact convexHull_min gen cv hz

end V13.Shell
