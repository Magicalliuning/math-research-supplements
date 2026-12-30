import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

namespace YangMillsAxialLorentz
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Set Matrix
noncomputable section

/-- Axial boost after a spatial half-turn when s=-1. -/
def mat (s c b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![s*c,0,0,b; 0,s,0,0; 0,0,1,0; s*b,0,0,c]
def action (s c b : ℝ) : Spacetime →L[ℝ] Spacetime := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (mat s c b)

theorem components (s c b : ℝ) (x : Spacetime) :
    (action s c b x).ofLp = ![s*c*x 0 + b*x 3, s*x 1, x 2, s*b*x 0+c*x 3] := by
  funext i
  fin_cases i <;> simp [action,mat,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem spatial_sq (x : Spacetime) : ‖spatial x‖^2 = (x 0)^2+(x 1)^2+(x 2)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [spatial,Fin.sum_univ_succ,add_assoc]

private theorem inverse_product {s c b : ℝ} (sg : s=1 ∨ s= -1) (h : c^2-b^2=1) :
    mat s c b * mat s c (-s*b) = 1 := by
  rcases sg with rfl|rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [mat,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;> nlinarith

private theorem det_mat {s c b : ℝ} (sg : s=1 ∨ s= -1) (h : c^2-b^2=1) :
    (mat s c b).det = 1 := by
  rw [Matrix.det_succ_row (i := (1 : Fin 4)),Fin.sum_univ_four]
  have minor : (mat s c b).submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove =
      !![s*c,0,b;0,1,0;s*b,0,c] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [minor]
  change _*0*_ + _*s*Matrix.det !![s*c,0,b;0,1,0;s*b,0,c] + _*0*_ + _*0*_ = 1
  have hm : Matrix.det !![s*c,0,b;0,1,0;s*b,0,c] = s*(c^2-b^2) := by
    rw [Matrix.det_fin_three]
    change s*c*1*c - s*c*0*0 - 0*0*c + 0*0*(s*b) + b*0*0 - b*1*(s*b) = _
    ring
  rw [hm,h]
  rcases sg with rfl|rfl <;> norm_num

private def axialUnit {s c b : ℝ} (sg : s=1 ∨ s= -1) (h : c^2-b^2=1) :
    (Spacetime →L[ℝ] Spacetime)ˣ where
  val := action s c b
  inv := action s c (-s*b)
  val_inv := by rw [action,action,← map_mul,inverse_product sg h,map_one]
  inv_val := by
    have sq : c^2-(-s*b)^2=1 := by rcases sg with rfl|rfl <;> nlinarith
    have hh : -s*(-s*b)=b := by rcases sg with rfl|rfl <;> ring
    have back := inverse_product sg sq
    rw [hh] at back
    rw [action,action,← map_mul,back,map_one]

private theorem square_action {s c b : ℝ} (sg : s=1 ∨ s= -1) (h : c^2-b^2=1) (x : Spacetime) :
    minkowskiSquare (action s c b x) = minkowskiSquare x := by
  have h0 := congrFun (components s c b x) 0
  have h1 := congrFun (components s c b x) 1
  have h2 := congrFun (components s c b x) 2
  have h3 := congrFun (components s c b x) 3
  unfold minkowskiSquare
  rw [spatial_sq,spatial_sq]
  change ((action s c b x).ofLp 3)^2 - _ = (x 3)^2-_
  rw [h0,h1,h2,h3]
  rcases sg with rfl|rfl <;> simp <;> linear_combination ((x 3)^2-(x 0)^2)*h

theorem time_nonneg_of_cone {x : Spacetime} (hx : x ∈ forwardCone) : 0 ≤ x 3 :=
  (norm_nonneg (spatial x)).trans hx

theorem axial_le_time {x : Spacetime} (hx : x ∈ forwardCone) : |x 0| ≤ x 3 := by
  have hs := spatial_sq x
  have ht := time_nonneg_of_cone hx
  have hh : ‖spatial x‖^2 ≤ (x 3)^2 := (sq_le_sq₀ (norm_nonneg _) ht).mpr hx
  exact (sq_le_sq₀ (abs_nonneg _) ht).mp (by rw [sq_abs]; nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)])

private theorem cone_into {s c b : ℝ} (sg : s=1 ∨ s= -1) (h : c^2-b^2=1)
    (hc : |b| ≤ c) {x : Spacetime} (hx : x ∈ forwardCone) : action s c b x ∈ forwardCone := by
  have ht := time_nonneg_of_cone hx
  have hx0 := axial_le_time hx
  have ha : |s*b*x 0| ≤ c*x 3 := by
    rw [abs_mul,abs_mul,show |s|=1 by rcases sg with rfl|rfl <;> norm_num,one_mul]
    exact mul_le_mul hc hx0 (abs_nonneg _) ((abs_nonneg _).trans hc)
  have ht' : 0 ≤ time (action s c b x) := by
    change 0 ≤ (action s c b x).ofLp 3
    rw [components]
    change 0 ≤ s*b*x 0+c*x 3
    linarith [neg_abs_le (s*b*x 0)]
  have sq := square_action sg h x
  unfold minkowskiSquare at sq
  have orig : ‖spatial x‖^2 ≤ (time x)^2 := (sq_le_sq₀ (norm_nonneg _) ht).mpr hx
  exact (sq_le_sq₀ (norm_nonneg _) ht').mp (by linarith)

def lorentz {s c b : ℝ} (sg : s=1 ∨ s= -1) (h : c^2-b^2=1) (hc : |b| ≤ c) : ProperLorentz := by
  refine ⟨axialUnit sg h,?_,square_action sg h,fun x => ⟨?_,cone_into sg h hc⟩⟩
  · change LinearMap.det ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (mat s c b)).toLinearMap) = 1
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]
    exact det_mat sg h
  · intro hx
    have hi : c^2-(-s*b)^2=1 := by rcases sg with rfl|rfl <;> nlinarith
    have hc' : |-s*b| ≤ c := by rcases sg with rfl|rfl <;> simpa using hc
    have hy := cone_into sg hi hc' hx
    exact (show action s c (-s*b) (action s c b x) = x from DFunLike.congr_fun (axialUnit sg h).inv_val x) ▸ hy

/-- The Euclidean inverse transpose of the spacetime action with reversed boost. -/
theorem dual_action {s c b : ℝ} (sg : s=1 ∨ s= -1) (h : c^2-(-b)^2=1) (hc : |-b| ≤ c) :
    (lorentz sg h hc).val.inv.adjoint = action s c b := by
  change (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (mat s c (-s*(-b)))).adjoint = Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (mat s c b)
  change star (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) (mat s c (-s*(-b)))) = _
  rw [← map_star]
  congr 1
  rcases sg with rfl|rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_apply,mat]

end
end YangMillsAxialLorentz
