import FirstBend
open Set
noncomputable section
namespace V13.Shell

variable {K : Set E} {R P U g Y : E}

theorem bendPath (nr : R ≠ g) (step : canStep (R-g) (P-g)) (tail : Walk K g 3 P Y)
    (dir : ‖R-g‖^2 ≤ -3*inner ℝ (R-g) (Y-g)) :
    ∃ V : E, inner ℝ (R-g) V = 0 ∧ ‖V‖^2 = ‖R-g‖^2 ∧
      (reaches (coord g (R-g) (R-g) P) (coord g (R-g) V P) (520/1000) (440/1000) ∨
       reaches (coord g (R-g) (R-g) P) (coord g (R-g) V P) (712/1000) (309/1000)) := by
  let D := ‖R-g‖^2
  have pos : 0 < D := sq_pos_of_pos (norm_sub_pos_iff.mpr nr)
  let b := inner ℝ (R-g) (P-g) / D
  let r := ‖P-g‖^2 / D
  have ub : r ≤ b := div_le_div_of_nonneg_right step pos.le
  have lower {a c d} (test : Bound 3 a c d) : 1/3 ≤ a*r-c*b+d := by
    have z := test tail (R-g)
    change -inner ℝ (R-g) (Y-g) ≤ a*‖P-g‖^2-c*inner ℝ (R-g) (P-g)+d*D at z
    change D ≤ _ at dir
    unfold r b
    field_simp
    linarith only [dir,z]
  obtain ⟨nz,hit⟩ := bend ub (lower tail46) (lower tail51) (lower tail56) (lower tail84)
  let w := Real.sqrt (r-b^2)
  have wpos : 0 < w := Real.sqrt_pos.mpr nz
  have sq : w^2 = r-b^2 := Real.sq_sqrt nz.le
  have rb : ‖P-g‖^2 = r*D := (div_mul_cancel₀ _ pos.ne').symm
  have bb : inner ℝ (R-g) (P-g) = b*D := (div_mul_cancel₀ _ pos.ne').symm
  let W := P-g - b • (R-g)
  let V := w⁻¹ • W
  have right : inner ℝ (R-g) V = 0 := by
    unfold V W
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,bb]
    change w⁻¹*(b*D-b*D) = 0;ring
  have n : ‖W‖^2 = w^2*D := by
    unfold W
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm (R-g) (P-g),bb,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,rb,sq]
    change r*D-2*(b*(b*D))+b^2*D = _
    ring
  have norm : ‖V‖^2 = D := by
    rw [show V=w⁻¹ • W from rfl,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,n,inv_pow,
      inv_mul_cancel_left₀ (sq_pos_of_pos wpos).ne']
  have value : coord g (R-g) V P = w := by
    rw [coord,show V=w⁻¹ • W from rfl,real_inner_smul_left,
      show W=P-g-b • (R-g) from rfl,inner_sub_left,real_inner_self_eq_norm_sq,
      real_inner_smul_left,rb,bb]
    change w⁻¹ * (r*D-b*(b*D))/D = w
    field_simp
    linarith only [sq]
  refine ⟨V,right,norm,?_⟩
  rw [value];exact hit

theorem force {F : Chart K} (h : Body K) (hr : R ∈ K) (hp : P ∈ K)
    (rx : F.x R = 1) (ry : F.y R = 0) (gx : F.x (centroid K) = 0)
    (gy : F.y (centroid K) = 0) {a b : ℤ}
    (hit : reaches (F.x P) (F.y P) ((a:ℝ)/1000) ((b:ℝ)/1000)) :
    F.atPoint a b := by
  obtain ⟨pos,nn,small,large⟩ := hit
  let t := ((b:ℝ)/1000)/F.y P
  let s := ((a:ℝ)/1000)-t*F.x P
  have e : t*F.y P = (b:ℝ)/1000 := div_mul_cancel₀ _ pos.ne'
  have s0 : 0 ≤ s := by
    unfold s t
    field_simp;linarith only [small]
  have h1 : s+t ≤ 1 := by
    unfold s t
    field_simp;linarith only [large]
  obtain ⟨z,mem,x,y⟩ := scalePoint (F:=F) h hr hp s0 (div_nonneg nn pos.le) h1
  refine ⟨z,mem,?_,?_⟩
  · rw [x,rx,gx];unfold s;ring
  rw [y,ry,gy]
  linarith only [e]

end V13.Shell
