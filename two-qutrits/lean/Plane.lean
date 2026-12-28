import Mix
open Matrix Zeta2
open scoped ComplexOrder Kronecker
namespace Wave.Cube
noncomputable section

theorem vv_scale (x y : V3) (r : ℝ) : vv (r • x) y = r * vv x y := by
  simp [vv,smul_dotProduct,Complex.real_smul,Complex.mul_re]
theorem vv_scale' (x y : V3) (r : ℝ) : vv x (r • y) = r * vv x y := by
  rw [vv_comm,vv_scale,vv_comm]
theorem weighted (a b c : ℝ) (ha : 0 < a) (hp : c*c ≤ a*b) (x y : V3) :
    0 ≤ a * ss x + b * ss y + 2*c * vv x y := by
  have h := vv_pos (a • x + c • y)
  simp only [vv_add,vv_add',vv_scale,vv_scale',vv_comm y x] at h
  apply nonneg_of_mul_nonneg_left _ ha
  unfold ss
  linarith only [h,mul_nonneg (sub_nonneg.mpr hp) (vv_pos y)]
theorem balance (a b c : ℝ) (ha : 0 < a) (hp : c*c ≤ a*b) (x y z u v w : V3) :
    0 ≤ a * three x y z + b * comp u v w + 2*c * mix3 x y z u v w := by
  have hh := weighted (2*a) (b/2) c (by linarith) (by linarith) y v
  unfold three comp mix3
  linarith only [hh,weighted a b c ha hp x u, weighted a b c ha hp z w]
theorem balanceL (h : Four) (Z : Pair) (x y : V3) :
    0 ≤ 58 * valB (gg h) x y +
      10 * (valB (hat (leanL Z)) x y - valB (leanL Z) x y / 2) +
      40 * valB (hh h Z) x y := by
  rw [gram_form,comp_left,cross_left]
  rw [show (40:ℝ) = 2*20 by norm_num]
  exact balance 58 10 20 (by norm_num) (by norm_num) _ _ _ _ _ _

theorem balanceR (a b c : ℝ) (ha : 0 < a) (hp : c*c ≤ a*b) (h : Four) (Z : Pair) (x y : V3) :
    0 ≤ a * (valB (hat (gg h)) x y - valB (gg h) x y) +
      b * ((valB (hat (leanR Z)) x y + valB (leanR Z) x y)/2) +
      2*c * valB (hh h Z) x y := by
  rw [gram_complement,comp_right,cross_right]
  exact balance a b c ha hp _ _ _ _ _ _

def core (h : Four) (Z : Pair) : Bl :=
  (23:ℝ) • leanL Z - (13:ℝ) • hat (leanL Z) +
    (37:ℝ) • leanR Z + (10:ℝ) • hat (leanR Z) +
    (36:ℝ) • (hat (leanN Z) - leanN Z) - (46:ℝ) • gg h +
    (58:ℝ) • hat (gg h) - (40:ℝ) • (hh h Z + dual (hh h Z))

theorem sig_core (h : Four) (Z : Pair) : symB (core h Z) := by
  simp only [symB,core,dual_sub,dual_add,dual_smul,dual_hat,sigL,sigN,sigR,sigG,dual_invol,
    add_comm (dual (hh h Z)) (hh h Z)]

theorem pos_core (h : Four) (Z : Pair) (hz : ∀ i, (Z i).trace = 0) :
    okB (core h Z) := by
  intro x y
  have gp : 0 ≤ valB (gg h) x y := by rw [gram_form]; exact three_pos _ _ _
  have lp : 0 ≤ valB (leanL Z) x y := by rw [← traceV]; exact norm_trace_nonneg _
  have rp : 0 ≤ valB (hat (leanR Z)) x y - valB (leanR Z) x y := by
    rw [← traceW]; exact norm_trace_nonneg _
  simp only [core,val_add,val_sub,val_smul,val_dual]
  linarith only [lp,rp,gp,first_bound hz x y,balanceR 58 47 (-40) (by norm_num)
    (by norm_num) h Z x y]

theorem pos_pt_core (h : Four) (Z : Pair) (hz : ∀ i, (Z i).trace = 0) :
    okB (hat (core h Z) - core h Z) := by
  intro x y
  have rp : 0 ≤ valB (hat (leanR Z)) x y - valB (leanR Z) x y := by
    rw [← traceW]; exact norm_trace_nonneg _
  have e : hat (dual (hh h Z)) = 0 := by
    rw [← dual_hat,zero_h]
    funext i j
    simp [dual]
  simp only [core,hat_add,hat_sub,hat_smul,hat_hat,e,zero_h,add_zero,smul_zero,sub_zero,
    val_add,val_sub,val_smul,val_dual]
  linarith only [rp,second_bound hz x y,balanceL h Z x y,balanceR 12 46 20 (by norm_num)
    (by norm_num) h Z x y]

def patch (h : Four) (Z Y : Pair) : Bl := core h Z + (3:ℝ) • hat (leanR Y)

theorem sep_patch (h : Four) (Z Y : Pair) (hz : ∀ i, (Z i).trace = 0) :
    Sep (packB (patch h Z Y)) := by
  apply sep_block
  · have he := sig_core h Z
    unfold symB at *
    simp only [patch,dual_add,dual_smul,dual_hat,he,sigR]
  · intro x y
    rw [patch,val_add,val_smul,val_hat]
    apply add_nonneg (pos_core h Z hz _ _)
    simp only [leanR,q_RR]
    exact mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (add_nonneg (vv_pos _) (vv_pos _)) (vv_pos _)) (vv_pos _))
  · intro x y
    have hy : 0 ≤ valB (hat (leanR Y)) x y := by
      rw [val_hat]
      simp only [leanR,q_RR]
      exact add_nonneg (add_nonneg (add_nonneg (vv_pos _) (vv_pos _)) (vv_pos _)) (vv_pos _)
    have hq := pos_pt_core h Z hz x y
    rw [val_sub] at hq
    simp only [patch,hat_add,hat_smul,hat_hat,val_sub,val_add,val_smul]
    linarith only [hy,hq]
end
end Wave.Cube
#print axioms Wave.Cube.pos_core
#print axioms Wave.Cube.pos_pt_core
#print axioms Wave.Cube.sep_patch

