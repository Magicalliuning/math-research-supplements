import EndpointIteration

noncomputable section
namespace Clone2.Bounds
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P D : Projector E) (b : ℝ) (z : E)

def advance (v : E) := b • v + (b-1) • residual P D b z v

theorem closed_advance {v : E} (hv : D.f v = v) :
    D.f (advance P D b z v) = advance P D b z v := by
  simp only [advance,residual,map_add,map_sub,map_smul,D.idem,hv]

theorem next_res (hb : 1 < b) {v : E} (hv : D.f v = v) :
    residual P D b (b • z) (advance P D b z v) =
      twist P D (residual P D b z v) := by
  let r := residual P D b z v
  have dr : D.f r = r := by simp only [r,residual,map_sub,D.idem,hv]
  have hr : D.f (trial P b (b • z) (advance P D b z v)) =
      b • D.f (trial P b z v) - (2:ℝ) • D.f (P.f r) := by
    have he : b • z - advance P D b z v = b • (z-v)-(b-1) • r := by
      unfold advance
      rw [smul_sub]
      unfold r
      abel
    have hh : (2/(b-1))*(b-1) = 2 := div_mul_cancel₀ _ (by linarith)
    simp only [trial,he,map_sub,map_smul,smul_sub]
    rw [smul_smul (2/(b-1)) (b-1),hh,smul_comm (2/(b-1)) b,smul_comm (2/(b-1)) b]
  rw [residual,hr,twist_eq,dr,advance]
  change b • D.f (trial P b z v) - (2:ℝ) • D.f (P.f r) - (b • v+(b-1) • r) =
    r - (2:ℝ) • D.f (P.f r)
  rw [sub_smul,one_smul]
  have e : D.f (trial P b z v) = r + v := (sub_add_cancel _ _).symm
  rw [e,smul_add]
  abel

theorem blend (u v w t : E) :
    residual P D b ((2:ℝ) • u-v) ((2:ℝ) • w-t) =
      (2:ℝ) • residual P D b u w - residual P D b v t := by
  simp only [residual,trial,map_sub,map_smul]
  module

theorem scale_res (t : ℝ) (v : E) :
    residual P D b (t • z) (t • v) = t • residual P D b z v := by
  unfold residual trial
  simp only [map_smul,map_sub]
  module

def numerator (v : E) : ℕ → E
  | 0 => v
  | 1 => advance P D b z v
  | n+2 => (2:ℝ) • advance P D b (cheb b (n+1) • z) (numerator v (n+1)) - numerator v n

def iterate (v : E) (n : ℕ) := (cheb b n)⁻¹ • numerator P D b z v n

theorem closed_num {v : E} (hv : D.f v = v) (n : ℕ) :
    D.f (numerator P D b z v n) = numerator P D b z v n := by
  induction n using Nat.twoStepInduction with
  | zero => exact hv
  | one => exact closed_advance _ _ _ _ hv
  | more n h k =>
    rw [numerator,map_sub,map_smul,closed_advance _ _ _ _ k,h]

theorem closed_iterate {v : E} (hv : D.f v = v) (n : ℕ) :
    D.f (iterate P D b z v n) = iterate P D b z v n := by
  rw [iterate,map_smul,closed_num P D b z hv]

theorem numerator_res (hb : 1 < b) {v : E} (hv : D.f v = v) (n : ℕ) :
    residual P D b (cheb b n • z) (numerator P D b z v n) =
      (wave (twist P D) (residual P D b z v) n).1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb,numerator,wave]
  | one => rw [cheb,numerator,next_res P D b z hb hv,wave_one]
  | more n h k =>
    rw [cheb,numerator,sub_smul,mul_assoc (2:ℝ) b,mul_smul (2:ℝ),mul_smul b,blend,
      next_res P D b _ hb (closed_num P D b z hv (n+1)),k,h,wave_next]

theorem contraction (hb : 1 < b) {v : E} (hv : D.f v = v) (n : ℕ) :
    cheb b n ^ 2 * en (residual P D b z (iterate P D b z v n)) ≤
      en (residual P D b z v) := by
  rw [← scale, ← scale_res, iterate, smul_inv_smul₀ (grows hb n).1.ne',
    numerator_res P D b z hb hv]
  exact wave_bound _ _ _ _

end Clone2.Bounds
