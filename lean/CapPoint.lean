import CapError
import Geometry
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom
noncomputable section


structure CapRow where
  b : Z3
  r : ℤ
  u : List ℤ
  y : List ℤ
  deriving Inhabited

def radius : ℤ := 10^12
def ratio (A : CapRow) : ℝ := (A.r:ℝ)/(radius:ℝ)
def radK (A : CapRow) : ℝ := (1-ratio A) * ipR (lift3 A.b) (lift3 A.b)
def meets (A : CapRow) (s : Shape) := coneCap (lift3 A.b) (radK A) s
def hit (A : CapRow) (v : Z3) : Bool :=
  decide (0 ≤ dot3 A.b v ∧
    (radius-A.r) * dot3 A.b A.b * dot3 v v ≤ radius * (dot3 A.b v)^2)
theorem radius_pos : (0:ℝ) < radius := by norm_num [radius]
theorem hit_ok {A : CapRow} {v : Z3} (h : hit A v) : meets A (lift3 v) := by
  rw [hit,decide_eq_true_eq] at h
  have e : ((radius:ℝ)-A.r) * (dot3 A.b A.b:ℝ) * (dot3 v v:ℝ) ≤
      (radius:ℝ) * (dot3 A.b v:ℝ)^2 := by exact_mod_cast h.2
  have hn : 0 ≤ (dot3 A.b v:ℝ) := by exact_mod_cast h.1
  rw [cast_dot] at hn
  simp only [cast_dot] at e
  refine ⟨hn,?_⟩
  unfold radK ratio
  rw [one_sub_div radius_pos.ne',div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact (div_le_iff₀ radius_pos).mpr (by rwa [mul_comm _ (radius:ℝ)])
theorem meets_cone {A : CapRow} (hr : A.r ≤ radius) : Cone (meets A) := by
  have hh : ratio A ≤ 1 :=
    (div_le_one radius_pos).mpr (by exact_mod_cast hr)
  exact cone_radial _ _ (mul_nonneg (sub_nonneg.mpr hh) (ip_nn _))

def corrected (k : ℕ) (B : Band) (Y : Op) (A : CapRow) :=
  pointG Y (den k) B.lo B.hi (diagv (lift3 A.b)) +
    ((B.lo:ℝ)+den k/2)*((B.hi:ℝ)+den k/2)*ratio A*ipR (lift3 A.b) (lift3 A.b)

theorem correct_nonneg {k : ℕ} {B : Band} {W Q : Op} {s : Shape} {L : ℝ}
    (hs : ShapeOK s) (hp : Angular k W Q s L) (hb : window k B (purity W) L)
    (hlo : 0 ≤ B.lo) {A : CapRow} (h : meets A s) :
    0 ≤ corrected k B (rowPT W) A := by
  have e := h.2
  have t : ipR s s = 1 := by simpa only [ipR,sq] using hs.norm
  have r : ipR (lift3 A.b) s = ipR s (lift3 A.b) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [t,mul_one,radK,r] at e
  rw [corrected,← norm_diag]
  exact lower_on_cap (pt_hermitian hp.herm) hp.spectrum (diagv_norm hs)
    (ipR_diag _ _) hp.eigen (step_pos _) (by exact_mod_cast hlo)
    hb.1 hb.2.1 (by rw [norm_diag]; exact e)

end
end Wave.Edge

#print axioms Wave.Edge.correct_nonneg
