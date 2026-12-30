import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Degree-four scalar upper tests on the signed mixed spectrum.
The variables in the moment comparison include the endpoint contribution. -/
noncomputable section
namespace Clone2.Quartic

def den (s : ℝ) := (s-2)*(s+1)^2
def loss (x : ℝ) := (2-x)*(x+1)^2
def num (s r x : ℝ) := s^2-3+s*x+x^2+loss x*((s-x)*r^2-2*r)

theorem factor (s r x : ℝ) :
    (s-x)*num s r x - den s = loss x * (1-r*(s-x))^2 := by
  unfold num loss den
  ring

theorem bound {s x : ℝ} (hs : 2 < s) (hx : x ≤ 2) (r : ℝ) :
    den s / (s-x) ≤ num s r x := by
  have h : 0 ≤ loss x := mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)
  apply (div_le_iff₀ (by linarith : 0 < s-x)).mpr
  linarith only [factor s r x,mul_nonneg h (sq_nonneg (1-r*(s-x)))]

structure Data where
  base : ℝ
  d : ℝ
  e : ℝ

def Data.cost (m : Data) (r : ℝ) := m.base + r^2*m.e - 2*r*m.d

/-- Residual test with the singular case stated separately. -/
def Data.passes (m : Data) : Prop :=
  if m.e = 0 then m.base ≤ 0 else m.e*m.base ≤ m.d^2

def Data.regular (m : Data) : Prop := 0 ≤ m.e ∧ (m.e = 0 → m.d = 0)

theorem square (m : Data) (r : ℝ) :
    m.e*m.cost r = (m.e*r-m.d)^2 + m.e*m.base - m.d^2 := by
  unfold Data.cost
  ring

theorem best (m : Data) (h : m.regular) :
    m.passes ↔ ∃ r, m.cost r ≤ 0 := by
  unfold Data.passes
  split_ifs with he
  · simp [Data.cost,he,h.2 he]
  have hp := lt_of_le_of_ne h.1 (Ne.symm he)
  constructor
  · intro hm
    refine ⟨m.d/m.e, ?_⟩
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [square,mul_div_cancel₀ _ he,mul_zero]
    linarith
  · rintro ⟨r,hr⟩
    linarith only [square m r,mul_nonpos_of_nonneg_of_nonpos h.1 hr,sq_nonneg (m.e*r-m.d)]

def moments (s endpoint m0 m1 m2 m3 m4 : ℝ) : Data :=
  let d := 2*m0+3*m1-m3
  ⟨(endpoint-s)*den s + (s^2-3)*m0+s*m1+m2, d, s*d-2*m1-3*m2+m4⟩

def spectral {I : Type} [Fintype I] (s endpoint : ℝ) (x w : I → ℝ) :=
  moments s endpoint (∑ i,w i) (∑ i,w i*x i) (∑ i,w i*x i^2)
    (∑ i,w i*x i^3) (∑ i,w i*x i^4)

variable {I : Type} [Fintype I]

theorem formula (s endpoint : ℝ) (x w : I → ℝ) (r : ℝ) :
    (spectral s endpoint x w).cost r =
      (endpoint-s)*den s + ∑ i, w i * num s r (x i) := by
  have eq (i) : w i * num s r (x i) =
      (s^2-3)*w i + s*(w i*x i)+w i*x i^2 +
      r^2*(s*(2*w i + 3*(w i*x i)-w i*x i^3)-2*(w i*x i)-3*(w i*x i^2)+w i*x i^4) -
      2*r*(2*w i+3*(w i*x i)-w i*x i^3) := by unfold num loss;ring
  simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Data.cost,spectral,moments]
  ring

theorem spectral_regular {s : ℝ} (hs : 2 < s) (endpoint : ℝ) (x w : I → ℝ)
    (hx : ∀ i, x i ≤ 2) (hw : ∀ i, 0 ≤ w i) : (spectral s endpoint x w).regular := by
  let m := spectral s endpoint x w
  have hd : m.d = ∑ i,w i*loss (x i) := by
    have h (i) : w i*loss (x i) = 2*w i+3*(w i*x i)-w i*x i^3 := by unfold loss;ring
    simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,m,spectral,moments]
  have he : m.e = ∑ i,(s-x i)*(w i*loss (x i)) := by
    have h (i) : (s-x i)*(w i*loss (x i)) =
        s*(w i*loss (x i))-2*(w i*x i)-3*(w i*x i^2)+w i*x i^4 := by unfold loss;ring
    simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← hd]
    rfl
  have hpos i : 0 ≤ w i*loss (x i) :=
    mul_nonneg (hw i) (mul_nonneg (sub_nonneg.mpr (hx i)) (sq_nonneg _))
  have hlo : (s-2)*m.d ≤ m.e := by
    rw [hd,he,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [hx i]) (hpos i)
  have hn : 0 ≤ m.d := hd.symm ▸ Finset.sum_nonneg (fun i _ => hpos i)
  have hp := sub_pos.mpr hs
  exact ⟨(mul_nonneg hp.le hn).trans hlo,fun hz => le_antisymm
    (nonpos_of_mul_nonpos_right (hlo.trans_eq hz) hp) hn⟩

theorem sufficient {s : ℝ} (hs : 2 < s) (endpoint : ℝ) (x w : I → ℝ)
    (hx : ∀ i, x i ≤ 2) (hw : ∀ i, 0 ≤ w i)
    (hp : (spectral s endpoint x w).passes) :
    endpoint + ∑ i, w i / (s-x i) ≤ s := by
  obtain ⟨r,hr⟩ := (best _ (spectral_regular hs endpoint x w hx hw)).mp hp
  rw [formula] at hr
  have hd : 0 < den s := mul_pos (by linarith) (sq_pos_of_pos (by linarith))
  have hle : den s * (∑ i, w i / (s-x i)) ≤ ∑ i, w i * num s r (x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_div_assoc, mul_comm (den s), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (bound hs (hx i) _) (hw i)
  apply (mul_le_mul_iff_right₀ hd).mp
  linarith

end Clone2.Quartic
