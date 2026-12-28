import Mathlib
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace YangMillsBoostDensity
open MeasureTheory Set
noncomputable section

/-- Lorentz observer variable u=cosh r, 1<u<2. Integrating its angular
coordinate gives this interval condition for an observed energy y. -/
def cell (E q y : ℝ) := {u : ℝ | u ∈ Ioo 1 2 ∧ |y-E*u| < q*Real.sqrt (u^2-1)}
def density (E q y : ℝ) := (∫ u in cell E q y, (2-u)) / (2*q)

theorem open_cell (E q y : ℝ) : IsOpen (cell E q y) :=
  isOpen_Ioo.inter <| isOpen_lt (f := fun u : ℝ => |y-E*u|) (g := fun u : ℝ => q*Real.sqrt (u^2-1)) (by fun_prop) (by fun_prop)

theorem strip {E q y : ℝ} (hE : 0 < E) (hq : 0 ≤ q) :
    cell E q y ⊆ Ioo ((y-2*q)/E) ((y+2*q)/E) := by
  intro u hu
  obtain ⟨⟨u1,u2⟩,hy⟩ := hu
  have sq : Real.sqrt (u^2-1) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith [sq_nonneg (2-u), mul_pos (by linarith : 0<2+u) (sub_pos.mpr u2)])
  have ha := hy.trans_le (mul_le_mul_of_nonneg_left sq hq)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ha
  exact ⟨(div_lt_iff₀ hE).mpr (by linarith [mul_comm E u]),(lt_div_iff₀ hE).mpr (by linarith [mul_comm E u])⟩

theorem cap {E q y : ℝ} (hE : 0 < E) (hq : 0 < q) : density E q y ≤ 2/E := by
  let U := cell E q y
  let I := Ioo ((y-2*q)/E) ((y+2*q)/E)
  have sub : U ⊆ I := strip hE hq.le
  have fi : volume I < ⊤ := by simp [I,Real.volume_Ioo]
  have fu : volume U < ⊤ := lt_of_le_of_lt (measure_mono sub) fi
  have intg : IntegrableOn (fun u : ℝ => 2-u) U := by
    apply Integrable.mono' (integrableOn_const fu.ne (C := (1:ℝ))) (by fun_prop)
    filter_upwards [ae_restrict_mem (μ:=volume) (open_cell E q y).measurableSet] with u hu
    exact abs_le.mpr ⟨by linarith [hu.1.2],by linarith [hu.1.1]⟩
  have up : (∫ u in U, (2-u)) ≤ volume.real I := by
    calc
      _ ≤ ∫ _u in U, (1:ℝ) := by
        apply integral_mono_ae intg (integrableOn_const fu.ne)
        filter_upwards [ae_restrict_mem (μ:=volume) (open_cell E q y).measurableSet] with u hu
        linarith [hu.1.1]
      _ = volume.real U := by simp
      _ ≤ volume.real I := measureReal_mono sub fi.ne
  have ord : (y-2*q)/E ≤ (y+2*q)/E := div_le_div_of_nonneg_right (by linarith) hE.le
  have width : volume.real I = 4*q/E := by
    simp [I,Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr ord)]
    ring
  rw [width] at up
  apply (div_le_iff₀ (by positivity : 0<2*q)).mpr
  exact up.trans_eq (by ring)

theorem interior_positive {E q y : ℝ} (hE : 0<E) (hq : 0<q) (lo : E<y) (hi : y<2*E) :
    0 < density E q y := by
  let U := cell E q y
  have hpoint : y/E ∈ U := by
    have a : 1<y/E := (one_lt_div hE).mpr lo
    have b : y/E<2 := (div_lt_iff₀ hE).mpr hi
    refine ⟨⟨a,b⟩,?_⟩
    rw [show E*(y/E)=y by field_simp,sub_self,abs_zero]
    exact mul_pos hq (Real.sqrt_pos.mpr (by nlinarith [mul_pos (by linarith : 0<y/E+1) (sub_pos.mpr a)]))
  have fin : volume U < ⊤ := lt_of_le_of_lt (measure_mono (show U ⊆ Ioo (1:ℝ) 2 from fun _ h => h.1)) (by simp [Real.volume_Ioo])
  have integr : IntegrableOn (fun u : ℝ => 2-u) U := by
    apply Integrable.mono' (integrableOn_const fin.ne (C := (1:ℝ))) (by fun_prop)
    filter_upwards [ae_restrict_mem (μ:=volume) (open_cell E q y).measurableSet] with u hu
    exact abs_le.mpr ⟨by linarith [hu.1.2],by linarith [hu.1.1]⟩
  have pos : 0 < ∫ u in U, (2-u) := by
    have nn : 0 ≤ᵐ[volume.restrict U] fun u : ℝ => 2-u :=
      (ae_restrict_mem (μ:=volume) (open_cell E q y).measurableSet).mono fun _ hu => (sub_pos.mpr hu.1.2).le
    apply (integral_pos_iff_support_of_nonneg_ae nn integr).2
    have sub : U ⊆ Function.support (fun u : ℝ => 2-u) := fun _ hu => (sub_pos.mpr hu.1.2).ne'
    have huvol : 0 < volume U := (open_cell E q y).measure_pos volume ⟨_,hpoint⟩
    calc
      0 < (volume.restrict U) U := by simpa [(open_cell E q y).measurableSet] using huvol
      _ ≤ _ := measure_mono sub
  exact div_pos pos (by positivity)
end
end YangMillsBoostDensity
