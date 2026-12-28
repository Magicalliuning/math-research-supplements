import RankVolume
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/- Squared moduli turn ordinary planar Lebesgue measure on the unit
disk into a constant multiple of one-dimensional Lebesgue measure. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

open Metric

def disk := closedBall (0:ℂ) 1
def area := volume (ball (0:ℂ) 1)
def sq (z : ℂ) : ℝ := ‖z‖ ^ 2

lemma sq_cont : Continuous sq := by unfold sq; fun_prop

lemma disk_sq :
    (volume.restrict disk).map sq = area • volume.restrict (Icc (0:ℝ) 1) := by
  have : IsFiniteMeasure (volume.restrict disk) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply sq_cont.measurable measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage sq_cont.measurable),
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with hn|hp
  · have e : sq ⁻¹' Iic t ∩ disk = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact not_le.mpr hn ((sq_nonneg _).trans hx.1)
    rw [e, show Iic t ∩ Icc (0:ℝ) 1 = ∅ from eq_empty_of_forall_notMem
      (fun _ hx => not_le.mpr hn (hx.2.1.trans hx.1)), measure_empty, measure_empty, mul_zero]
  · have ht := le_min hp zero_le_one
    have ed : sq ⁻¹' Iic t ∩ disk = closedBall (0:ℂ) (Real.sqrt (min t 1)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, sq, disk, mem_closedBall, dist_zero_right,
        Real.le_sqrt (norm_nonneg _) ht, le_min_iff]
      exact and_congr_right fun _ => by
        constructor <;> intro h <;> nlinarith [norm_nonneg x]
    have ei : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 (min t 1) := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
    rw [ed, ei, Measure.addHaar_closedBall volume _ (Real.sqrt_nonneg _),
      Complex.finrank_real_complex, Real.sq_sqrt ht, Real.volume_Icc, sub_zero, mul_comm]
    rfl

abbrev CVec (m : ℕ) := Fin m → ℂ

def squares {m : ℕ} (z : CVec m) : Vec m := fun i => sq (z i)
def box (m : ℕ) : Set (CVec m) := univ.pi (fun _ => disk)
def unitBox (m : ℕ) : Set (Vec m) := univ.pi (fun _ => Icc 0 1)

lemma squares_cont {m : ℕ} : Continuous (squares (m := m)) :=
  continuous_pi fun i => sq_cont.comp (continuous_apply i)

lemma squares_box (m : ℕ) :
    (volume.restrict (box m)).map squares = area ^ m • volume.restrict (unitBox m) := by
  let ρ := (volume : Measure ℂ).restrict disk
  have : IsFiniteMeasure ρ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  let ν := (volume : Measure ℝ).restrict (Icc 0 1)
  have hd : ρ.map sq = area • ν := disk_sq
  have hpi : Measure.pi (fun _ : Fin m => ρ.map sq) =
      area ^ m • Measure.pi (fun _ : Fin m => ν) := by
    apply Measure.pi_eq
    intro s _
    simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, hd, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [box, unitBox, volume_pi, volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  exact (Measure.pi_map_pi (f := fun _ => sq) (fun _ => sq_cont.measurable.aemeasurable)).trans hpi

variable {m : ℕ}

def cell (m : ℕ) := {x : Vec m | 0 ≤ x ∧ ∑ i, x i ∈ Ioc (0:ℝ) 1}

def shell (m : ℕ) := {x : CVec m | ∑ i, ‖x i‖^2 ∈ Ioc (0:ℝ) 1}

lemma cell_meas (m : ℕ) : MeasurableSet (cell m) :=
  measurableSet_Ici.inter (measurableSet_Ioc.preimage (by fun_prop : Measurable
    (fun x : Vec m => ∑ i, x i)))

lemma shell_meas (m : ℕ) : MeasurableSet (shell m) :=
  measurableSet_Ioc.preimage (by fun_prop : Measurable (fun x : CVec m => ∑ i, ‖x i‖^2))

lemma cell_le {x : Vec m} (hx : x ∈ cell m) (i) : x i ≤ 1 :=
  (Finset.single_le_sum (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2.2

lemma shell_eq_preimage (m : ℕ) : shell m = squares ⁻¹' cell m := by
  ext x
  exact ⟨fun h => ⟨fun _ => sq_nonneg _, h⟩, fun h => h.2⟩

lemma shell_box (m : ℕ) : shell m ⊆ box m := by
  rw [shell_eq_preimage]
  intro x hx
  apply mem_univ_pi.mpr
  intro i
  change x i ∈ closedBall (0:ℂ) 1
  rw [mem_closedBall, dist_zero_right]
  have h : ‖x i‖ ^ 2 ≤ 1 := cell_le (x := squares x) hx i
  nlinarith

lemma squares_shell (m : ℕ) :
    (volume.restrict (shell m)).map squares = area ^ m • volume.restrict (cell m) := by
  have hc : cell m ⊆ unitBox m :=
    fun _ hx => mem_univ_pi.mpr fun i => ⟨hx.1 i, cell_le hx i⟩
  rw [← Measure.restrict_restrict_of_subset (shell_box m), shell_eq_preimage,
    ← Measure.restrict_map squares_cont.measurable (cell_meas m), squares_box,
    Measure.restrict_smul, Measure.restrict_restrict_of_subset hc]

end SimplexCone
