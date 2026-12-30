import Grid
import LinearLow
import CheckCell

-- This negates an overly strong auxiliary test, not Berry's conjecture.
namespace BerryGrid
open BerryShift
open OMA.S_finance_berry_two_armed_bandit

theorem positive_probe :
    0 < gap 16 (1/20) (49/20) (21/20) (269/20) := by
  have g := (grid_order 16 20 1 49 21 269 (by decide) (by decide) (by decide)
    (by decide) (by decide)).mpr exact_probe
  simpa only [BerryGrid.g,Nat.cast_ofNat,Nat.cast_one] using g

theorem not_recovery : ¬ CannotRecover 30 (1/30) (3/2) := by
  intro z
  have hh := z 16 13 (21/20) (269/20) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by decide) (by norm_num)
  norm_num only [Nat.cast_ofNat, show (1/30:ℝ)*(3/2)=1/20 by norm_num,
    show (1-1/30:ℝ)*(3/2)+1=49/20 by norm_num] at hh
  exact positive_probe.not_ge hh

theorem test_scope : (30:ℝ)*(1/30)=1 ∧ (3/2:ℝ) < 3*30-24 ∧
    4*((3/2:ℝ)+2)<(1/30*(3/2)+1)*(3*30-16) ∧
    ¬ CannotRecover 30 (1/30) (3/2) := by
  exact ⟨by norm_num, by norm_num,by norm_num,not_recovery⟩

end BerryGrid
#print axioms BerryGrid.positive_probe
#print axioms BerryGrid.not_recovery
#print axioms BerryGrid.test_scope
