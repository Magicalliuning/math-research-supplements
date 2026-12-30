import SquareBalance
import PartnerLaw

noncomputable section
open MeasureTheory Set CentralInterval
namespace SquareFan

def uniformQ : Measure Plane := (uniformI 1).prod (uniformI 1)

instance prob_uniformQ : IsProbabilityMeasure uniformQ := by
  have hi := uniform_prob (R := 1) (by norm_num)
  unfold uniformQ
  infer_instance

lemma box_split (f : ℝ → ℝ → ℝ) (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2)) :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, f x y) =
      (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..x, f x y) +
      (∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..y, f x y) := by
  have h₁ : Continuous (fun x : ℝ => ∫ y in 0..x, f x y) :=
    continuous_segment f hf _ continuous_id
  have h₂ : Continuous (fun x : ℝ => ∫ y in (0:ℝ)..1, f x y) :=
    continuous_segment f hf _ continuous_const
  have hu (x : ℝ) : (∫ y in x..1, f x y) =
      (∫ y in (0:ℝ)..1, f x y) - (∫ y in 0..x, f x y) := by
    have h : Continuous (f x) := hf.comp (show Continuous (fun y : ℝ => (x,y)) by fun_prop)
    rw [eq_sub_iff_add_eq,add_comm,intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)]
  rw [swap_lower (by norm_num : (0:ℝ) ≤ 1) (fun y x => f x y)
    (hf.comp (show Continuous (fun z : ℝ × ℝ => (z.2,z.1)) by fun_prop))]
  simp_rw [hu]
  rw [intervalIntegral.integral_sub (h₂.intervalIntegrable _ _) (h₁.intervalIntegrable _ _)]
  ring

lemma avg_unit {g : Plane → ℝ} (hg : Continuous g) :
    avg g = ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, g (2*x-1,2*y-1) := by
  let F := fun x y : ℝ => g (2*x-1,2*y-1)
  have h₁ (x y : ℝ) : face g (-north) east north y (x-y) (1-x) = F x y := by
    unfold face F
    congr 1
    ext <;> simp [blend,east,north] <;> ring
  have h₂ (x y : ℝ) : face g (-north) (-east) north x (y-x) (1-y) = F x y := by
    unfold face F
    congr 1
    ext <;> simp [blend,east,north] <;> ring
  change avg g = ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, F x y
  rw [box_split F (by unfold F; fun_prop),halves hg]
  unfold T tri
  simp_rw [h₁,h₂]
  ring

lemma line_expect (f : ℝ → ℝ) :
    (∫ y, f y ∂uniformI 1) = ∫ y in (0:ℝ)..1, f (2*y-1) := by
  have h := scale_interval f 2 1 (-1)
  simp_rw [show ∀ y : ℝ, -1+2*y=2*y-1 from fun _ => by ring] at h
  rw [show 2*(1:ℝ)-1=1 by norm_num] at h
  rw [uniform_expect (by norm_num) f,mass]
  linarith only [h]

lemma uniform_avg {g : Plane → ℝ} (hg : Continuous g) (hi : Integrable g uniformQ) :
    (∫ y, g y ∂uniformQ) = avg g := by
  have hu := uniform_prob (R := 1) (by norm_num)
  unfold uniformQ at hi ⊢
  rw [integral_prod _ hi,avg_unit hg]
  simp_rw [line_expect]

#print axioms uniform_avg
end SquareFan
