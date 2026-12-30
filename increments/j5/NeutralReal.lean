import Mathlib.Tactic.LinearCombination
import NeutralPencil
/-! For a real singular combination the null cone contains the two
planes x = ±y. Search along two segments from their common axis. -/
noncomputable section
open Matrix Set
namespace Qutrit.Neutral

def ray (e t : ℝ) : Vec ℝ := ![t,e*t,1-t]

theorem ray_ne (e t : ℝ) : ray e t ≠ 0 := by
  intro h
  have h0 : t = 0 := congrFun h 0
  have h2 : 1-t = 0 := congrFun h 2
  linarith

theorem ray_flat {e : ℝ} (he : e^2 = 1) (t d : ℝ) :
    value (diagonal ![d,-d,0]) (ray e t) = 0 := by
  change star (ray e t) ⬝ᵥ (diagonal ![d,-d,0] *ᵥ ray e t) = (0 : ℝ)
  norm_num [ray,dotProduct,mulVec_diagonal,Fin.sum_univ_succ]
  linear_combination -(d*t^2) * he

theorem ray_balance (B : M ℝ) :
    value B (ray 1 1) + value B (ray (-1) 1) + 2 * value B (ray 1 0) = 2 * B.trace := by
  change star (ray 1 1) ⬝ᵥ (B *ᵥ ray 1 1) + star (ray (-1) 1) ⬝ᵥ (B *ᵥ ray (-1) 1) +
    2 * (star (ray 1 0) ⬝ᵥ (B *ᵥ ray 1 0)) = _
  norm_num [Matrix.trace,ray,dotProduct,mulVec,Fin.sum_univ_succ]
  ring!

theorem ray_cont (B : M ℝ) (e : ℝ) : Continuous (fun t => value B (ray e t)) := by
  change Continuous (fun t => star (ray e t) ⬝ᵥ (B *ᵥ ray e t))
  simp only [ray,dotProduct,mulVec,Fin.sum_univ_succ,Pi.star_apply,star_trivial]
  fun_prop

theorem common_ray {D : M ℝ} (h : NullTrace D) :
    ∃ e t : ℝ, e^2 = 1 ∧ value D (ray e t) = 0 := by
  have he := ray_balance D
  rw [h.2] at he
  have h0 : ray (-1) 0 = ray 1 0 := by simp [ray]
  by_cases h1 : value D (ray 1 0) * value D (ray 1 1) ≤ 0
  · obtain ⟨t,_,ht⟩ := cross_zero (ray_cont D 1) zero_le_one h1
    exact ⟨1,t,by norm_num,ht⟩
  have h2 : value D (ray (-1) 0) * value D (ray (-1) 1) ≤ 0 := by
    rw [h0]
    linarith only [congrArg (fun v => v * value D (ray 1 0)) he,
      sq_nonneg (value D (ray 1 0)),not_le.mp h1]
  obtain ⟨t,_,ht⟩ := cross_zero (ray_cont D (-1)) zero_le_one h2
  exact ⟨-1,t,by norm_num,ht⟩

theorem real_pair {A B : M ℝ} (ha : NullTrace A) (hb : NullTrace B) :
    ∃ v : Vec ℝ, v ≠ 0 ∧ value A v = 0 ∧ value B v = 0 := by
  obtain ⟨S,D,hs,hdet,hd,he⟩ := singular_pair ha hb
  obtain ⟨U,d,hu,hdiag⟩ := singular_axes hs hdet
  obtain ⟨e,t,he',hz⟩ := common_ray (hd.rotate hu)
  rw [transform_value] at hz
  refine ⟨_,hu.nonzero (ray_ne e t),he _ ?_ hz⟩
  rw [← transform_value,hdiag]
  exact ray_flat he' _ _

#check real_pair
#print axioms real_pair
end Qutrit.Neutral
