import IntegerRows
import RowFormula

/-!
# The two-line analogue fails in the restricted window
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
This is not a counterexample to the purity conjecture.
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit QuquintHalf

namespace QuquintInteger
noncomputable section

def scale : ℂ := ((Real.sqrt 90041 : ℝ) : ℂ)⁻¹
def state (x : F2) : ℂ := scale * GaussianInt.toComplex (input x)

lemma scale_sq : ‖scale‖^2 = 1/90041 := by
  unfold scale
  rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),inv_pow,
    Real.sq_sqrt (by norm_num), one_div]

lemma weight_norm (x : GaussianInt) : ‖GaussianInt.toComplex x‖^2 = (weight x : ℝ) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  unfold weight
  push_cast
  rcases x with ⟨a,b⟩
  rw [GaussianInt.re_toComplex,GaussianInt.im_toComplex]

lemma pop (x) : ‖state x‖^2 = (weight (input x) : ℝ)/90041 := by
  rw [state,norm_mul,mul_pow,scale_sq,weight_norm]
  ring

lemma unit : IsNormalized state := by
  unfold IsNormalized
  simp_rw [pop]
  rw [← sum_div,← Int.cast_sum,show ∑ x, weight (input x) = 90041 from nrm_input]
  norm_num

lemma coll_eq (u) : C state u = (coll input u : ℝ)/90041^2 := by
  unfold C coll
  simp_rw [pop]
  rw [Int.cast_sum,sum_div]
  refine sum_congr rfl fun x _ => ?_
  push_cast
  ring

lemma G_eq (u w) : G state u w =
    (star scale*scale*(scale*star scale)) * GaussianInt.toComplex (corr input u w) := by
  unfold G state corr
  rw [map_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [map_mul,star_mul,GaussianInt.toComplex_star,Complex.star_def]
  ring

lemma en_eq (u) : (∑ w ∈ S, ‖G state u w‖^2) = (energy input u : ℝ)/90041^4 := by
  unfold energy
  rw [Int.cast_sum,sum_div]
  refine sum_congr rfl fun w _ => ?_
  rw [G_eq,norm_mul,mul_pow,weight_norm]
  simp only [norm_mul,norm_star,mul_pow,scale_sq]
  ring

theorem window : QuquintFrame.window state := by
  rw [window_iff state unit]
  have he : (C state 0 - 1/13)^2 + (∑ u ∈ S, (C state u - 1/26)^2) =
      (axisNum input : ℝ) / (676*90041^4) := by
    unfold axisNum
    rw [nrm_input,Int.cast_add,Int.cast_sum,add_div,sum_div]
    congr 1
    · rw [coll_eq]
      push_cast
      ring
    · refine sum_congr rfl fun u _ => ?_
      rw [coll_eq]
      push_cast
      ring
  rw [he,axis_input]
  norm_num

theorem exact_pair : (∑ u ∈ both, row state u) =
    21030053664067391788 / (25 * 90041^4) := by
  have he : (∑ u ∈ both, row state u) = (twoNum input : ℝ)/(25*90041^4) := by
    unfold twoNum
    rw [Int.cast_sum,sum_div]
    refine sum_congr rfl fun u _ => ?_
    rw [rowFormula,coll_eq,en_eq,rowNum,nrm_input]
    push_cast
    ring
  rw [he,two_input]
  norm_num

theorem exact_purity : purity state = 5171769283367844221 / 90041^4 := by
  have parts : purity state = C state 0 ^ 2 + 2 * (∑ u ∈ S, C state u ^ 2) +
      ∑ u ∈ S, ∑ w ∈ S, ‖G state u w‖^2 :=
    (OMA.P_two_ququint_maximal_stabilizer_entropy_R2_H1.proof_H1 state unit).2
  have he : purity state = (fullNum input : ℝ)/90041^4 := by
    unfold fullNum
    rw [parts,Int.cast_add,Int.cast_sum,add_div,sum_div,mul_sum,add_assoc,← sum_add_distrib]
    congr 1
    · rw [coll_eq]
      push_cast
      ring
    · refine sum_congr rfl fun u _ => ?_
      rw [coll_eq,en_eq]
      push_cast
      ring
  rw [he,full_input]
  norm_num

theorem separation : IsNormalized state ∧ QuquintFrame.window state ∧
    (∑ u ∈ both, row state u) < 8/625 ∧ 49/625 < purity state := by
  refine ⟨unit,window,?_,?_⟩
  · rw [exact_pair]
    norm_num
  · rw [exact_purity]
    norm_num

end
end QuquintInteger
