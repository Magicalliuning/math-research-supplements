import RangeWeights
import Qutrit

/-! A weighted range inequality for any eight decreasing nonnegative
numbers. They are written as the first eight entries of the spectral
type. No Hildebrand or physical condition is used. -/
noncomputable section
namespace Qutrit.Ranges

def differences (x : Spec) (i : Fin 8) : ℝ :=
  if i.val = 7 then x 7 else x i.castSucc - x i.succ

def firstSum (x : Spec) := ∑ i : Fin 8, x i.castSucc
def average (x : Spec) := firstSum x / 8
def spread (x : Spec) := ∑ i : Fin 8, (x i.castSucc - average x)^2
def firstSquares (x : Spec) := ∑ i : Fin 8, x i.castSucc ^ 2
def spans (x : Spec) := (x 0 - x 7)^2 + (x 1 - x 6)^2

theorem wSum_eq (x : Spec) : wSum (differences x) = firstSum x := by
  norm_num [wSum,lin,lift,weight,differences,firstSum,Fin.sum_univ_succ]
  ring!

theorem sides_eq (x : Spec) : lin (differences x) (lift side) = x 3 + x 5 := by
  norm_num [lin,lift,side,differences,Fin.sum_univ_succ]
  ring!

theorem radii_eq (x : Spec) : radii (differences x) = spans x := by
  have h₁ : lin (differences x) (lift span1) = x 0 - x 7 := by
    norm_num [lin,lift,span1,differences,Fin.sum_univ_succ]
    ring!
  have h₂ : lin (differences x) (lift span2) = x 1 - x 6 := by
    norm_num [lin,lift,span2,differences,Fin.sum_univ_succ]
    ring!
  rw [radii,h₁,h₂,spans]

def layer (k i : Fin 8) : ℕ := if k.val ≤ i.val then 1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem overlap_layers : ∀ i j, overlapN i j = ∑ k : Fin 8, layer k i * layer k j := by
  decide +kernel

theorem second_layers (g : Fin 8 → ℝ) :
    second g = ∑ k : Fin 8, lin g (lift (layer k)) ^ 2 := by
  simp only [second,bil,overlap_layers,Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
  simp only [pow_two,← pair_product,bil,lift]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

set_option maxHeartbeats 800000 in
theorem single_layer (x : Spec) (k : Fin 8) :
    lin (differences x) (lift (layer k)) = x k.castSucc := by
  fin_cases k <;> norm_num [lin,lift,layer,differences,Fin.sum_univ_succ,Fin.le_def] <;> ring!

theorem second_eq (x : Spec) : second (differences x) = firstSquares x := by
  simp only [second_layers,single_layer,firstSquares]

theorem spread_eq (x : Spec) : spread x = firstSquares x - firstSum x ^ 2 / 8 := by
  have he (t : ℝ) : (t-average x)^2 = t^2 - 2*t*average x + average x^2 := by ring
  simp only [spread,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat]
  unfold firstSquares average firstSum
  ring

theorem diff_nn {x : Spec} (ho : Antitone x) (hx : 0 ≤ x 7) (i : Fin 8) :
    0 ≤ differences x i := by
  unfold differences
  split
  · exact hx
  exact sub_nonneg.mpr (ho (Fin.castSucc_le_succ i))

theorem weighted_range {x : Spec} (ho : Antitone x) (hx : 0 ≤ x 7) :
    (x 3 + x 5) * spread x ≤ 2 * average x * spans x := by
  have h := cubic_layer (diff_nn ho hx)
  rw [wSum_eq,radii_eq,sides_eq,second_eq] at h
  rw [spread_eq,average]
  linear_combination (1/8)*h

#print axioms wSum_eq
#print axioms radii_eq
#print axioms overlap_layers
#print axioms second_layers
#print axioms single_layer
#print axioms second_eq
#print axioms spread_eq
#print axioms weighted_range
end Qutrit.Ranges
