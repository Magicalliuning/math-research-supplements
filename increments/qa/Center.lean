import Sharp

noncomputable section
namespace Paired
open Module Finset
open scoped RealInnerProductSpace Classical
variable {J : Type} [Fintype J] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def center (x : J → E) := (sz J)⁻¹ • ∑ i, x i
def radius (x : J → E) (i : J) := ‖x i - center x‖ ^ 2
def meanSq (x : J → E) := (∑ j, radius x j) / sz J
def middle (x : J → E) (i : J) := radius x i = meanSq x
def numMid (x : J → E) := Fintype.card {i // middle x i}
def varied (x : J → E) := ∃ i j, radius x i ≠ radius x j

theorem center_sum (m : 4 ≤ Fintype.card J) (x : J → E) :
    ∑ i, (x i - center x) = 0 := by
  have n : sz J ≠ 0 := by linarith [size m]
  rw [sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,← sz_def,center,
    smul_inv_smul₀ n,sub_self]

theorem dist_row (m : 4 ≤ Fintype.card J) (x : J → E) (i : J) :
    row (dist2 x) i = sz J * radius x i + ∑ j, radius x j := by
  have v (j) : dist2 x i j = radius x i - 2 * ⟪x i - center x, x j - center x⟫ + radius x j := by
    unfold radius
    rw [← norm_sub_sq_real,sub_sub_sub_cancel_right]; rfl
  simp only [row,v,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← sz_def,← mul_sum]
  rw [← inner_sum,center_sum m x,inner_zero_right,mul_zero,sub_zero]

theorem dist_avg (m : 4 ≤ Fintype.card J) (x : J → E) :
    avg (dist2 x) = 2 * ∑ j, radius x j := by
  have n : sz J ≠ 0 := by linarith [size m]
  unfold avg
  simp only [dist_row m,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sz_def,← mul_sum]
  apply (div_eq_iff n).mpr
  ring

theorem middle_iff (m : 4 ≤ Fintype.card J) (x : J → E) (i : J) :
    middle x i ↔ eff (dist2 x) i = 0 := by
  have n : sz J ≠ 0 := by linarith [size m]
  have n' : sz J - 2 ≠ 0 := by linarith [size m]
  rw [middle,meanSq,eq_div_iff n,eff,dist_row m,dist_avg m,div_eq_zero_iff]
  exact ⟨fun q => Or.inl (by linarith),fun q => by have := q.resolve_right n'; linarith⟩

theorem uneven_dist (m : 4 ≤ Fintype.card J) (x : J → E) : Uneven (dist2 x) ↔ varied x := by
  have n : sz J ≠ 0 := by linarith [size m]
  simp only [Uneven,varied,dist_row m,ne_eq,add_left_inj,mul_right_inj' n]

theorem mid_lt (x : J → E) (m : 4 ≤ Fintype.card J) (h : varied x) :
    numMid x < Fintype.card J := by
  obtain ⟨i,hi⟩ := ((uneven_dist m x).mpr h).nonzero m
  have q : Nonempty {i // ¬middle x i} := ⟨i,mt (middle_iff m x i).mp hi⟩
  have z := Fintype.card_pos_iff.mpr q
  rw [Fintype.card_subtype_compl] at z
  unfold numMid; omega
end Paired
