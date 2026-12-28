import Mathlib

namespace StarRank

theorem sum_comparison {ι : Type*} (s : Finset ι) (b d : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ d i)
    (h1 : ∀ i ∈ s, d i ≤ 1)
    (h2 : ∀ i ∈ s, d i*b i ≤ ∑ j ∈ s, b j) (hn : 2 ≤ s.card) :
    0 ≤ ∑ j ∈ s, b j := by
  classical
  by_contra! h
  have neg : ∀ i ∈ s, b i < 0 := by
    intro i hi
    by_contra! hnb
    exact not_lt_of_ge (mul_nonneg (h0 i hi) hnb) ((h2 i hi).trans_lt h)
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1 < s.card from hn)
  have sub : ∑ k ∈ s.erase i, b k < 0 := by
    apply Finset.sum_neg
    · intro k hk
      exact neg k (Finset.mem_of_mem_erase hk)
    · exact ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩⟩
  have hb : b i ≤ d i*b i := by
    simpa using mul_le_mul_of_nonpos_right (h1 i hi) (neg i hi).le
  have heq := Finset.add_sum_erase s b hi
  linarith only [h2 i hi,hb,sub,heq]

theorem rank_scalar (q h L r : ℝ) (hh : 0 ≤ h)
    (hr : 0 ≤ r) (hr2 : r^2 = 2*q) (hq : q+h=1)
    (ht : 1+L+L^2/2 ≤ Real.exp L) :
    h*L ≤ h/(1+r)*(Real.exp L - h) := by
  have bound : (1+r)*L ≤ Real.exp L-h := by
    linarith only [sq_nonneg (L-r),hr2,hq,ht]
  have hpos : 0 < 1+r := by positivity
  calc
    _ = h/(1+r)*((1+r)*L) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (by positivity)

theorem probe (q h A B C D : ℝ) (hp : 0 < h)
    (hq : 0 < q) (ha : 0 < A) (hc : 0 < C)
    (hdet : 0 < A*D-B*C) :
    (1-q*D/C)/h < (1-q*B/A)/h := by
  apply (div_lt_div_iff_of_pos_right hp).mpr
  apply sub_lt_sub_left
  apply (div_lt_div_iff₀ ha hc).mpr
  linarith only [mul_pos hq hdet]

#print axioms sum_comparison
#print axioms rank_scalar
#print axioms probe
end StarRank
