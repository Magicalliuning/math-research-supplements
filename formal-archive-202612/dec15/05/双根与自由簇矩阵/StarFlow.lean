import Mathlib

open Finset

namespace StarFlow

theorem rank_rec {ι : Type*} (s : Finset ι) (d r b C : ι → ℝ) (N : ℝ)
    (hn : ∑ i ∈ s, b i = N)
    (hr : ∀ i ∈ s, r i*d i=1)
    (hc : ∀ i ∈ s, C i=N-d i*b i) :
    ∑ i ∈ s, r i*C i = ((∑ i ∈ s, r i)-1)*N := by
  calc
    _ = ∑ i ∈ s, (r i*N-b i) := by
      apply sum_congr rfl
      intro i hi
      rw [hc i hi,mul_sub,←mul_assoc,hr i hi,one_mul]
    _ = _ := by rw [sum_sub_distrib,←sum_mul,hn]; ring

theorem root_rec {ι : Type*} (s : Finset ι) (l β b C : ι → ℝ) (η G : ℝ)
    (hn : ∑ i ∈ s, l i = 1)
    (hl : ∀ i ∈ s, l i*β i=η)
    (hc : ∀ i ∈ s, C i=G-β i*b i) :
    ∑ i ∈ s, l i*C i + η*(∑ i ∈ s, b i) = G := by
  have h : ∑ i ∈ s, l i*C i = ∑ i ∈ s, (l i*G-η*b i) := by
    apply sum_congr rfl
    intro i hi
    rw [hc i hi,mul_sub,←mul_assoc,hl i hi]
  rw [h,sum_sub_distrib,←sum_mul,hn,←mul_sum]
  ring

theorem ratio (A B H q : ℝ) (hq : 0 < q) (hB : 0 ≤ B)
    (hb : B ≤ H-A) (hh : H ≤ 1-q) :
    B/(1-A-B) ≤ B/q :=
  div_le_div_of_nonneg_left hB hq (by linarith)

theorem step {ι : Type*} (s : Finset ι) (r z : ι → ℝ) (R : ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) (hr : ∀ i ∈ s, 1 ≤ r i)
    (hR : R-1 ≤ ∑ i ∈ s, z i) :
    (∑ i ∈ s, r i)+R-1 ≤ ∑ i ∈ s, r i*Real.exp (z i) := by
  have aux : ∑ i ∈ s, (r i+z i) ≤ ∑ i ∈ s, r i*Real.exp (z i) := by
    apply sum_le_sum
    intro i hi
    have h1 := hr i hi
    have h2 := hz i hi
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z i))
      (show 0 ≤ r i by linarith)
    linarith only [h3,mul_le_mul_of_nonneg_right h1 h2]
  rw [sum_add_distrib] at aux
  linarith

theorem last_bit (p r : ℝ) (hp : 0 < p) (hr : 0 < r) :
    (p+r)*(p/(p+r))*(1-p/(p+r))=p*r/(p+r) := by
  have : 0 < p+r := by positivity
  field_simp
  ring

#print axioms rank_rec
#print axioms root_rec
#print axioms ratio
#print axioms step
#print axioms last_bit
end StarFlow
