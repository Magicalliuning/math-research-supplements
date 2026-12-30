import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Capacity of a parity-deficient seed and the sums forced by a boundary packet. -/
namespace Erdos66SparseSeed

open Finset AdditiveCombinatorics
open scoped Classical

private noncomputable def row (A : Set ℕ) (n : ℕ) :=
  (Finset.antidiagonal n).filter fun xy ↦ xy.1 ∈ A ∧ xy.2 ∈ A

private theorem row_mem (A : Set ℕ) (n : ℕ) (xy : ℕ × ℕ) :
    xy ∈ row A n ↔ xy.1 + xy.2 = n ∧ xy.1 ∈ A ∧ xy.2 ∈ A := by
  simp [row, Finset.mem_antidiagonal]

private theorem count_union (A : Set ℕ) (T : Finset ℕ) :
    (T.biUnion (row A)).card = ∑ n ∈ T, sumRep A n := by
  have hd : (↑T : Set ℕ).PairwiseDisjoint (row A) := by
    intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro xy hi hj
    exact h (((row_mem A i xy).mp hi).1.symm.trans ((row_mem A j xy).mp hj).1)
  rw [card_biUnion hd]
  exact sum_congr rfl (fun n _ ↦ (sumRep_def A n).symm)

/-- All squared packet mass reappears in the doubled interval. -/
theorem packet_mass (A : Set ℕ) (P : Finset ℕ) {N W : ℕ}
    (hp : ∀ x ∈ P, x ∈ A ∧ N ≤ x ∧ x ≤ N+W) :
    P.card^2 ≤ ∑ n ∈ Icc (2*N) (2*N+2*W), sumRep A n := by
  rw [← count_union]
  have sub : P ×ˢ P ⊆ (Icc (2*N) (2*N+2*W)).biUnion (row A) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hxA,hxN,hxW⟩ := hp x hx
    obtain ⟨hyA,hyN,hyW⟩ := hp y hy
    exact mem_biUnion.mpr ⟨x+y, mem_Icc.mpr ⟨by omega,by omega⟩,
      (row_mem A (x+y) (x,y)).mpr ⟨rfl,hxA,hyA⟩⟩
  simpa [sq] using card_le_card sub

/-- Before twice the boundary, an odd target must touch a new point if the seed is even. -/
theorem odd_budget (A : Set ℕ) (T : Finset ℕ) (N W : ℕ)
    (hseed : ∀ x ∈ A, x < N → x % 2 = 0)
    (ht : ∀ n ∈ T, n ≤ N+W ∧ n % 2 = 1) :
    ∑ n ∈ T, sumRep A n ≤ 2 * ((range (W+1)).filter (· ∈ A)).card *
      ((Icc N (N+W)).filter (· ∈ A)).card := by
  let F := (range (W+1)).filter (· ∈ A)
  let P := (Icc N (N+W)).filter (· ∈ A)
  rw [← count_union]
  have sub : T.biUnion (row A) ⊆ (F ×ˢ P) ∪ (P ×ˢ F) := by
    rintro ⟨x,y⟩ h
    obtain ⟨n,hn,hxy⟩ := mem_biUnion.mp h
    obtain ⟨hs,hx,hy⟩ := (row_mem A n (x,y)).mp hxy
    change x+y=n at hs
    obtain ⟨hb,ho⟩ := ht n hn
    have hlarge : N ≤ x ∨ N ≤ y := by
      by_contra! small
      have he := hseed x hx small.1
      have he' := hseed y hy small.2
      omega
    rcases hlarge with h | h
    · apply mem_union_right
      apply mem_product.mpr
      exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h,by omega⟩,hx⟩,
        mem_filter.mpr ⟨mem_range.mpr (by omega),hy⟩⟩
    · apply mem_union_left
      apply mem_product.mpr
      exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hx⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨h,by omega⟩,hy⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _
    _ = _ := by simp only [card_product, F, P]; ring

/-- On the two residue classes, the signed boundary equation factors exactly. -/
theorem parity_equations (a b u v c : ℝ) :
    (a^2+b^2+2*(a*u+b*v)=c/2 ∧ 2*a*b+2*(a*v+b*u)=c/2) ↔
    ((a+b)^2+2*(a+b)*(u+v)=c ∧ (a-b)*(a-b+2*(u-v))=0) := by
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> nlinarith

/-- A purely even seed fixes both the total boundary mass and its parity split. -/
theorem even_packet {a u v c : ℝ} (ha : 0 < a)
    (he : a^2+2*a*u=c/2) (ho : 2*a*v=c/2) :
    u = c/(4*a)-a/2 ∧ v = c/(4*a) := by
  have hp : 4*a ≠ 0 := by positivity
  constructor <;> field_simp [hp, ne_of_gt ha] <;> nlinarith

/-- The excess on even rows is a quarter of the original level in the pure even model. -/
theorem second_even_level (a π₀ : ℝ) :
    2*π₀*(a^2+(a/2)^2) = (5/4 : ℝ)*(2*π₀*a^2) := by ring

/-- Normalization of the half-order Abel kernel on the unit interval. -/
theorem beta_half : Complex.betaIntegral (1/2) (1/2) = (Real.pi : ℂ) := by
  have hp : 0 < (1/2 : ℂ).re := by norm_num
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hp hp, add_halves, Complex.Gamma_one, div_one]
  have hΓ : Complex.Gamma (1/2) = (Real.sqrt Real.pi : ℂ) := by
    rw [← Real.Gamma_one_half_eq]
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using Complex.Gamma_ofReal (1/2)
  rw [hΓ, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt Real.pi_pos.le]

open PowerSeries

/-- Dilated binomial coefficients give a square root of a two-term signed sequence. -/
theorem signed_shift_root {h : ℕ} (hh : h ≠ 0) :
    ∃ D : PowerSeries ℝ, D^2 = 1-X^h := by
  let F := binomialSeries ℝ (1/2 : ℚ)
  have hf : F^2 = 1+X := by
    rw [sq, show F * F = binomialSeries ℝ ((1/2:ℚ)+1/2) from (binomialSeries_add ..).symm]
    norm_num
    exact binomialSeries_nat (R := ℚ) (A := ℝ) 1 |>.trans (by simp)
  refine ⟨expand h hh (rescale (-1:ℝ) F), ?_⟩
  rw [← map_pow, ← map_pow, hf, map_add, map_one, rescale_X, map_neg, map_one, neg_one_mul,
    map_add, map_one, map_neg, expand_X, sub_eq_add_neg]

/-- A pulse can have a signed convolution square with only a finite support. -/
theorem pulse_cutoff (P : PowerSeries ℝ) {h w : ℕ} (hh : h ≠ 0)
    (hp : ∀ n ≥ w, coeff n P = 0) :
    ∃ D : PowerSeries ℝ, D^2 = 1-X^h ∧ ∀ n ≥ h+2*w, coeff n ((D*P)^2) = 0 := by
  obtain ⟨D, hd⟩ := signed_shift_root hh
  have hs (n : ℕ) (hn : 2*w ≤ n) : coeff n (P^2) = 0 := by
    rw [sq, coeff_mul]
    apply sum_eq_zero
    intro ij hij
    have he := Finset.mem_antidiagonal.mp hij
    rcases le_or_gt w ij.1 with hi | hi
    · rw [hp _ hi, zero_mul]
    · rw [hp ij.2 (by omega), mul_zero]
  refine ⟨D,hd,fun n hn ↦ ?_⟩
  rw [mul_pow, hd, sub_mul, one_mul, map_sub, coeff_X_pow_mul', if_pos (by omega),
    hs n (by omega), hs (n-h) (by omega), sub_self]

/-- The second shift in a calibrated square contributes exactly the excess bump squared. -/
theorem delayed_square (U : PowerSeries ℝ) (b g : ℝ) (h n : ℕ)
    (hu : ∀ i, coeff i (U^2) = 1) :
    coeff n (((C b + C g * X^h)*U)^2) = b^2 +
      (if h ≤ n then 2*b*g else 0) + (if 2*h ≤ n then g^2 else 0) := by
  have exp : ((C b + C g * X^h)*U)^2 = C (b^2) * U^2 +
      C (2*b*g) * (X^h * U^2) + C (g^2) * (X^(2*h) * U^2) := by
    simp only [map_mul, map_pow, map_ofNat, pow_mul, mul_comm 2 h]
    ring
  rw [exp, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_X_pow_mul', coeff_X_pow_mul', hu, hu, hu]
  split_ifs <;> ring

private theorem positive_row (U : PowerSeries ℝ) (n : ℕ) :
    coeff (n+1) (U^2) = 2*coeff 0 U*coeff (n+1) U +
      ∑ i ∈ range n, coeff (i+1) U * coeff (n-i) U := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i U * coeff j U), sum_range_succ, sum_range_succ']
  simp only [Nat.sub_self, Nat.add_sub_add_right, Nat.sub_zero]
  ring

/-- Identical earlier square rows with the same nonzero seed determine all earlier weights. -/
theorem square_prefix {A V : PowerSeries ℝ} {k : ℕ}
    (h₀ : coeff 0 A = coeff 0 V) (hne : coeff 0 V ≠ 0)
    (hrows : ∀ i < k, coeff i (A^2) = coeff i (V^2)) :
    ∀ i < k, coeff i A = coeff i V := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact h₀
    | succ n =>
      have he := hrows (n+1) hi
      rw [positive_row, positive_row, h₀] at he
      have middle : (∑ i ∈ range n, coeff (i+1) A * coeff (n-i) A) =
          ∑ i ∈ range n, coeff (i+1) V * coeff (n-i) V := by
        apply sum_congr rfl
        intro i hmem
        have := mem_range.mp hmem
        rw [ih (i+1) (by omega) (by omega), ih (n-i) (by omega) (by omega)]
      rw [middle] at he
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hne) (add_right_cancel he)

/-- Whatever nonnegative coefficient is chosen next, only the two endpoint pairs can change. -/
theorem next_row_floor {A V : PowerSeries ℝ} (n : ℕ)
    (h₀ : coeff 0 A = coeff 0 V) (hpos : 0 < coeff 0 V) (ha : 0 ≤ coeff (n+1) A)
    (hrows : ∀ i < n+1, coeff i (A^2) = coeff i (V^2)) :
    coeff (n+1) (V^2) - 2 * coeff 0 V * coeff (n+1) V ≤ coeff (n+1) (A^2) := by
  have hp := square_prefix h₀ (ne_of_gt hpos) hrows
  have middle : (∑ i ∈ range n, coeff (i+1) A * coeff (n-i) A) =
      ∑ i ∈ range n, coeff (i+1) V * coeff (n-i) V := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [hp (i+1) (by omega), hp (n-i) (by omega)]
  rw [positive_row, positive_row, middle, h₀]
  linarith [mul_nonneg (show 0 ≤ 2*coeff 0 V by positivity) ha]

end Erdos66SparseSeed

#print axioms Erdos66SparseSeed.packet_mass
#print axioms Erdos66SparseSeed.odd_budget
#print axioms Erdos66SparseSeed.parity_equations
#print axioms Erdos66SparseSeed.even_packet

#print axioms Erdos66SparseSeed.second_even_level
#print axioms Erdos66SparseSeed.signed_shift_root
#print axioms Erdos66SparseSeed.pulse_cutoff

#print axioms Erdos66SparseSeed.beta_half

#print axioms Erdos66SparseSeed.delayed_square
#print axioms Erdos66SparseSeed.square_prefix
#print axioms Erdos66SparseSeed.next_row_floor
