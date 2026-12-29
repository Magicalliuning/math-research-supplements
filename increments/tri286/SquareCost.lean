import Drift
import Mathlib.Tactic.Zify
import LeftCounts

/-! A square-root envelope for left rank errors suffices to retain
a strictly negative linear term in the prefix recursion. -/

namespace Tri286.SortCost
open Finset Tri286.Parity OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1

def gap (i j : ℕ) := i-j+(j-i)

def SquareLeft (r : ℕ → ℕ) : Prop := ∃ B : ℕ, ∀ i, i ≤ r i →
  256*(gap (r i-i) (lefts r i).card)^2 ≤ (lefts r i).card+B

lemma move_square (a b c d C B : ℕ)
    (ha : a ≤ c+C) (hc : c ≤ a+C) (hb : b ≤ d+C) (hd : d ≤ b+C)
    (h : 256*(gap a b)^2 ≤ b+B) :
    128*(gap c d)^2 ≤ d+(C+B+1024*C^2) := by
  have step : gap c d ≤ gap a b+2*C := by
    unfold gap
    omega
  have high := Nat.pow_le_pow_left step 2
  have cross := sq_nonneg ((gap a b:ℤ)-2*C)
  have h' : (gap c d)^2 ≤ 2*(gap a b)^2+8*C^2 := by
    have aux : (gap a b+2*C)^2 ≤ 2*(gap a b)^2+8*C^2 := by
      zify
      nlinarith only [cross]
    exact high.trans aux
  linarith only [h,h',hb]

lemma prefix_radius (d : ℕ → ℕ) (B : ℕ)
    (h : ∀ i, 128*(gap (d i) i)^2 ≤ i+B) (n : ℕ) :
    ∃ K : ℕ, 128*K^2 ≤ 2*n+2*B ∧
      ∀ i, i < n ∨ d i < n → i ≤ d i+K ∧ d i ≤ i+K := by
  let K := Nat.sqrt ((2*n+2*B)/128)
  have hk : K^2 ≤ (2*n+2*B)/128 := Nat.le_sqrt'.mp (le_refl _)
  refine ⟨K,by omega,fun i hi => ?_⟩
  have hh := h i
  have hi' : i ≤ 2*n+B := by
    have he : i ≤ d i+gap (d i) i := by unfold gap; omega
    rcases hi with hm|hm
    · omega
    nlinarith [Nat.le_self_pow (by decide : 2≠0) (gap (d i) i)]
  have hd : gap (d i) i ≤ K := Nat.le_sqrt'.mpr (by omega)
  unfold gap at hd
  omega

lemma prefix_small (d : ℕ → ℕ) (onto : Function.Surjective d) (inj : Function.Injective d)
    (n K : ℕ) (h : ∀ i, i < n ∨ d i < n → i ≤ d i+K ∧ d i ≤ i+K) :
    (∑ i ∈ range n, d i) ≤ (∑ i ∈ range n, i) + K*(2*K) := by
  let S := (range n).image d
  have card : S.card=n := by simp [S,card_image_of_injective _ inj]
  let a := n-K
  have inside : range a ⊆ S := by
    intro y hy
    obtain ⟨i,rfl⟩ := onto y
    have := mem_range.mp hy
    have := h i (Or.inr (by dsimp [a] at *; omega))
    exact mem_image.mpr ⟨i,mem_range.mpr (by dsimp [a] at *; omega),rfl⟩
  have sub : range a ⊆ range n := range_mono (Nat.sub_le _ _)
  have top : (∑ i ∈ S \ range a, i) ≤ ∑ _i ∈ S \ range a, (a+2*K) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_sdiff.mp hi).1
    have := mem_range.mp hj
    have := h j (Or.inl (mem_range.mp hj))
    dsimp [a]
    omega
  have low : (∑ _i ∈ range n \ range a, a) ≤ ∑ i ∈ range n \ range a, i := by
    apply sum_le_sum
    intro i hi
    exact le_of_not_gt fun e => (mem_sdiff.mp hi).2 (mem_range.mpr e)
  rw [sum_const,card_sdiff_of_subset inside,card,card_range,smul_eq_mul,mul_add] at top
  rw [sum_const,card_sdiff_of_subset sub,card_range,card_range,smul_eq_mul] at low
  have hK := Nat.mul_le_mul_right (2*K) (show n-a≤K by dsimp [a]; omega)
  rw [← sum_image (f:=fun i : ℕ => i) (s:=range n) inj.injOn]
  change (∑ i ∈ S, i) ≤ _
  rw [← sum_sdiff inside,← sum_sdiff sub]
  omega

lemma variable_sparse (x d : ℕ → ℕ) (K B : ℕ)
    (lower : ∃ A : ℝ, ∀ n : ℕ, -(A*(n:ℝ)) ≤ 2*(∑ i ∈ range n, (x i:ℝ))-Real.sqrt 2*n^2)
    (hp : Function.Bijective d) (hd : ∀ i, 128*(gap (d i) i)^2 ≤ i+K)
    (split : ∀ p q : ℕ,
      (∑ i ∈ range (p+q+1), x i) ≤
      (∑ i ∈ range p, x i)+(∑ i ∈ range q, x i)+
      (∑ i ∈ range p, (d i+1))+2*(∑ i ∈ range q, (d i+1))+B) : False := by
  let s := Real.sqrt 2
  let G (n : ℕ) := 2*(∑ i ∈ range n, (x i:ℝ))-s*n^2
  let A : ℝ := K
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have h₁ : 7/5<s := sqrt_bounds_Q.1
  have h₂ : s<3/2 := sqrt_bounds_Q.2
  have cost (n : ℕ) : 2*(∑ i ∈ range n, ((d i:ℝ)+1)) ≤ (n:ℝ)^2+n+(n:ℝ)/16+2*A := by
    obtain ⟨R,hR,hr⟩ := prefix_radius d K hd n
    have h := Nat.cast_le (α:=ℝ) |>.mpr (prefix_small d hp.2 hp.1 n R hr)
    have hR' : 128*(R:ℝ)^2 ≤ 2*n+2*(K:ℝ) := by exact_mod_cast hR
    have t := congrArg (Nat.cast : ℕ → ℝ) (twice_tri_Q n)
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    push_cast at h t
    dsimp [A]
    linarith
  apply growing_loss G (10+2*B+6*A) (by dsimp [A]; positivity) (by simp [G])
  · exact lower
  intro n
  obtain ⟨p,q,hp',h⟩ := rounded_quadratic_Q s hs h₁ h₂ n
  refine ⟨p,q,hp',?_⟩
  have e := Nat.cast_le (α:=ℝ) |>.mpr (split p q)
  rw [hp'] at e
  have e' : (p:ℝ)+q=n := by exact_mod_cast hp'
  dsimp [G]
  push_cast at e ⊢
  linarith only [cost p,cost q,e,h,e',h₁,Nat.cast_nonneg (α:=ℝ) p,
    mul_le_mul_of_nonneg_right h₁.le (Nat.cast_nonneg (α:=ℝ) n)]

end Tri286.SortCost
