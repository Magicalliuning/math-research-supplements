import Average
import RankAll

namespace Tri286.SortCost
open Finset Tri286.Parity
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open scoped Classical

lemma shifted_weight {r : ℕ → ℕ} {v : ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (J C : ℕ) (U : ℕ → Prop) (hU : ∀ i, U i ↔ i+J < r i+C) :
    ∃ H : ℕ, ∀ t : ℕ, 2*(∑ i ∈ (range t).filter U, (t-i)) ≤ weight r t+2*H*t := by
  obtain ⟨B,hb⟩ := narrow_band_Y r hr 0 0 C
  refine ⟨2*B+1,fun t => ?_⟩
  let S := (range t).filter U
  have sub : S ⊆ lefts r t ∪ range (2*B+1) := by
    intro i hi
    obtain ⟨hit,hu⟩ := mem_filter.mp hi
    by_cases h : i ≤ r i
    · exact mem_union_left _ (mem_filter.mpr ⟨hit,h⟩)
    have := (hU i).mp hu
    have := hb i (by omega) (by omega)
    have := (hr i).1
    exact mem_union_right _ (mem_range.mpr (by omega))
  have h := sum_le_sum_of_subset (f:=fun i => t-i) sub
  have e : (∑ i ∈ lefts r t ∪ range (2*B+1), (t-i)) +
      (∑ i ∈ lefts r t ∩ range (2*B+1), (t-i)) =
      (∑ i ∈ lefts r t, (t-i))+(∑ i ∈ range (2*B+1), (t-i)) := sum_union_inter
  have b : (∑ i ∈ range (2*B+1), (t-i)) ≤ ∑ _i ∈ range (2*B+1), t :=
    sum_le_sum (fun i _ => Nat.sub_le _ _)
  rw [sum_const,card_range,smul_eq_mul] at b
  dsimp only [S] at h
  unfold weight
  rw [mul_assoc 2 (2*B+1)]
  omega

lemma input_lower {r : ℕ → ℕ} {v : ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (price : AverageRight r)
    (J C : ℕ) (U : ℕ → Prop) (hU : ∀ i, U i ↔ i+J < r i+C)
    (x : ℕ → ℕ) (hx : StrictMono x) (hu : ∀ i, U (x i)) :
    ∃ A : ℝ, ∀ n : ℕ, -(A*(n:ℝ)) ≤
      2*(∑ i ∈ range n, (x i:ℝ))-Real.sqrt 2*n^2 := by
  obtain ⟨D,hd,h⟩ := input_bound hr price
  obtain ⟨B,hB⟩ := shifted_weight hr J C U hU
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have h₁ : 7/5<s := sqrt_bounds_Q.1
  have h₂ : s<3/2 := sqrt_bounds_Q.2
  refine ⟨2*(D+2*B)+1,fun n => ?_⟩
  by_cases hz : n=0
  · simp [hz]
  let t := ⌊s*n⌋₊
  have hp : (t:ℝ) ≤ s*n := Nat.floor_le (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  have hm : s*n < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have he : (t:ℝ) ≤ 2*n := by nlinarith
  have err : s*n^2 ≤ 2*(n:ℝ)*t - s/2*(t:ℝ)^2+1 := by
    have low : (s*(n:ℝ)-t)^2 ≤ 1 := by nlinarith
    have sq : s/2*(s*n-t)^2 ≤ 1 := by nlinarith [sq_nonneg (s*n-t)]
    linear_combination sq + ((n:ℝ)*t-s/2*n^2)*hs
  have b := OMA.R_oeis_a286297_R1_H2_R1_H1_R1.projection_cut U (fun _ => 0) x
    hx.injective hu n 0 t
  simp only [zero_mul,add_zero] at b
  have bound : 2*n*t ≤ 2*(∑ i ∈ range n, x i)+weight r t+2*B*t := by
    have := hB t
    rw [mul_assoc 2 n]
    omega
  have cast := Nat.cast_le (α:=ℝ) |>.mpr bound
  push_cast at cast
  have hh := h t
  dsimp [s] at err
  linarith only [err,cast,hh,hn,mul_le_mul_of_nonneg_left he
    (show 0≤D+2*B by positivity)]

end Tri286.SortCost
