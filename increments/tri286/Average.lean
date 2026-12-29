import Frontier

namespace Tri286.SortCost
open Finset Tri286.Parity Tri286.Short
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open scoped Classical

lemma price_step {v : ℕ} (r : ℕ → ℕ) (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (n N : ℕ) (hN : 2048*(6*n+v+1) ≤ N) :
    ∃ b : ℕ, 2*b ≤ n+4 ∧
    (weight r n:ℝ)-Real.sqrt 2/2*n^2 ≤
      (weight r b:ℝ)-Real.sqrt 2/2*b^2+8*advances r N+3*n+16 := by
  obtain ⟨a,ha,h⟩ := comparison r hr n N hN
  obtain ⟨b,d,eq,lo,hi,_,hbd⟩ := rounding_Y a
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  have est := Nat.cast_le (α:=ℝ) |>.mpr (other_bound r hr b d)
  rw [← eq] at est
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub ha,Nat.cast_ofNat] at h'
  push_cast at h' est
  have e := (sqrt_split b d lo hi).2
  have he : (a:ℝ)=b+2*(d:ℝ) := by exact_mod_cast eq
  rw [← he] at e
  let s := Real.sqrt 2
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ s := Real.sqrt_nonneg _
  have convex : (2-s)*(n:ℝ)^2 ≤ s*a^2+((n:ℝ)-a)^2 := by
    have u := mul_nonneg (show 0 ≤ s+1 by positivity) (sq_nonneg ((a:ℝ)-(s-1)*n))
    linear_combination u - (2*(a:ℝ)*n-(s-1)*(n:ℝ)^2)*hs
  have h₁ : (a:ℝ) ≤ n := by exact_mod_cast ha
  have h₂ : 2*(d:ℝ) ≤ n := by exact_mod_cast (by omega : 2*d ≤ n)
  refine ⟨b,by omega,?_⟩
  dsimp [s] at convex
  linarith only [h',est,e,convex,h₁,h₂,Nat.cast_nonneg (α:=ℝ) a]

/-- A linear budget on the sum of right advances is sufficient. -/
def AverageRight (r : ℕ → ℕ) : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, advances r N ≤ B*N

theorem input_bound {v : ℕ} {r : ℕ → ℕ} (hr : ∀ i, i ≤ 2*r i ∧ a (r i*r i+i)=v)
    (price : AverageRight r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ,
      (weight r n:ℝ) ≤ Real.sqrt 2/2*n^2+D*n := by
  obtain ⟨B,hB⟩ := price
  let E : ℝ := 2048*(7+(v:ℝ))*B
  have e₀ : 0 ≤ E := by dsimp [E]; positivity
  let D := 4*(8*E+20)
  have hd : 80 ≤ D := by dsimp [D]; linarith
  refine ⟨D,by linarith,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<8
    · have h₀ : weight r n ≤ n*n+n := weight_cap_Y (lefts r n) n
      have hp : (weight r n:ℝ) ≤ (n:ℝ)*n+n := by exact_mod_cast h₀
      have h₁ : (n:ℝ) < 8 := by exact_mod_cast hn
      nlinarith [Nat.cast_nonneg (α:=ℝ) n,show 0 ≤ Real.sqrt 2/2*(n:ℝ)^2 by positivity]
    let N := 2048*(6*n+v+1)
    obtain ⟨b,hb,h⟩ := price_step r hr n N le_rfl
    have h₁ : (advances r N:ℝ) ≤ E*n := by
      have h₂ : N ≤ 2048*(7+v)*n := by
        dsimp [N]
        nlinarith
      have ht := (hB N).trans (Nat.mul_le_mul_left B h₂)
      have ht' := Nat.cast_le (α:=ℝ) |>.mpr ht
      push_cast at ht'
      dsimp [E]
      linarith
    have h₂ : 4*(b:ℝ) ≤ 3*n := by exact_mod_cast (by omega : 4*b ≤ 3*n)
    have h₃ : (8:ℝ)≤n := by exact_mod_cast (by omega : 8 ≤ n)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0≤D by linarith)
    have sub := ih b (by omega)
    dsimp [D] at sub h₄ ⊢
    linarith only [h,h₁,h₃,h₄,sub]

end Tri286.SortCost
