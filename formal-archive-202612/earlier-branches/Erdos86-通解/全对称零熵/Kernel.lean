import Mathlib.Tactic

/-! Finite steps for the endpoint-kernel reduction. -/
namespace E86Kernel
noncomputable section
open Finset

/-- First eliminate the known opposite pair, then average over the reserve. -/
theorem pair {ι : Type*} [Fintype ι] (w c d : ι → ℝ) (a b : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hc : ∀ i, c i = 0 ∨ c i = 1) (hd : ∀ i, d i = 0 ∨ d i = 1)
    (h : ∀ i, c i = 1 → d i = 1 → a+b ≤ 1) :
    a+b ≤ 1 ∨ (∑ i, w i*c i) + (∑ i, w i*d i) ≤ 1 := by
  by_cases he : a+b ≤ 1
  · exact Or.inl he
  right
  rw [← sum_add_distrib, ← hs]
  refine sum_le_sum fun i _ => ?_
  have hx : c i + d i ≤ 1 := by
    rcases hc i with h₁|h₁ <;> rcases hd i with h₂|h₂
    · linarith
    · linarith
    · linarith
    · exact (he (h i h₁ h₂)).elim
  rw [← mul_add]
  exact mul_le_of_le_one_right (hw i) hx

theorem round_pair (a b t : ℝ) (h : a + b ≤ 1) :
    ¬(t < a ∧ 1-t < b) := by
  rintro ⟨ha,hb⟩
  linarith

def cut (a t : ℝ) : ℝ := if t < a then 1 else 0
def tri (a t : ℝ) : ℝ := (cut a t + cut a (1-t))/2

theorem cut_pair (a b t : ℝ) (h : a + b ≤ 1) :
    cut a t + cut b (1-t) ≤ 1 := by
  unfold cut
  split_ifs <;> linarith

theorem tri_pair (a b t : ℝ) (h : a + b ≤ 1) :
    tri a t + tri b t ≤ 1 := by
  unfold tri
  linarith [cut_pair a b t h, cut_pair b a t (by linarith)]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
def E (w f : ι → ℝ) : ℝ := ∑ i, w i * f i

theorem swap (w : ι → ℝ) (v : κ → ℝ) (f : ι → κ → ℝ) :
    E w (fun i => E v (f i)) = E v (fun j => E w (fun i => f i j)) := by
  simp only [E, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem square (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (E w f)^2 ≤ E w (fun i => (f i)^2) := by
  have h : 0 ≤ ∑ i, w i * (f i - E w f)^2 :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have he : (∑ i, w i * (f i - E w f)^2) =
      E w (fun i => (f i)^2) - 2 * E w f * E w f + (E w f)^2 * ∑ i, w i := by
    conv_rhs => arg 1; arg 2; arg 2; unfold E
    conv_rhs => arg 1; arg 1; unfold E
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he,hs] at h
  nlinarith

theorem dup (w f : ι → ℝ) :
    (E w f)^2 = E w (fun i => E w (fun j => f i * f j)) := by
  unfold E
  rw [pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- C4 inequality on the two independent seed spaces. -/
theorem rectangle (w : ι → ℝ) (v : κ → ℝ) (f : ι → κ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hv : ∀ j, 0 ≤ v j) (ht : ∑ j, v j = 1) :
    (E v (fun j => E w (fun i => f i j)))^4 ≤
    E w (fun i => E w (fun l =>
      E v (fun j => E v (fun m => (f i j * f l j)*(f i m * f l m))))) := by
  have h := square v (fun j => E w (fun i => f i j)) hv ht
  have h' := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [← pow_mul] at h'
  apply le_trans h'
  have dup1 (j : κ) := dup w (fun i => f i j)
  simp_rw [dup1]
  rw [swap v w]
  have sw (i : ι) := swap v w (fun j l => f i j * f l j)
  simp_rw [sw]
  apply le_trans (square w _ hw hs)
  unfold E
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
  have hk := square w (fun l => E v (fun j => f i j * f l j)) hw hs
  have dup2 (l : ι) := dup v (fun j => f i j * f l j)
  simp_rw [dup2] at hk
  exact hk

end
end E86Kernel

#print axioms E86Kernel.pair
#print axioms E86Kernel.round_pair
#print axioms E86Kernel.cut_pair
#print axioms E86Kernel.tri_pair
#print axioms E86Kernel.swap
#print axioms E86Kernel.square
#print axioms E86Kernel.dup
#print axioms E86Kernel.rectangle
