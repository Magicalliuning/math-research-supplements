import Mathlib

namespace E86Weight
open Finset

theorem remainder (g q r c v hit free src b d : ℝ)
    (h : g-q+r+c+v+(hit+free) = src+b+d) :
    src-hit-r-c-v = g-q-b-d+free := by linarith

theorem uniform_identity (m : ℝ) (hm : 0 < m) :
    (2*m+1)/(3*m+1) - (m+1)^2/((3*m+1)*m) =
    (2*m+1)/(3*m+1) - m/(3*m+1) - (2*m+1)/((3*m+1)*m) := by
  field_simp
  ring

theorem price_lower (p g q d free ω η : ℝ)
    (hf : 0 ≤ free) (hp : 1/3 ≤ p-q)
    (hd : d ≤ ω/η^2) (hg : p-g ≤ 288*ω) :
    1/3-288*ω-ω/η^2 ≤ g-q-d+free := by linarith

theorem cutoff_error (ω : ℝ) :
    1/3-288*ω-ω/(1/6)^2 = 1/3-324*ω := by ring

theorem two_mass (w : ℝ) (hw : w ≤ 1/4) :
    1/12 ≤ (1-w)/3 - 1/6 := by linarith

theorem collision {ι : Type*} (s : Finset ι) (w : ι → ℝ) (ω : ℝ)
    (h : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ ω) (hs : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, (w i)^2 ≤ ω := by
  calc
    _ ≤ ∑ i ∈ s, ω*w i := by
      refine sum_le_sum fun i hi => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h i hi).2 (h i hi).1
    _ = ω := by rw [← mul_sum, hs, mul_one]

/-- In the cyclic list after i, reverse its out-neighbours and transfer
    the in-neighbours by the fixed involutive matching of the two sets. -/
def step {α : Type*} (f : α → α) (a d : List α) : List α × List α :=
  (a.reverse, d.map f)

theorem step_twice {α : Type*} (f : α → α) (hf : Function.Involutive f)
    (a d : List α) :
    step f (step f a d).1 (step f a d).2 = (a,d) := by
  have he : f ∘ f = id := funext hf
  simp [step, List.map_map, he]

theorem shift_cost (u v a b : ℝ) :
    max (2*min u v - 1) 0 ≤
      max (min u v + min a b - 1) 0 + max (max (u-a) 0) (max (v-b) 0) := by
  let t := max (max (u-a) 0) (max (v-b) 0)
  have ha : u-a ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb : v-b ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have ht : 0 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm : min u v - t ≤ min a b := le_min
    (by linarith [min_le_left u v]) (by linarith [min_le_right u v])
  apply max_le
  · linarith [le_max_left (min u v + min a b - 1) (0:ℝ)]
  · exact add_nonneg (le_max_right _ _) ht

theorem endpoint_square (a b : ℝ) :
    (max (a-b) 0)^2 + (max (b-a) 0)^2 = (a-b)^2 := by
  rcases le_total a b with h|h
  · rw [max_eq_right (by linarith : a-b ≤ 0), max_eq_left (by linarith : 0 ≤ b-a)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ a-b), max_eq_right (by linarith : b-a ≤ 0)]
    ring

theorem shift_max (a b : ℝ) : (max a b)^2 ≤ a^2+b^2 := by
  rcases le_total a b with h|h
  · rw [max_eq_right h]; nlinarith [sq_nonneg a]
  · rw [max_eq_left h]; nlinarith [sq_nonneg b]

theorem pair_disagreement (a b y : ℝ) :
    (a-b)^2/4 ≤ ((a-y)^2+(b-y)^2)/2 := by
  nlinarith [sq_nonneg (a+b-2*y)]

#print axioms remainder
#print axioms uniform_identity
#print axioms price_lower
#print axioms cutoff_error
#print axioms two_mass
#print axioms collision
#print axioms step_twice
#print axioms shift_cost
#print axioms endpoint_square
#print axioms shift_max
#print axioms pair_disagreement
end E86Weight
