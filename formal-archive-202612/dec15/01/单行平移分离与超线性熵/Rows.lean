import Mathlib

namespace E86Rows

open Finset

theorem blocked (f b t g h : ℝ) (hf : f=0 ∨ f=1) (hb : b=0 ∨ b=1)
    (ht : t=0 ∨ t=1) (hg : g=0 ∨ g=1) (hh : h=0 ∨ h=1)
    (hfree : f*t*g*h=0) : f*b*(g+h) ≤ f*b+b*(1-t) := by
  rcases hf with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases ht with rfl|rfl <;>
    rcases hg with rfl|rfl <;> rcases hh with rfl|rfl <;> norm_num at *

theorem move (f b u v : ℝ) (hf : f=0 ∨ f=1) (hb : b=0 ∨ b=1)
    (hu : u=0 ∨ u=1) (hv : v=0 ∨ v=1) :
    |f*b-u*v| ≤ |b-u|+|f-v| := by
  rcases hf with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num

theorem translated_slices (a aₘ p m δ z z' : ℝ)
    (hu : z ≤ a+δ/2) (he : z' - z ≤ m*δ) (hl : 2*p-2*aₘ*(1-a) ≤ z') :
    (2*aₘ-1)*a ≤ 2*(aₘ-p)+(m+1/2)*δ := by linarith

theorem gap (a p t : ℝ) (hp : p ≤ a) (htp : 0 ≤ t) (ht : t=2*p-1) (h : 2*(a-p)<t^2) :
    0 < (2*a-1)*t-2*(a-p) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) htp]

theorem signed_pair (u₀ u₁ v₀ v₁ c : ℝ) (h : c*(u₀+v₁-1) ≤ 0) :
    c*(u₀+v₀-1)+c*(u₁+v₁-1) ≤ -c*(u₀-v₀)+c*(u₁-v₁) := by linarith

theorem omitted (u v z : ℝ) (hu : u=0 ∨ u=1) (hv : v=0 ∨ v=1)
    (hz' : z ≤ 1) :
    (1-z)*(u+v-1) ≤ (1-z)*(u*v) := by
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hz')
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num

theorem selected_count (n L b : ℕ) (hb : b ≤ 1) :
    min (n+b) L = min n L + (if n < L then b else 0) := by
  split <;> omega

theorem sign_cancel (past c : ℝ) : (past-c)^2+(past+c)^2 =
    2*past^2 + 2*c^2 := by ring

theorem second_moment {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (w : Ω → ℝ) (d : ι → Ω → ℝ) (L : ℝ)
    (orth : ∀ i j, i ≠ j → (∑ x, w x * (d i x * d j x)) = 0)
    (budget : (∑ i, ∑ x, w x * (d i x)^2) ≤ L) :
    (∑ x, w x * (∑ i, d i x)^2) ≤ L := by
  have diag (i : ι) :
      (∑ x, w x * (d i x * ∑ j, d j x)) = ∑ x, w x * (d i x)^2 := by
    simp only [mul_sum]
    rw [sum_comm, sum_eq_single_of_mem i (mem_univ i)]
    · simp only [sq]
    · intro j _ hj
      exact orth i j (Ne.symm hj)
  calc
    _ = ∑ x, ∑ i, w x * (d i x * ∑ j, d j x) := by
      apply sum_congr rfl
      intro x _
      rw [sq, sum_mul, mul_sum]
    _ = ∑ i, ∑ x, w x * (d i x)^2 := by rw [sum_comm]; simp_rw [diag]
    _ ≤ _ := budget

theorem signed_estimate {Ω : Type*} [Fintype Ω]
    (w s r : Ω → ℝ) (L : ℝ) (hL : 0 < L)
    (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (hr : ∀ x, |r x| ≤ 1) (hs : ∑ x, w x*(s x)^2 ≤ L) :
    (∑ x, w x * (r x * s x)) ≤ Real.sqrt L := by
  have hsq := Real.sq_sqrt hL.le
  have aux (x : Ω) :
      (2*Real.sqrt L)*(w x*(r x*s x)) ≤ w x*(s x)^2 + w x*L := by
    have hr' := abs_le.mp (hr x)
    have ha : (r x)^2 ≤ 1 := by nlinarith [hr'.1,hr'.2]
    have hb : 2*Real.sqrt L*(r x*s x) ≤ (s x)^2 + L := by
      have hc : (Real.sqrt L*r x)^2 ≤ L := by
        rw [mul_pow, hsq]
        exact mul_le_of_le_one_right hL.le ha
      nlinarith [sq_nonneg (s x-Real.sqrt L*r x)]
    linarith [mul_le_mul_of_nonneg_left hb (hw x)]
  have h := sum_le_sum (s := univ) fun x _ => aux x
  rw [← mul_sum, sum_add_distrib, ← sum_mul, mass] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*Real.sqrt L by positivity)
  nlinarith

theorem layer_sum {ι : Type*} [Fintype ι] (u z c : ι → ℝ) (L : ℝ)
    (tail : ∀ j, u j-z j ≤ c j)
    (paid : ∀ j, z j ≤ 1/Real.sqrt L)
    (budget : ∑ j, c j ≤ L) :
    (∑ j, u j) ≤ L + (Fintype.card ι:ℝ)*(1/Real.sqrt L) := by
  calc
    _ ≤ ∑ j, (c j + 1/Real.sqrt L) :=
      sum_le_sum fun j _ => by linarith [tail j,paid j]
    _ ≤ _ := by simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
                exact add_le_add_left budget _

theorem binomial_shift_cost (p q L m θ : ℝ)
    (h : q ≤ L/m+1/Real.sqrt L+(m+1)*θ)
    (h' : 2*p-1 ≤ q+2*m*θ) :
    2*p-1 ≤ L/m+1/Real.sqrt L+(3*m+1)*θ := by linarith

theorem swap_not_period : (false && true) = (true && false) ∧
    (false && false) ≠ (true && true) := by decide

theorem entropy_chain (H h : ℕ → ℝ) (hm : Monotone h)
    (hh : ∀ n, h n ≤ H (n+1)-H n) (s k : ℕ) (hsk : s ≤ k) :
    ((k:ℝ)-s) * h s ≤ H k - H s := by
  induction k, hsk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    push_cast
    linarith [hm hk, hh k]

end E86Rows

#print axioms E86Rows.blocked
#print axioms E86Rows.move
#print axioms E86Rows.translated_slices
#print axioms E86Rows.gap
#print axioms E86Rows.signed_pair
#print axioms E86Rows.omitted
#print axioms E86Rows.selected_count
#print axioms E86Rows.sign_cancel
#print axioms E86Rows.second_moment
#print axioms E86Rows.signed_estimate
#print axioms E86Rows.layer_sum
#print axioms E86Rows.binomial_shift_cost
#print axioms E86Rows.swap_not_period
#print axioms E86Rows.entropy_chain
