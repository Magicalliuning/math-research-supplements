import Mathlib

/-! The centered sawtooth estimate and the exceptional orbit modulo seven. -/
namespace A402459.CircleOrders
open Finset

theorem sawtooth {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (f χ : ι → ℂ) (z c : ℂ) (i₀ : ι)
    (ht : ∀ i, χ i=z*χ (σ i))
    (hs : ∀ i, f (σ i)-f i=c-(if i=i₀ then 1 else 0))
    (hzero : ∑ i, χ i=0) (hu : ‖χ i₀‖=1) :
    ‖z-1‖*‖∑ i, f i*χ i‖=1 := by
  have h₁ : ∑ i, f (σ i)*χ i=z*∑ i, f i*χ i := by
    calc
      _ = ∑ i, z*(f (σ i)*χ (σ i)) := by
        apply sum_congr rfl
        intro i _
        rw [ht i]
        ring
      _ = _ := by
        rw [←mul_sum]
        exact congrArg (z * ·) (Equiv.sum_comp σ (fun i => f i * χ i))
  have h₂ : ∑ i, (f (σ i)-f i)*χ i= -χ i₀ := by
    simp_rw [hs,sub_mul]
    rw [sum_sub_distrib,←mul_sum,hzero]
    simp [ite_mul]
  simp_rw [sub_mul] at h₂
  rw [sum_sub_distrib,h₁] at h₂
  rw [←norm_mul,sub_mul,one_mul,h₂,norm_neg,hu]

theorem strict_sine (x : ℝ) (hp : 0<x) (hq : x<Real.pi/6) :
    2*Real.sin x < Real.sin (3*x) := by
  have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi/2)≤x) (by linarith [Real.pi_pos]) hq
  rw [Real.sin_pi_div_six] at h
  have t := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
  rw [Real.sin_three_mul]
  have := mul_pos (mul_pos t (show 0<1-2*Real.sin x by linarith))
    (show 0<1+2*Real.sin x by linarith)
  nlinarith

theorem triangle (U V W : ℂ) (x y : ℝ) (he : U+V+W=0)
    (hx : 0<x) (hy : 2*x<y) (hu : x*‖U‖=1) (hv : y*‖V‖≤1) (hw : y*‖W‖≤1) :
    False := by
  have ht : U= -(V+W) := by linear_combination he
  have hh := norm_add_le V W
  rw [←norm_neg (V+W),←ht] at hh
  have hp : 0<‖U‖ := pos_of_mul_pos_right (show 0<x*‖U‖ by linarith) hx.le
  have hs := mul_lt_mul_of_pos_right hy hp
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0≤y by linarith)
  nlinarith

def ctr (n : ℤ) := (n+3)%7-3

theorem seven_center (t : ℤ) (hl : -3≤t) (hr : t≤3)
    (h : ∀ x : ℤ, ctr x+ctr (2*x+t)+ctr (4*x-t)=0) : t=0 := by
  have hp := h 3
  have hn := h (-3)
  unfold ctr at hp hn
  have h₁ : -1 ≤ t ∧ t ≤ 1 := by omega
  rcases (show t= -1 ∨ t=0 ∨ t=1 by omega) with ht|ht|ht
  · have := h (-1)
    norm_num [ctr,ht] at this
  · exact ht
  · have := h 1
    norm_num [ctr,ht] at this

theorem seven_test (x : ℤ) : ctr x+ctr (2*x)+ctr (4*x)=0 := by
  have h : x=7*(x/7)+(x%7) := by omega
  have hl := Int.emod_nonneg x (by decide : (7:ℤ)≠0)
  have hr := Int.emod_lt_of_pos x (by decide : (0:ℤ)<7)
  unfold ctr
  interval_cases h₀ : x%7 <;> omega

theorem seven_noncentral (x : ℤ)
    (h₁ : -2 ≤ ctr x ∧ ctr x ≤ 2)
    (h₂ : -2 ≤ ctr (2*x) ∧ ctr (2*x) ≤ 2)
    (h₃ : -2 ≤ ctr (4*x) ∧ ctr (4*x) ≤ 2) : x%7=0 := by
  have hl := Int.emod_nonneg x (by decide : (7:ℤ)≠0)
  have hr := Int.emod_lt_of_pos x (by decide : (0:ℤ)<7)
  unfold ctr at *
  interval_cases h₀ : x%7 <;> omega

theorem lifted_step (x y b : ℝ) (n a : ℤ)
    (hb : 2 ≤ b ∧ b ≤ 5) (hx : -1/2<x ∧ x<1/2) (hy : -1/2<y ∧ y<1/2)
    (ha : -3 ≤ a ∧ a≤3) (h : b*x=(a:ℝ)+y+7*n) : -2 ≤ a ∧ a ≤ 2 := by
  have h₀ : -5/2 < b*x ∧ b*x < 5/2 := by
    constructor <;> nlinarith
  have h₁ : (-3:ℤ)<a+7*n := by exact_mod_cast (show (-3:ℝ)<(a:ℝ)+7*n by linarith)
  have h₂ : a+7*n<(3:ℤ) := by exact_mod_cast (show (a:ℝ)+7*n<(3:ℝ) by linarith)
  omega

theorem no_center (c : ℕ → ℤ) (u : ℕ) (he : ∀ k, c (k+1)=c k)
    (hu : (c u-c 0+1)%7=0) : False := by
  have hc : ∀ j, c j=c 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => exact (he j).trans ih
  rw [hc u] at hu
  norm_num at hu

theorem binary_rectangle (a b c d : ℤ) (h₀ : 0≤a ∧ a≤1) (h₁ : 0≤b ∧ b≤1)
    (h₂ : 0≤c ∧ c≤1) (h₃ : 0≤d ∧ d≤1) (h : a+d=b+c) :
    (a=b ∧ c=d) ∨ (a=c ∧ b=d) := by omega

theorem counter_identity (T H C m : ℚ) (h : C-H=m*(T+1)) :
    T*H+C=(T+1)*(H+m) := by linear_combination h

#print axioms sawtooth
#print axioms strict_sine
#print axioms triangle
#print axioms seven_center
#print axioms seven_test
#print axioms seven_noncentral
#print axioms lifted_step
#print axioms no_center
#print axioms binary_rectangle
#print axioms counter_identity
end A402459.CircleOrders
