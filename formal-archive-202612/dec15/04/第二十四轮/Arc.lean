import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Arc04
open Finset
set_option maxHeartbeats 600000

-- Derivative of the even first variation after dividing out c.
theorem split_re (x y s : ℝ) :
    (s-1)+(x^2+y^2)-(x^2-y^2)=s-1+2*y^2 := by ring

theorem local_identity (x y s a b : ℝ)
    (ha : a+2*(s-1+2*y^2)=0) (hb : b-4*x*y=0) :
    a^2+b^2 = -2*(a*(s-1))-2*(a*(x^2+y^2))+2*(a*(x^2-y^2)+2*b*x*y) := by
  linarith [congrArg (fun z : ℝ => z*a) ha,congrArg (fun z : ℝ => z*b) hb]

variable {ι : Type*} (F : Finset ι) (x y s a b : ι → ℝ)

theorem accel_zero
    (ha : ∀ i ∈ F, a i+2*(s i-1+2*(y i)^2)=0)
    (hb : ∀ i ∈ F, b i-4*x i*y i=0)
    (h1 : ∑ i ∈ F, a i*(s i-1)=0)
    (h2 : ∑ i ∈ F, a i*((x i)^2+(y i)^2)=0)
    (h3 : ∑ i ∈ F, (a i*((x i)^2-(y i)^2)+2*b i*x i*y i)=0) :
    ∀ i ∈ F, a i=0 ∧ b i=0 := by
  have hs : ∑ i ∈ F, ((a i)^2+(b i)^2)=0 := by
    calc
      _ = ∑ i ∈ F, (-2*(a i*(s i-1))-2*(a i*((x i)^2+(y i)^2))+
          2*(a i*((x i)^2-(y i)^2)+2*b i*x i*y i)) := by
        exact sum_congr rfl (fun i hi => local_identity _ _ _ _ _ (ha i hi) (hb i hi))
      _ = 0 := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,h1,h2,h3]
        ring
  intro i hi
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ =>
    add_nonneg (sq_nonneg (a j)) (sq_nonneg (b j)))).mp hs i hi
  constructor <;> nlinarith [sq_nonneg (a i),sq_nonneg (b i)]

theorem sign (s x y : ℝ) (h1 : s-1+2*y^2=0)
    (h2 : x*y=0) (h3 : (1+s)*y=0) :
    (s=1 ∧ y=0) ∨ (s= -1 ∧ x=0 ∧ y^2=1) := by
  by_cases hy : y=0
  · left
    rw [hy] at h1
    exact ⟨by linarith,hy⟩
  · have hs := (mul_eq_zero.mp h3).resolve_right hy
    exact Or.inr ⟨by linarith,(mul_eq_zero.mp h2).resolve_right hy,by linarith⟩

theorem count_signs [DecidableEq ι] [DecidablePred (fun i => s i= -1)]
    (hs : ∀ i ∈ F, s i=1 ∨ s i= -1) :
    ∑ i ∈ F, s i = (F.card:ℝ)-2*((F.filter (fun i => s i= -1)).card:ℝ) := by
  classical
  calc
    _ = ∑ i ∈ F, ((1:ℝ)-2*(if s i= -1 then 1 else 0)) := by
      apply sum_congr rfl
      intro i hi
      rcases hs i hi with h|h <;> simp [h] <;> norm_num
    _ = _ := by
      rw [sum_sub_distrib,← mul_sum,← sum_filter]
      simp

-- F contains exactly one member of each nonzero opposite pair.
theorem no_arc_data [DecidableEq ι]
    (hc : F.card=312)
    (ha : ∀ i ∈ F, a i+2*(s i-1+2*(y i)^2)=0)
    (hb : ∀ i ∈ F, b i-4*x i*y i=0)
    (h1 : ∑ i ∈ F, a i*(s i-1)=0)
    (h2 : ∑ i ∈ F, a i*((x i)^2+(y i)^2)=0)
    (h3 : ∑ i ∈ F, (a i*((x i)^2-(y i)^2)+2*b i*x i*y i)=0)
    (h4 : (∀ i ∈ F, a i=0 ∧ b i=0) → ∀ i ∈ F, (1+s i)*y i=0)
    (hp : ∑ i ∈ F, s i= -13) : False := by
  classical
  have hz := accel_zero F x y s a b ha hb h1 h2 h3
  have hsgn : ∀ i ∈ F, s i=1 ∨ s i= -1 := by
    intro i hi
    obtain ⟨z1,z2⟩ := hz i hi
    have h := sign (s i) (x i) (y i) (by linarith [ha i hi])
        (by linarith [hb i hi]) (h4 hz i hi)
    exact h.imp And.left And.left
  have h := count_signs F s hsgn
  rw [hp,hc] at h
  let k := (F.filter (fun i => s i= -1)).card
  have hk : 2*(k:ℝ)=325 := by
    dsimp [k]
    norm_num at h
    linarith
  rcases le_or_gt k 162 with hle|hgt
  · have : (k:ℝ) ≤ 162 := by exact_mod_cast hle
    linarith
  · have hg : 163 ≤ k := by omega
    have : 163 ≤ (k:ℝ) := by exact_mod_cast hg
    linarith

theorem line_divisibility (p q n : ℕ) (hp : 5 ≤ p)
    (hq : q%(p-1)=1) (h : 2*((p-1)*n)=q*(q+1)) : False := by
  have hm : 2*((p-1)*n)%(p-1) = 0 := by
    rw [← mul_assoc,mul_comm 2, mul_assoc,Nat.mul_mod_right]
  rw [h,Nat.mul_mod,Nat.add_mod,hq] at hm
  have h1 : 1%(p-1)=1 := Nat.mod_eq_of_lt (by omega)
  have h2 : 2%(p-1)=2 := Nat.mod_eq_of_lt (by omega)
  rw [h1,show 1+1=2 by rfl,h2,one_mul,h2] at hm
  contradiction

end Arc04
#print axioms Arc04.split_re
#print axioms Arc04.local_identity
#print axioms Arc04.accel_zero
#print axioms Arc04.sign
#print axioms Arc04.count_signs
#print axioms Arc04.no_arc_data
#print axioms Arc04.line_divisibility
