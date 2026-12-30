import Mathlib
namespace E86Tags

theorem switch_count (n a : ℝ) (hn : 0 < n) (ha : 0 < a) :
    ((n-1)*a+2*a)/(2*n*a)=1/2+1/(2*n) := by field_simp; ring

theorem noise_cancel (a b c d : ℤ) (ha : a^2=1) (hb : b^2=1)
    (hc : c^2=1) (hd : d^2=1) : (a*b)*(c*d)*(a*c)*(b*d)=1 := by
  rw [show (a*b)*(c*d)*(a*c)*(b*d)=a^2*b^2*c^2*d^2 by ring,
    ha,hb,hc,hd]
  decide

theorem poly_xor (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  revert a b c d
  decide

theorem class_alias {ι : Type*} [DecidableEq ι] (a b i : ι) (hab : a ≠ b) :
    (fun x => xor (decide (x=a)) (decide (x=b))) ≠ (fun x => decide (x=i)) := by
  intro he
  have hl := congrFun he a
  have hr := congrFun he b
  simp [hab,Ne.symm hab] at hl hr
  exact hab (hl.trans hr.symm)

open scoped RealInnerProductSpace
open Finset
theorem pair_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → E)
    (ho : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ⟪f i, f j⟫ = 0)
    (hu : ∀ i ∈ s, ‖f i‖^2=1) :
    ‖∑ i ∈ s, f i‖^2 = (s.card:ℝ) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  calc
    _ = ∑ _i ∈ s, (1:ℝ) := by
      refine sum_congr rfl (fun i hi => ?_)
      rw [inner_sum, sum_eq_single_of_mem i hi, real_inner_self_eq_norm_sq, hu i hi]
      exact fun j hj hji => ho i hi j hj hji
    _ = _ := by simp

theorem full_rank {ι : Type*} [DecidableEq ι] (s : Finset (ι × Bool))
    (hs : s.Nonempty) :
    ∃ j : ι, ∃ a : Bool,
      (s.filter (fun z => z.1 = j ∧ (a = true → z.2 = true))).card=1 := by
  obtain ⟨⟨j,b⟩,hj⟩ := hs
  by_cases h : (j,true) ∈ s
  · refine ⟨j,true,?_⟩
    suffices s.filter (fun z => z.1 = j ∧ (true = true → z.2 = true)) = {(j,true)}
      by rw [this]; simp
    ext ⟨x,c⟩
    by_cases he : x=j
    · subst x
      cases c <;> simp [h]
    · simp [he]
  · have hb : b=false := by cases b <;> simp_all
    subst b
    refine ⟨j,false,?_⟩
    suffices s.filter (fun z => z.1 = j ∧ (false = true → z.2 = true)) = {(j,false)}
      by rw [this]; simp
    ext ⟨x,c⟩
    by_cases he : x=j
    · subst x
      cases c <;> simp [h,hj]
    · simp [he]

theorem distinct_pair {ι : Type*} [DecidableEq ι] (i j k : ι) (h : j ≠ k)
    (u v : Bool) :
    (fun x => xor (decide (x=j)) (u && decide (x=i))) ≠
      (fun x => xor (decide (x=k)) (v && decide (x=i))) := by
  intro he
  have hj := congrFun he j
  have hk := congrFun he k
  by_cases hji : j=i
  · have hki : k≠i := fun e => h (hji.trans e.symm)
    simp [h.symm,hki] at hk
  · simp [h,hji] at hj

theorem coefficient_odd (x : ℝ) : ((1:ℝ)*x+(-1)*x)/2=0 := by ring

theorem source_bound (s t a b c : ℝ) (ht : 0 < t) (h : s - c ≤ t*b)
    (h' : t*a ≤ s) : a - c/t ≤ b := by
  field_simp
  linarith

theorem joint_values {ι : Type*} [DecidableEq ι] (s : Finset (ι × Bool))
    (a : ι) : (s.filter (fun z => z.1=a)).card ≤ 2 := by
  have hs : (s.filter (fun z => z.1=a)) ⊆ {(a,true),(a,false)} := by
    rintro ⟨x,b⟩ hx
    obtain ⟨_,he⟩ := mem_filter.mp hx
    change x=a at he
    subst x
    cases b <;> simp
  exact (card_le_card hs).trans (by simp)

theorem exp_budget (k n : ℝ) (hn : 0 < n) :
    k*n*(2*k/n)^2=4*k^3/n := by field_simp; ring

theorem tail_control (x y r n : ℝ) (h : x ≤ r+n*y) (hn : 0 < n) :
    x/n ≤ r/n+y := by field_simp; linarith

end E86Tags

#print axioms E86Tags.switch_count
#print axioms E86Tags.noise_cancel
#print axioms E86Tags.poly_xor
#print axioms E86Tags.class_alias
#print axioms E86Tags.pair_orthogonal
#print axioms E86Tags.full_rank
#print axioms E86Tags.distinct_pair
#print axioms E86Tags.coefficient_odd
#print axioms E86Tags.source_bound
#print axioms E86Tags.joint_values
#print axioms E86Tags.exp_budget
#print axioms E86Tags.tail_control
