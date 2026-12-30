import LeftPhysical

/-! Scalar allocation for the whole left half of the signed arc. The
two retained rows are interchangeable. At both endpoint row masses
and whenever the sum of costs is at most one, the common cost a is used. -/
noncomputable section
open scoped Real
namespace Qutrit.U171
open Qutrit.U711

structure Left (a b : ℝ) : Prop where
  a0 : 0 ≤ a
  a1 : a ≤ 1
  b0 : 0 < b
  b1 : b ≤ 1/2

def cost (b u v : ℝ) : ℝ := max ((1-b^2)^2*u) ((2*b)^2*v)
def diag (a b k u : ℝ) := 1-k-(1-a)*(1-b^2)*u
def off (a b u v : ℝ) :=
  (1-a)^2 * max ((1-b^2)^2*u*(1-u)) ((2*b)^2*v*(1-v))

def Plan (a b u v k l d e : ℝ) : Prop :=
  0 ≤ k ∧ 0 ≤ l ∧ k ≤ capRow a b ∧ l ≤ capRow a b ∧
  0 ≤ d ∧ 0 ≤ e ∧ d+e = weakRow a b ∧
  a*(1-a)*cost b u v ≤ d*k ∧ a*(1-a)*cost b (1-u) (1-v) ≤ e*l ∧
  ((k = a ∧ l = a) ∨ off a b u v ≤ diag a b k u * diag a b l (1-u))

def HasPlan (a b u v : ℝ) : Prop := ∃ k l d e : ℝ, Plan a b u v k l d e

variable {a b u v : ℝ}
theorem Left.first_range (h : Left a b) : 3/4 ≤ 1-b^2 ∧ 1-b^2 ≤ 1 := by
  constructor <;> nlinarith [h.b1,h.b0,sq_nonneg b]

theorem Left.second_range (h : Left a b) : 0 ≤ 2*b ∧ 2*b ≤ 1 := by
  constructor <;> linarith [h.b0,h.b1]

theorem Left.cap (h : Left a b) : a ≤ capRow a b := by
  unfold capRow
  linarith [mul_nonneg (sub_nonneg.mpr h.a1) (sq_nonneg b)]

theorem Left.weak (h : Left a b) : 1-a ≤ weakRow a b := by
  unfold weakRow
  linarith [mul_nonneg h.a0 (sq_nonneg b)]

theorem Left.diag_lower ( _h : Left a b) {k : ℝ} (hk : k ≤ capRow a b) (_hu : u ≤ 1) :
    (1-a)*(1-b^2)*(1-u) ≤ diag a b k u := by
  unfold diag; unfold capRow at hk
  linarith

theorem cost_nonneg (b u v : ℝ) (hu : 0 ≤ u) : 0 ≤ cost b u v :=
  (mul_nonneg (sq_nonneg _) hu).trans (le_max_left _ _)

theorem simple (h : Left a b) (hu : 0 ≤ u) (hu1 : u ≤ 1) (v : ℝ)
    (ht : cost b u v+cost b (1-u) (1-v) ≤ 1 ∨ a*(1-a) = 0) : HasPlan a b u v := by
  have hn := sub_nonneg.mpr h.a1
  have hw := h.weak
  rcases ht with ht|ht
  · let d := (1-a)*cost b u v
    have h0 : 0 ≤ d := mul_nonneg hn (cost_nonneg _ _ _ hu)
    have hl : (1-a)*cost b (1-u) (1-v) ≤ weakRow a b-d := by
      unfold d;linarith only [hw,mul_le_mul_of_nonneg_left ht hn]
    have he := (mul_nonneg hn (cost_nonneg b _ (1-v) (sub_nonneg.mpr hu1))).trans hl
    exact ⟨a,a,d,weakRow a b-d,h.a0,h.a0,h.cap,h.cap,h0,he,by ring,
      le_of_eq (by unfold d;ring),by linarith only [mul_le_mul_of_nonneg_left hl h.a0],
      Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨a,a,0,weakRow a b,h.a0,h.a0,h.cap,h.cap,le_rfl,hn.trans hw,zero_add _,
      by simp [ht],by rw [ht,zero_mul];exact mul_nonneg (hn.trans hw) h.a0,
      Or.inl ⟨rfl,rfl⟩⟩

theorem plan_swap (h : HasPlan a b (1-u) (1-v)) : HasPlan a b u v := by
  obtain ⟨k,l,d,e,hk,hl,hkc,hlc,hd,he,hde,h1,h2,hp⟩ := h
  rw [sub_sub_cancel,sub_sub_cancel] at h2
  refine ⟨l,k,e,d,hl,hk,hlc,hkc,he,hd,(add_comm ..).trans hde,h2,h1,?_⟩
  rcases hp with h0|h0
  · exact .inl h0.symm
  · right
    rw [sub_sub_cancel,mul_comm (diag ..) (diag ..)] at h0
    have heq : off a b (1-u) (1-v) = off a b u v := by
      unfold off
      rw [sub_sub_cancel,sub_sub_cancel]
      congr 2 <;> ring
    rwa [heq] at h0

theorem pay {x y k l : ℝ} (ha : 0 < a) (ha1 : a < 1) (hw : 0 < weakRow a b)
    (hk : 0 < k) (hl : 0 < l) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : scaleRow a b*x/k + scaleRow a b*y/l ≤ 1) :
    ∃ d e, 0 ≤ d ∧ 0 ≤ e ∧ d+e = weakRow a b ∧ a*(1-a)*x ≤ d*k ∧ a*(1-a)*y ≤ e*l := by
  let d := a*(1-a)*x/k
  let e := a*(1-a)*y/l
  have hn := sub_pos.mpr ha1
  have hd : 0 ≤ d := by unfold d;positivity
  have he : 0 ≤ e := by unfold e;positivity
  have hs : d+e ≤ weakRow a b := by
    unfold scaleRow at h
    unfold d e
    field_simp at h ⊢
    linarith only [h]
  exact ⟨d,weakRow a b-d,hd,by linarith,by ring,
    (div_mul_cancel₀ _ hk.ne').symm.le,(div_le_iff₀ hl).mp (show e ≤ _ by linarith)⟩

theorem mixed (h : Left a b) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (_hv1 : v ≤ 1)
    (ha : 0 < a) (ha1 : a < 1)
    (h0 : cost b u v = (1-b^2)^2*u) (h1 : cost b (1-u) (1-v) = (2*b)^2*(1-v)) :
    HasPlan a b u v := by
  let g := max (1/2) (1-v)
  have hg : 1/2 ≤ g := le_max_left _ _
  have hvg : 1-v ≤ g := le_max_right _ _
  have hgt : g ≤ 1 := max_le (by norm_num) (by linarith)
  have hi : Input a b g := ⟨ha,ha1,h.b0,h.b1,hg,hgt⟩
  obtain ⟨k,l,hk,hl,hkc,hlc,hbud,hdet⟩ := mixed_physical hi hu hu1
  have hcost : scaleRow a b*cost b u v/k + scaleRow a b*cost b (1-u) (1-v)/l ≤ 1 := by
    rw [h0,h1,← mul_assoc (scaleRow ..)]
    apply le_trans _ hbud
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ hl.le
    apply mul_le_mul_of_nonneg_left _ hi.scale.le
    rw [secondFee,show (2*b)^2 = 4*b^2 by ring]
    exact mul_le_mul_of_nonneg_left hvg (by positivity)
  obtain ⟨d,e,hd,he,hs,hk0,hl0⟩ := pay ha ha1 hi.weak hk hl
    (cost_nonneg b _ v hu) (cost_nonneg b _ (1-v) (sub_nonneg.mpr hu1)) hcost
  refine ⟨k,l,d,e,hk.le,hl.le,hkc,hlc,hd,he,hs,hk0,hl0,Or.inr ?_⟩
  have hA : 0 ≤ 1-b^2 := by linarith [h.first_range.1]
  have hs' := sub_nonneg.mpr h.a1
  rw [off,mul_max_of_nonneg _ _ (sq_nonneg _)]
  apply max_le
  · have hl' := h.diag_lower (u:=1-u) hlc (by linarith)
    rw [sub_sub_cancel] at hl'
    have hp := h.diag_lower hkc hu1
    have hn : 0 ≤ (1-a)*(1-b^2)*u := by positivity
    have hm : 0 ≤ (1-a)*(1-b^2)*(1-u) := mul_nonneg (by positivity) (sub_nonneg.mpr hu1)
    linarith only [mul_le_mul hp hl' hn (hm.trans hp)]
  · have hx : v*(1-v) ≤ g*(1-g) := by
      unfold g; rw [max_def];split <;> nlinarith [sq_nonneg (v-1/2)]
    rw [coupling,mul_pow,Real.sq_sqrt (mul_nonneg (by linarith : 0 ≤ g)
      (sub_nonneg.mpr hgt))] at hdet
    unfold diag
    linarith only [hdet,mul_le_mul_of_nonneg_left hx
      (mul_nonneg (sq_nonneg (1-a)) (sq_nonneg (2*b)))]

theorem plan_all (h : Left a b) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    HasPlan a b u v := by
  by_cases ht : cost b u v+cost b (1-u) (1-v) ≤ 1 ∨ a*(1-a) = 0
  · exact simple h hu hu1 v ht
  push Not at ht
  have ha : 0 < a := h.a0.lt_of_ne fun e => ht.2 (by rw [← e,zero_mul])
  have ha1 : a < 1 := h.a1.lt_of_ne fun e => ht.2 (by rw [e,sub_self,mul_zero])
  have hm : (1-b^2)^2 ≤ 1 := by nlinarith [h.first_range.1,h.first_range.2]
  have hn : (2*b)^2 ≤ 1 := by nlinarith [h.second_range.1,h.second_range.2]
  have hsu := (show 1 < cost b u v+cost b (1-u) (1-v) from ht.1)
  rcases le_total ((2*b)^2*v) ((1-b^2)^2*u) with hx|hx <;>
    rcases le_total ((2*b)^2*(1-v)) ((1-b^2)^2*(1-u)) with hy|hy
  · rw [cost,cost,max_eq_left hx,max_eq_left hy] at hsu;linarith
  · exact mixed h hu hu1 hv hv1 ha ha1 (max_eq_left hx) (max_eq_right hy)
  · apply plan_swap
    apply mixed h (sub_nonneg.mpr hu1) (by linarith) (sub_nonneg.mpr hv1) (by linarith)
      ha ha1 (max_eq_left hy)
    rw [sub_sub_cancel,sub_sub_cancel]
    exact max_eq_right hx
  · rw [cost,cost,max_eq_right hx,max_eq_right hy] at hsu;linarith

#check plan_all
#print axioms plan_all
end Qutrit.U171
