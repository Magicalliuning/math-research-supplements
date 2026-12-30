import Mathlib.Tactic

/-! Finite algebra behind the change of law on one marked direction.
The infinite exchangeability and conditioning arguments are supplied in the text. -/
namespace E86Recovery
noncomputable section
open Finset

/-- Eliminate the factors outside a chosen face, given the one-vertex
conditional expectation step. No independence of the edge score is assumed. -/
theorem project {ι : Type*} [DecidableEq ι] (J : Finset ι → ℝ) (s t : Finset ι)
    (inc : t ⊆ s)
    (cancel : ∀ u : Finset ι, t ⊆ u → ∀ i ∈ u, i ∉ t → J u = J (u.erase i))
    : J s = J t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : t = s
    · rw [h]
    obtain ⟨i, hi, hi'⟩ := Finset.exists_of_ssubset (show t ⊂ s from
      ⟨inc, fun hi => h (Finset.Subset.antisymm inc hi)⟩)
    refine (cancel s inc i hi hi').trans (ih _ (erase_ssubset hi) ?_)
    intro j hj
    exact mem_erase.mpr ⟨fun eq => hi' (eq ▸ hj), inc hj⟩

/-- The two perturbed probability vectors are nonnegative. -/
theorem valid (a p q : ℝ) (ha : 0 < a) (hu : a < 1)
    (hq : 0 ≤ q) (dom : a*q ≤ p) :
    0 ≤ (p+a*q)/(1+a) ∧ 0 ≤ (p-a*q)/(1-a) := by
  have h := mul_nonneg ha.le hq
  exact ⟨div_nonneg (by linarith) (by linarith),
    div_nonneg (by linarith) (by linarith)⟩

theorem normalized (a p q : ℝ) (ha : -1 < a) :
    (p+a*q)/(1+a) + (1-p+a*(1-q))/(1+a) = 1 := by
  rw [← add_div, div_eq_iff (by linarith : (1:ℝ)+a ≠ 0)]
  ring

/-- The plus and minus tilts cancel their linear terms on a bipartite edge. -/
theorem mixture (a x y : ℝ) (ha : 0 < a) (hu : a < 1) :
    (1-a^2)*(((1+a*x)/(1+a))*((1-a*y)/(1-a))+
      ((1-a*x)/(1-a))*((1+a*y)/(1+a)))/2 + a^2*x*y = 1 := by
  have hp : 1+a ≠ 0 := by linarith
  have hm : 1-a ≠ 0 := by linarith
  field_simp
  ring

/-- Either strict loss contradicts extremality. -/
theorem optimal (a b u v : ℝ) (ha : 0 < a) (hu : a < 1)
    (ub : u ≤ b) (vb : v ≤ b)
    (hm : b = (1-a^2)*u+a^2*v) : u = b ∧ v = b := by
  have hp : 0 < 1 - a^2 := by nlinarith
  have hq : 0 < a^2 := by positivity
  have h₁ := mul_nonneg hp.le (sub_nonneg.mpr ub)
  have h₂ := mul_nonneg hq.le (sub_nonneg.mpr vb)
  have h₃ : (1-a^2)*(b-u) + a^2*(b-v) = 0 := by nlinarith
  constructor
  · by_contra hn
    have := mul_pos hp (sub_pos.mpr (lt_of_le_of_ne ub hn))
    linarith
  · by_contra hn
    have := mul_pos hq (sub_pos.mpr (lt_of_le_of_ne vb hn))
    linarith

/-- Score of a square in the empty-square bound. -/
theorem corner (a b c d : ℝ) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1)
    (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1)
    (hs : a+b+c+d ≤ 2) : (a+c)*(b+d)/4 ≤
      (1-a)*(1-b)*(1-c)*(1-d)/16 := by
  rcases ha with rfl | rfl
  all_goals rcases hb with rfl | rfl
  all_goals rcases hc with rfl | rfl
  all_goals rcases hd with rfl | rfl
  all_goals norm_num at *

/-- Elimination in the support-cover inequality, using unnormalised intersection r. -/
theorem support (p s r u v h : ℝ)
    (var : h^2 = s*(1-s))
    (floor : 2*p-1 + (2*p-1)^2/2 + u^2 + v^2 ≤ r)
    (left : r/2 ≤ p*s+u*h) (right : r/2 ≤ p*s+v*h) :
    (3+4*(p-1/2) - Real.sqrt (9+8*(p-1/2)))/2 ≤ s := by
  have hcost : p-1/2+(p-1/2)^2 ≤ p*s+s*(1-s)/4 := by
    nlinarith only [floor, left, right, var, sq_nonneg (2*u-h), sq_nonneg (2*v-h)]
  have hs := le_abs_self (3+4*(p-1/2)-2*s)
  have hle : (3+4*(p-1/2)-2*s)^2 ≤ 9+8*(p-1/2) := by nlinarith only [hcost]
  have ht := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq_eq_abs] at ht
  linarith

/-- No false absence after thinning, and equality of the two densities forces recovery. -/
theorem recovery (a q missing gained : ℝ)
    (ha : 0 < a) (prod : a*missing = 0) (hm : 0 ≤ gained)
    (maximal : q + gained - missing ≤ q) :
    missing = 0 ∧ gained = 0 := by
  have h := (mul_eq_zero.mp prod).resolve_left ha.ne'
  exact ⟨h, by linarith⟩

end
end E86Recovery

#print axioms E86Recovery.project
#print axioms E86Recovery.valid
#print axioms E86Recovery.normalized
#print axioms E86Recovery.mixture
#print axioms E86Recovery.optimal
#print axioms E86Recovery.corner
#print axioms E86Recovery.support
#print axioms E86Recovery.recovery
