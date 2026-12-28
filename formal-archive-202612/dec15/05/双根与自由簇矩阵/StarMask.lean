import Mathlib

open Finset
namespace StarMask

theorem upper_unique {α : Type*} [Fintype α] [PartialOrder α] [DecidableLE α]
    (p r : α → ℝ)
    (h : ∀ a, ∑ b ∈ univ.filter (a ≤ ·), p b =
                 ∑ b ∈ univ.filter (a ≤ ·), r b) : p = r := by
  classical
  by_contra hne
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  let s := univ.filter (fun i => p i ≠ r i)
  have hs : s.Nonempty := ⟨a, by simp [s,ha]⟩
  obtain ⟨i,hi,hmax⟩ := s.exists_maximal hs
  let t := univ.filter (i ≤ ·)
  have hit : i ∈ t := by simp [t]
  have heq : ∑ b ∈ t.erase i, p b = ∑ b ∈ t.erase i, r b := by
    apply sum_congr rfl
    intro b hb
    obtain ⟨hbi,hbt⟩ := mem_erase.mp hb
    have hib := (mem_filter.mp hbt).2
    by_contra hbr
    have hbs : b ∈ s := by simp [s,hbr]
    exact hbi (le_antisymm (hmax hbs hib) hib)
  have he : ∑ b ∈ t, p b = ∑ b ∈ t, r b := h i
  rw [← add_sum_erase t p hit, ← add_sum_erase t r hit, heq] at he
  exact (mem_filter.mp hi).2 (add_right_cancel he)

theorem wire (p q t u : ℝ) (hq : 0 < q) (hp : p ≤ 1) (hn : 0 ≤ p) :
    let d := 1-(1-q)*p
    t-p*u = d^2/q*(q*t/d-(q*p/d)*((u-(1-q)*t)/d)) := by
  dsimp
  have hd : 0 < 1-(1-q)*p := by
    rcases hn.eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith [mul_pos hq h]
  have aux (D : ℝ) (hD : D ≠ 0) :
      D^2/q*(q*t/D-(q*p/D)*((u-(1-q)*t)/D)) =
      D*t - p*(u-(1-q)*t) := by
    field_simp
  rw [aux _ hd.ne']
  ring

theorem geometric (a b q h : ℝ) (ha : 0 < a) (ha' : a < 1) (hb : b < 1)
    (hq : 0 < q) (hh : 0 < h) :
    (1-a)/(1-b)*(b/a)=(q*b/(h*(1-b)))/(q*a/(h*(1-a))) := by
  have : 0 < 1-a := by linarith
  have : 0 < 1-b := by linarith
  field_simp

theorem joint_choice (p C₀ C₁ g₀ g₁ f₀ f₁ : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hc : 0 ≤ C₀) (hc' : 0 ≤ C₁) (hg : g₀ ≤ g₁) (hf : f₀ ≤ f₁) :
    0 ≤ (1-p)*(C₀+g₀*f₀)+p*(C₁+g₁*f₁)
       -((1-p)*g₀+p*g₁)*((1-p)*f₀+p*f₁) := by
  have he : (1-p)*(C₀+g₀*f₀)+p*(C₁+g₁*f₁)
       -((1-p)*g₀+p*g₁)*((1-p)*f₀+p*f₁)
       = (1-p)*C₀ + p*C₁ + p*(1-p)*(g₁-g₀)*(f₁-f₀) := by ring
  rw [he]
  obtain ⟨hl,hu⟩ := hp
  have := sub_nonneg.mpr hu
  have hgf := sub_nonneg.mpr hg
  have hff := sub_nonneg.mpr hf
  positivity

theorem repaired (p d ε h C t s Z : ℝ)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hd : 0 ≤ d) (he : 0 ≤ ε)
    (hz : 0 < Z) (h1 : 1-p ≤ d) (h2 : d*ε ≤ h*C) (h3 : s*(1+d*t) ≤ Z) :
    (1-h)*C ≤ C - d*s*ε/Z*(1+t*(1-p)) := by
  rw [div_mul_eq_mul_div, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hz]
  have ha : s*(1+t*(1-p)) ≤ Z :=
    le_trans (mul_le_mul_of_nonneg_left
      (by nlinarith [mul_le_mul_of_nonneg_left h1 ht] : 1+t*(1-p) ≤ 1+d*t) hs) h3
  nlinarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hd he),
    mul_le_mul_of_nonneg_right h2 hz.le]

theorem two_arm_obstruction (a b : ℝ) (ha : 1/6 ≤ a/5) (hb : 1/6 ≤ b/5) :
    1 < a+b := by linarith

#print axioms upper_unique
#print axioms wire
#print axioms geometric
#print axioms joint_choice
#print axioms repaired
#print axioms two_arm_obstruction
end StarMask
