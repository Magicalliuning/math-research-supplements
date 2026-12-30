import SharpSpread

/-! The constant four is optimal even when the trace is fixed and
both Hildebrand pencils are imposed. Positive spectra suffice. -/
noncomputable section
namespace Qutrit.Ranges
open Qutrit.CommonList

def tail (u : ℝ) := u^2*(1+u)/2
def family (u : ℝ) : Spec :=
  fun i => if i.val < 4 then 1+u else if i.val < 8 then 1 else tail u

theorem family_form (p : Triple) (u : ℝ) :
    halfForm 5 6 p (family u) =
      (p 1-u*(p 0+p 2)/2)^2 + (p 2-u*(2+u)*p 0/4)^2 +
        (u-u^2/4)*(p 2^2+u^2*p 0^2/4) := by
  norm_num [family,tail,halfForm]
  ring

theorem family_feasible {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : Feasible (family u) := by
  have ht₀ : 0 ≤ tail u := by unfold tail; positivity
  have ht₁ : tail u ≤ 1 := by
    unfold tail
    have h := mul_le_mul_of_nonneg_right (show u^2 ≤ 1 by nlinarith)
      (show 0 ≤ 1+u by linarith)
    linarith only [h,hu']
  have h : (H (family u) 5 6).PosSemidef := by
    apply (halfForm_psd ..).mpr
    intro p
    rw [family_form]
    have hpos : 0 ≤ u-u^2/4 := by nlinarith
    positivity
  have h' : H (family u) 6 5 = H (family u) 5 6 := by
    simp only [H,show family u 6 = family u 5 from rfl]
  refine ⟨?_,?_,h,h'.symm ▸ h⟩
  · apply Fin.antitone_iff_succ_le.mpr
    intro i
    fin_cases i <;> norm_num [family] <;> linarith
  · intro i
    unfold family
    split_ifs <;> linarith

theorem average_family (u : ℝ) : average (family u) = 1+u/2 := by
  norm_num [average,firstSum,family,Fin.sum_univ_succ]
  ring

theorem spread_family (u : ℝ) : spread (family u) = 2*u^2 := by
  rw [spread]
  simp only [average_family]
  norm_num [family,Fin.sum_univ_succ]
  ring

theorem choose_close {k : ℝ} (hk : k < 4) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ k*(1+u/2)*(1+u) < 4 := by
  let c := max 0 k
  have hc : 0 ≤ c := le_max_left _ _
  have hc' : c < 4 := max_lt (by norm_num) hk
  let u := (4-c)/16
  have hu : 0 < u := by unfold u; linarith
  have hu' : u ≤ 1 := by unfold u; linarith
  refine ⟨u,hu,hu',?_⟩
  have h : (1+u/2)*(1+u) ≤ 1+2*u := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_left h hc
  have h₂ := mul_le_mul_of_nonneg_right (show k ≤ c from le_max_right _ _)
    (show 0 ≤ (1+u/2)*(1+u) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hc'.le hu.le
  have h₄ : c+8*u < 4 := by unfold u; linarith
  linarith only [h₁,h₂,h₃,h₄]

theorem sharp_family {k : ℝ} (hk : k < 4) :
    ∃ x : Spec, Feasible x ∧ 0 < x 8 ∧ k*average x*x 8 < spread x := by
  obtain ⟨u,hu,hu',hh⟩ := choose_close hk
  have he : family u 8 = u^2*(1+u)/2 := rfl
  refine ⟨family u,family_feasible hu.le hu',by rw [he];positivity,?_⟩
  rw [average_family,spread_family,he]
  linarith only [mul_lt_mul_of_pos_right hh (sq_pos_of_pos hu)]

theorem average_scale (x : Spec) (r : ℝ) : average (r • x) = r * average x := by
  simp only [average,firstSum,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  ring

theorem spread_scale (x : Spec) (r : ℝ) : spread (r • x) = r^2 * spread x := by
  simp only [spread,average_scale,Pi.smul_apply,smul_eq_mul,← mul_sub,mul_pow,
    ← Finset.mul_sum]

theorem sharp_density {k : ℝ} (hk : k < 4) :
    ∃ x : Spec, Feasible x ∧ (∑ i, x i) = 1 ∧ 0 < x 8 ∧ k*average x*x 8 < spread x := by
  obtain ⟨x,hx,h8,hbad⟩ := sharp_family hk
  have ht : 0 < ∑ i, x i := Finset.sum_pos' (fun i _ => hx.2.1 i)
    ⟨8,Finset.mem_univ _,h8⟩
  let r := (∑ i, x i)⁻¹
  have hr : 0 < r := inv_pos.mpr ht
  refine ⟨r • x,hx.scale hr.le,?_,mul_pos hr h8,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ ht.ne'
  · rw [average_scale,spread_scale,Pi.smul_apply,smul_eq_mul]
    linear_combination mul_lt_mul_of_pos_left hbad (sq_pos_of_pos hr)

theorem best_constant (k : ℝ) :
    (∀ x : Spec, Feasible x → (∑ i, x i) = 1 → 0 < x 8 →
      spread x ≤ k*average x*x 8) ↔ 4 ≤ k := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨x,hx,ht,h8,hbad⟩ := sharp_density hn
    exact hbad.not_ge (h x hx ht h8)
  · intro hk x hx _ h8
    have hm : 0 ≤ average x := div_nonneg
      (Finset.sum_nonneg fun i _ => hx.2.1 i.castSucc) (by norm_num)
    exact (feasible_spread hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hm) h8.le)

#print axioms family_form
#print axioms family_feasible
#print axioms sharp_density
#print axioms best_constant
end Qutrit.Ranges
