import BudgetInterior

/-! Convert the determinant to the common physical row allocation of
Li–Wang note 571f2938. The transfer uses only the first and total
bounds on row costs and is independent of the test probability. -/
noncomputable section
open scoped Real
namespace Qutrit.U711

structure Input (a b g : ℝ) : Prop where
  apos : 0 < a
  atop : a < 1
  bpos : 0 < b
  btop : 2*b ≤ 1-b^2
  glo : 1/2 ≤ g
  ghi : g ≤ 1

def capRow (a b : ℝ) := 1-(1-a)*(1-b^2)
def weakRow (a b : ℝ) := 1-a*(1-b^2)
def scaleRow (a b : ℝ) := a*(1-a)/weakRow a b
def coupling (a b g : ℝ) := (1-a)*(2*b)*√(g*(1-g))

variable {a b g : ℝ}

theorem Input.htop (h : Input a b g) : b^2 ≤ 7/40 := by
  have hl : b ≤ 5/12 := by nlinarith [h.btop]
  nlinarith [h.bpos]

theorem Input.domain (h : Input a b g) : Domain ((1-a)/a) (b^2) g :=
  ⟨div_pos (sub_pos.mpr h.atop) h.apos,sq_pos_of_pos h.bpos,h.htop,h.glo,h.ghi⟩

theorem Input.weak (h : Input a b g) : 0 < weakRow a b := by
  unfold weakRow; linarith [h.atop,mul_nonneg h.apos.le (sq_nonneg b)]

theorem Input.scale (h : Input a b g) : 0 < scaleRow a b :=
  div_pos (mul_pos h.apos (sub_pos.mpr h.atop)) h.weak

theorem Input.units (h : Input a b g) :
    scaleRow a b * limitC ((1-a)/a) (b^2) = capRow a b ∧
    scaleRow a b * limitM ((1-a)/a) (b^2) = 1 ∧
    scaleRow a b ^ 2 * crossFee ((1-a)/a) (b^2) g = coupling a b g ^ 2 := by
  have ha := h.apos
  have hs := sub_pos.mpr h.atop
  have hw := h.weak
  have hg := mul_nonneg (show 0 ≤ g by linarith [h.glo]) (sub_nonneg.mpr h.ghi)
  refine ⟨?_,?_,?_⟩
  · unfold scaleRow limitC capRow
    field_simp
    unfold weakRow
    ring
  · unfold scaleRow limitM
    field_simp
    unfold weakRow
    ring
  · unfold scaleRow crossFee secondFee coupling
    rw [mul_pow _ (√_),Real.sq_sqrt hg]
    field_simp
    unfold weakRow
    ring

def Allocation (a b g r₀ r₁ : ℝ) : Prop :=
  ∃ k₀ k₁ d₀ d₁ : ℝ, 0 < k₀ ∧ k₀ ≤ k₁ ∧ k₁ ≤ capRow a b ∧
    0 ≤ d₀ ∧ 0 ≤ d₁ ∧ d₀+d₁ = weakRow a b ∧
    a*(1-a)*r₀ ≤ d₀*k₀ ∧ a*(1-a)*r₁ ≤ d₁*k₁ ∧
    coupling a b g ^ 2 ≤ (capRow a b-k₀)*(1-k₁)

theorem physical {r₀ r₁ : ℝ} (h : Input a b g) (hr0 : 0 ≤ r₀) (hr1 : 0 ≤ r₁)
    (hu : r₀ ≤ (1-b^2)^2) (ht : r₀+r₁ ≤ (1-b^2)^2+(2*b)^2*g) :
    Allocation a b g r₀ r₁ := by
  obtain ⟨e,f,he,hef,hf,hb,hp⟩ := transfer (costs_all h.domain) hu
    (show r₀+r₁ ≤ firstFee (b^2)+secondFee (b^2) g from by
      unfold firstFee secondFee; linarith only [ht])
  have hf0 := he.trans_le hef
  have hρ := h.scale
  have hw := h.weak
  have he0 : 0 ≤ r₀/e := div_nonneg hr0 he.le
  have hf1 : 0 ≤ r₁/f := div_nonneg hr1 hf0.le
  have he1 : r₁/f ≤ 1-r₀/e := by linarith
  obtain ⟨hC,hM,hU⟩ := h.units
  refine ⟨scaleRow a b*e,scaleRow a b*f,weakRow a b*(r₀/e),weakRow a b*(1-r₀/e),
    mul_pos hρ he,mul_le_mul_of_nonneg_left hef hρ.le,
    (mul_le_mul_of_nonneg_left hf hρ.le).trans_eq hC,mul_nonneg hw.le he0,
    mul_nonneg hw.le (hf1.trans he1),by ring,?_,?_,?_⟩
  · unfold scaleRow
    field_simp; exact le_rfl
  · have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he1 hw.le) (mul_pos hρ hf0).le
    apply le_trans _ hh
    unfold scaleRow
    field_simp; exact le_rfl
  · rw [← hU,← hC]
    have ht' := mul_le_mul_of_nonneg_left hp (sq_nonneg (scaleRow a b))
    have hff : 1 - scaleRow a b*f =
        scaleRow a b*(limitM ((1-a)/a) (b^2)-f) := by rw [mul_sub,hM]
    rw [hff,← mul_sub]
    linarith only [ht']

#check physical
#print axioms Input.units
#print axioms physical
end Qutrit.U711
