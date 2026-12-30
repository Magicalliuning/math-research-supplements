import EndpointWindow
import Mathlib.Algebra.Order.Archimedean.Basic
noncomputable section
namespace Clone2.Bounds
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P D : Projector E) (b : ℝ) (z : E) (c : ℝ)

def lowerAt (P D : Projector E) (b : ℝ) (z : E) (c : ℝ) (v : E) (n : ℕ) :=
  score D b z c (trial P b z (iterate P D b z v n))

def upperAt (P D : Projector E) (b : ℝ) (z : E) (c : ℝ) (v : E) (n : ℕ) :=
  cap P b z c (iterate P D b z v n)

theorem sandwich (hb : 1 < b) {v : E} (hv : D.f v = v) (n : ℕ) :
    (∃ y, P.f y = y ∧ score D b z c y = lowerAt P D b z c v n) ∧
    (∀ y, P.f y = y → score D b z c y ≤ upperAt P D b z c v n) ∧
    cheb b n ^ 2 * (upperAt P D b z c v n - lowerAt P D b z c v n) ≤
      2 * en (residual P D b z v) := by
  have hi := closed_iterate P D b z hv n
  refine ⟨⟨_,admissible P b z (iterate P D b z v n),rfl⟩, fun _ hy =>
    upper P D b z c hb hi hy,?_⟩
  rw [upperAt,lowerAt,width P D b z c hb hi,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (contraction P D b z hb hv n) (by norm_num)

theorem finite_detection (hb : 1 < b) {v : E} (hv : D.f v = v) {y : E} (hy : P.f y = y)
    (n : ℕ) (h : 2 * en (residual P D b z v) < cheb b n ^ 2 * score D b z c y) :
    0 < lowerAt P D b z c v n := by
  have hs := sandwich P D b z c hb hv n
  have h₁ := mul_le_mul_of_nonneg_left (hs.2.1 y hy) (sq_nonneg (cheb b n))
  by_contra! ha
  linarith only [h₁,h,hs.2.2,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (cheb b n)) ha]

/-- The universal upper test on the mixed variables is equivalent to testing only
the explicit mixed vectors at integer depths. All upper comparisons are retained. -/
theorem criterion (hb : 1 < b) {v : E} (hv : D.f v = v) :
    (∀ y, P.f y = y → score D b z c y ≤ 0) ↔
    ∀ n, lowerAt P D b z c v n ≤ 0 := by
  constructor
  · intro h n
    exact h _ (admissible P b z _)
  · intro h y hy
    by_contra! hp
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt
      (2 * en (residual P D b z v) / score D b z c y) hb
    have h₁ := (grows hb n).1
    have h₂ : 1 ≤ cheb b n :=
      le_trans (one_le_pow₀ hb.le) (grows_pow hb n)
    have h₃ : b^n ≤ cheb b n ^ 2 := by nlinarith [grows_pow hb n]
    have ht := (div_lt_iff₀ hp).mp (hn.trans_le h₃)
    exact (h n).not_gt (finite_detection P D b z c hb hv hy n ht)

end Clone2.Bounds
