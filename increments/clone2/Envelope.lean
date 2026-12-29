import Ritz
import Mathlib.Order.ConditionallyCompleteLattice.Basic
noncomputable section
namespace Clone2.Bounds
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem compare_cheb {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (n : ℕ) :
    cheb a n ≤ cheb b n ∧ cheb a (n+1)-cheb a n ≤ cheb b (n+1)-cheb b n := by
  induction n with
  | zero => simp [cheb,hab]
  | succ n ih =>
    have h : cheb a (n+1) ≤ cheb b (n+1) := by linarith only [ih.1,ih.2]
    refine ⟨h,?_⟩
    rw [show cheb a (n+2) = 2*a*cheb a (n+1)-cheb a n by rw [cheb],
      show cheb b (n+2) = 2*b*cheb b (n+1)-cheb b n by rw [cheb]]
    have hh := mul_le_mul (sub_le_sub hab (le_refl (1:ℝ))) h (grows ha (n+1)).1.le
      (show 0 ≤ b-1 by linarith)
    linarith only [hh,ih.2]

def tolerance (a : ℝ) (n : ℕ) : ℝ := 1 / (2*(a-1)*cheb a n ^ 2)

theorem tolerance_pos {a : ℝ} (ha : 1 < a) (n : ℕ) : 0 < tolerance a n := by
  unfold tolerance
  have h := (grows ha n).1
  have hp := sub_pos.mpr ha
  positivity

theorem ritz_uniform (P D : Projector E) (z : E) (j : ℝ) (hz : 0 < en z) (n : ℕ)
    {y : E} (hy : P.f y = y) {a : ℝ} (ha : 1 < a) (h : (2+a)/8 ≤ rating D z j y) :
    ∃ v ∈ space (twist D P) (seed P z) n, P.f v = v ∧
      rating D z j y ≤ rating D z j v + tolerance a n := by
  let b := 8 * rating D z j y - 2
  have hab : a ≤ b := by unfold b; linarith
  have hb := ha.trans_le hab
  have he : rating D z j y = (2+b)/8 := by unfold b;ring
  let v := mixedTrial P D z b n
  refine ⟨v,in_space _ _ _ _,trial_range P D z b n,?_⟩
  rw [← sub_le_iff_le_add']
  by_cases hp : rating D z j y - rating D z j v ≤ 0
  · exact hp.trans (tolerance_pos ha n).le
  have hgap := (ritz_gap P D z j hz n hy hb he).trans (bound_seed P z)
  have ht : (a-1)*cheb a n ^ 2 ≤ (b-1)*cheb b n ^ 2 :=
    mul_le_mul (sub_le_sub hab (le_refl (1:ℝ)))
      (pow_le_pow_left₀ (grows ha n).1.le (compare_cheb ha hab n).1 2)
      (sq_nonneg _) (by linarith)
  have hu := mul_le_mul ht (le_add_of_nonneg_right (nonneg v)) hz.le
    (mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg _))
  have hc := (grows ha n).1
  have hd := sub_pos.mpr ha
  rw [tolerance,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ hz).mp
  change 8 * (b-1) * cheb b n ^ 2 * (en z + en v) *
    (rating D z j y - rating D z j v) ≤ 4 * en z at hgap
  linarith only [hgap,mul_le_mul_of_nonneg_right hu (not_le.mp hp).le]

def floorBeta : ℝ := 2598/1000

theorem concrete :
    tolerance floorBeta 4 < 1/300000 ∧ tolerance floorBeta 8 < 1/10^11 := by
  norm_num [tolerance,floorBeta,cheb]

/-- Set-level transfer for any union of finite instances. The bound's left end
can contain an independently known attainable baseline. -/
theorem sup_envelope {S L : Set ℝ} {a : ℝ} (n : ℕ) (ha : 1 < a)
    (base : (2+a)/8 ≤ sSup L) (hl : L.Nonempty) (inc : L ⊆ S) (bd : BddAbove S)
    (hs : ∀ w ∈ S, (2+a)/8 ≤ w → ∃ v ∈ L, w ≤ v + tolerance a n) :
    sSup L ≤ sSup S ∧ sSup S ≤ sSup L + tolerance a n := by
  refine ⟨csSup_le_csSup bd hl inc,csSup_le (hl.mono inc) ?_⟩
  intro w hw
  by_cases h : (2+a)/8 ≤ w
  · obtain ⟨v,hv,he⟩ := hs w hw h
    exact he.trans (add_le_add (le_csSup (bd.mono inc) hv) le_rfl)
  · exact (le_of_not_ge h).trans (base.trans (le_add_of_nonneg_right (tolerance_pos ha n).le))

end Clone2.Bounds
