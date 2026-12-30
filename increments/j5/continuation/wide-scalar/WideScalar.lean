import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Quantitative test for a spectrum near a pure partial transpose.
The one-sided cubic bound and a bound on the orthogonal residual
are separate inputs. -/
noncomputable section
namespace Qutrit.WideResidual
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pair_sq {f : ι → ℝ} {i j : ι} (hne : i ≠ j) :
    f i ^ 2 + f j ^ 2 ≤ ∑ a, f a ^ 2 := by
  have hh : ({i,j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  have h := Finset.sum_le_sum_of_subset_of_nonneg hh (fun k _ _ => sq_nonneg (f k))
  rwa [Finset.sum_pair hne] at h

theorem large_root {y : ι → ℝ} {k : ι} (hmax : ∀ i, y i ≤ y k)
    (hp : ∑ i, y i ^ 2 ≤ 1) (hc : 89/100 ≤ ∑ i, y i ^ 3) :
    94/100 < y k := by
  have h₁ : 89/100 ≤ y k := by
    by_contra! hn
    have h (i : ι) : y i ^ 3 ≤ y k * y i ^ 2 := by
      linear_combination mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg (y i))
    have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
    rw [← Finset.mul_sum] at hl
    have ht : 0 ≤ ∑ i, y i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    rcases le_total 0 (y k) with hk|hk
    · linarith only [hc,hl,mul_le_of_le_one_right hk hp,hn]
    · linarith only [hc,hl,mul_nonpos_of_nonpos_of_nonneg hk ht]
  have h₂ (i : ι) (hi : i ≠ k) : y i ≤ 46/100 := by
    have h := (pair_sq (f := y) hi).trans hp
    nlinarith
  have h₃ (i : ι) : y i ^ 3 ≤ 46/100 * y i^2 +
      (if i = k then (y k-46/100)*(y k)^2 else 0) := by
    split
    · next h => subst i; exact le_of_eq (by ring)
    · next h =>
        linear_combination mul_le_mul_of_nonneg_right (h₂ i h) (sq_nonneg (y i))
  have h₄ := Finset.sum_le_sum (s := Finset.univ) fun i _ => h₃ i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)] at h₄
  by_contra! hn
  have h₅ : 0 ≤ (94/100-y k)*((y k)^2+48/100*y k+94/100*(48/100)) :=
    mul_nonneg (sub_nonneg.mpr hn) (by nlinarith)
  linarith only [hc,hp,h₄,h₅]

theorem small_defect {μ P : ℝ} (hm : 94/100 ≤ μ) (h1 : μ ≤ 1)
    (hk : P-μ^2 ≤ 12*(1-μ)^2) :
    1-μ ≤ 1-P ∧ P+1-2*μ ≤ 13*(1-P)^2 := by
  have hd : 1-μ ≤ 1-P := by
    have h := mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1-13*(1-μ) by linarith)
    linarith only [hk,h]
  exact ⟨hd,by linarith only [hk,pow_le_pow_left₀ (sub_nonneg.mpr h1) hd 2]⟩

theorem proximal {w s : ι → ℝ} {P μ : ℝ} (hp : (∑ i, w i^2) = P)
    (hs : (∑ i, s i^2) = 1) (h : μ ≤ ∑ i, w i * s i) :
    (∑ i, (w i-s i)^2) ≤ P+1-2*μ := by
  have he (i : ι) : (w i-s i)^2 = w i^2+s i^2-2*(w i*s i) := by ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hp,hs]
  linarith only [h]

theorem component {w s : ι → ℝ} {u : ℝ} (h : (∑ i, (w i-s i)^2) ≤ u) (i : ι) :
    (w i-s i)^2 ≤ u :=
  le_trans (Finset.single_le_sum (f := fun j => (w j-s j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)) h

theorem leading {w s : ι → ℝ} {P μ : ℝ} (hp : P ≤ 1) (hm : 94/100 ≤ μ)
    (h : (∑ i, (w i-s i)^2) ≤ P+1-2*μ) {i : ι} (hi : w i ≤ 59/100) :
    s i ≤ 16/17 := by
  have hc := component h i
  by_contra! hn
  nlinarith only [hc,hp,hm,show 16/17-59/100 < s i-w i by linarith]

theorem gap_control {w s : ι → ℝ} {P μ : ℝ}
    (h : (∑ i, (w i-s i)^2) ≤ P+1-2*μ) (hm : 94/100 ≤ μ) (h1 : μ ≤ 1)
    (hk : P-μ^2 ≤ 12*(1-μ)^2) {i j : ι} (hne : i ≠ j) (hz : s i+s j = 0) :
    (w i+w j)^2 ≤ 26*(1-P)^2 := by
  have hp := pair_sq (f := fun l => w l-s l) hne
  have hl := hp.trans (h.trans (small_defect hm h1 hk).2)
  have he : w i+w j = (w i-s i)+(w j-s j) := by linarith only [hz]
  rw [he]
  linarith only [hl,sq_nonneg ((w i-s i)-(w j-s j))]

#print axioms large_root
#print axioms small_defect
#print axioms proximal
#print axioms leading
#print axioms gap_control
end Qutrit.WideResidual
