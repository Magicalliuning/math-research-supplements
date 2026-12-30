import OfficialDefs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
A fourth-moment identity for two independent, finite lists of complex vectors.
The proof keeps the two normalizations separate. No equivalence between the
two index sets is used.
-/
open scoped BigOperators ComplexConjugate
noncomputable section
namespace S7
variable {I P Q : Type} [Fintype I] [Fintype P] [Fintype Q]

def coef (w : I → ℝ) (a b : I → ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * a i * b i

def twice (w : I → ℝ) (e : I × I) : ℝ := w e.1 * w e.2

def corr (a : I → ℂ) (e : I × I) : ℂ := conj (a e.1) * a e.2

def avg (r : ℝ) (a : P → I → ℂ) (i : I) : ℂ := (r : ℂ) * ∑ p, a p i

def moment (r : ℝ) (a : P → I → ℂ) :=
  avg r (fun p => corr (corr (a p)))

theorem cast_sum (a : I → ℝ) :
    ((∑ i, a i : ℝ) : ℂ) = ∑ i, (a i : ℂ) :=
  map_sum Complex.ofRealHom _ _

theorem re_sum (a : I → ℂ) :
    (∑ i, a i).re = ∑ i, (a i).re :=
  map_sum Complex.reAddGroupHom _ _

theorem coef_norm (w : I → ℝ) (a b : I → ℂ) :
    (Complex.normSq (coef w a b) : ℂ) = coef (twice w) (corr a) (corr b) := by
  rw [Complex.normSq_eq_conj_mul_self]
  unfold coef
  rw [map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  simp only [twice, corr, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem coef_fourth (w : I → ℝ) (a b : I → ℂ) :
    ((Complex.normSq (coef w a b) ^ 2 : ℝ) : ℂ) =
      coef (twice (twice w)) (corr (corr a)) (corr (corr b)) := by
  rw [← coef_norm, ← coef_norm, Complex.normSq_ofReal, pow_two]

theorem coef_flip (w : I → ℝ) (a b : I → ℂ) : coef w a b = coef w b a := by
  apply Fintype.sum_congr
  intro i
  ring

theorem coef_avg (w : I → ℝ) (a : P → I → ℂ) (b : I → ℂ) (r : ℝ) :
    coef w (avg r a) b = (r : ℂ) * ∑ p, coef w (a p) b := by
  unfold coef avg
  rw [Finset.sum_comm (s := Finset.univ (α := P)), Finset.mul_sum]
  apply Fintype.sum_congr
  intro i
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Fintype.sum_congr
  intro p
  ring

theorem coef_avgs (w : I → ℝ) (a : P → I → ℂ) (b : Q → I → ℂ) (r s : ℝ) :
    coef w (avg r a) (avg s b) = (r : ℂ) * s * ∑ p, ∑ q, coef w (a p) (b q) := by
  rw [coef_avg, mul_assoc, Finset.mul_sum (a := (s : ℂ))]
  congr 1
  apply Fintype.sum_congr
  intro p
  rw [coef_flip, coef_avg]
  congr 1
  apply Fintype.sum_congr
  intro q
  exact coef_flip _ _ _

theorem moment_factor (w : I → ℝ) (a : P → I → ℂ) (b : Q → I → ℂ) (r s : ℝ) :
    ((r * s * ∑ p, ∑ q, Complex.normSq (coef w (a p) (b q)) ^ 2 : ℝ) : ℂ) =
    coef (twice (twice w)) (moment r a) (moment s b) := by
  unfold moment
  rw [coef_avgs]
  simp only [Complex.ofReal_mul, cast_sum, coef_fourth]

theorem coef_re (w : I → ℝ) (a b : I → ℂ) :
    (coef w a b).re = ∑ i, w i * (a i * b i).re := by
  unfold coef
  rw [re_sum]
  apply Fintype.sum_congr
  intro i
  rw [mul_assoc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem coef_gap (w : I → ℝ) (a b : I → ℂ) :
    (coef w a (fun i => conj (a i))).re + (coef w b (fun i => conj (b i))).re -
       2 * (coef w a b).re =
    ∑ i, w i * Complex.normSq (a i - conj (b i)) := by
  rw [coef_re, coef_re, coef_re, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Fintype.sum_congr
  intro i
  rw [Complex.normSq_sub, Complex.normSq_conj, starRingEnd_self_apply,
    Complex.mul_conj, Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re]
  ring

omit [Fintype I] in
theorem twice_nonneg (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (e : I × I) :
    0 ≤ twice w e := mul_nonneg (hw _) (hw _)

omit [Fintype I] in
theorem moment_phase (f g : P → I → ℂ) (r : ℝ)
    (h : ∀ p, ∃ ε : ℂ, conj ε * ε = 1 ∧ ∀ i, g p i = ε * conj (f p i)) :
    moment r g = fun i => conj (moment r f i) := by
  funext i
  unfold moment avg
  rw [map_mul, Complex.conj_ofReal, map_sum]
  congr 1
  apply Fintype.sum_congr
  intro p
  obtain ⟨ε, he, hg⟩ := h p
  have h' (j : I × I) : corr (g p) j = conj (corr (f p) j) := by
    simp only [corr, hg, map_mul, starRingEnd_self_apply]
    calc
      _ = (conj ε * ε) * (f p j.1 * conj (f p j.2)) := by ring
      _ = _ := by rw [he, one_mul]
  change conj (corr (g p) i.1) * corr (g p) i.2 =
    conj (conj (corr (f p) i.1) * corr (f p) i.2)
  rw [h', h', map_mul]

end S7
