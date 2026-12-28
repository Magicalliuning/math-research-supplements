import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Magnetic slice estimates. The parity identities use coordinates modulo two,
as induced by an even-sided cubic lattice. -/
namespace YangMillsSlicePressure
open scoped BigOperators
open MeasureTheory
noncomputable section

/-- A private spatial link has the same single-face Cauchy bound for every
translation of its Haar density. The hypotheses state the two Haar L² moments. -/
theorem one_link {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a b : α → ℝ) {z : ℝ} (ha : Integrable (fun x => (a x)^2) μ)
    (hb : Integrable (fun x => (b x)^2) μ) (hab : Integrable (fun x => a x*b x) μ)
    (ea : ∫ x, (a x)^2 ∂μ = z) (eb : ∫ x, (b x)^2 ∂μ = z) :
    (∫ x, a x*b x ∂μ) ≤ z := by
  have h := integral_mono (hab.const_mul 2) (ha.add hb) (fun x =>
    (show 2*(a x*b x) ≤ (a x)^2+(b x)^2 by nlinarith [sq_nonneg (a x-b x)]))
  change (∫ x, 2*(a x*b x) ∂μ) ≤ ∫ x, (a x)^2+(b x)^2 ∂μ at h
  rw [integral_const_mul,integral_add ha hb,ea,eb] at h
  linarith

/-- Weighted Schur estimate for a symmetric nonnegative finite slice. -/
theorem schur {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (B f : ι → ℝ)
    (pos : ∀ i j, 0 ≤ K i j) (sym : ∀ i j, K i j=K j i) {r : ℝ}
    (row : ∀ i, (∑ j, K i j*(B j)^2) ≤ r) :
    (∑ i, ∑ j, K i j*(B i*f i)*(B j*f j)) ≤ r*∑ i, (f i)^2 := by
  have each (i j : ι) :
      2*(K i j*(B i*f i)*(B j*f j)) ≤
      (f i)^2*(K i j*(B j)^2)+(f j)^2*(K j i*(B i)^2) := by
    rw [← sym i j]
    nlinarith [mul_nonneg (pos i j) (sq_nonneg (f i*B j-f j*B i))]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => each i j
  simp_rw [← Finset.mul_sum,Finset.sum_add_distrib] at h
  have sw := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j : ι => (f j)^2*(K j i*(B i)^2))
  simp_rw [← Finset.mul_sum] at sw
  rw [sw] at h
  simp_rw [← Finset.mul_sum] at h
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (row i) (sq_nonneg (f i))
  rw [← Finset.sum_mul] at b
  linarith [mul_comm r (∑ i, (f i)^2)]

abbrev ParitySite := Fin 3 → ZMod 2
def step (x : ParitySite) (k : Fin 3) : ParitySite := fun i => x i + if i = k then 1 else 0
def signBit (x : ParitySite) (i : Fin 3) : ZMod 2 := ∑ j : Fin 3, if j < i then x j else 0
def gaugeBit (k : Fin 3) (x : ParitySite) : ZMod 2 := ∑ j : Fin 3, if k < j then x j else 0

/-- The static center twist reverses every spatial plaquette. -/
theorem face_flip : ∀ (x : ParitySite) (i j : Fin 3), i ≠ j →
    signBit x i + signBit (step x i) j + signBit (step x j) i + signBit x j = 1 := by
  decide +kernel

/-- Translation of this twist differs by the indicated vertex gauge. -/
theorem translation_gauge : ∀ (x : ParitySite) (k i : Fin 3),
    signBit (step x k) i + signBit x i = gaugeBit k x + gaugeBit k (step x i) := by
  decide +kernel

end
end YangMillsSlicePressure
