import YangMillsWilsonLink

/-! A single Wilson plaquette in the fundamental representation of SU(2).
The two transverse links are identity. The opposite parallel link enters inverted.
The unnormalized trace convention is equation (5) of Zenodo 19614728. -/

namespace YangMillsPlaquetteOscillation
open Matrix Set
open scoped BigOperators
noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

def minusOne : SU2 := ⟨-(1 : Mat), by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    simp
  · simp [Matrix.det_neg]⟩

private theorem minusOne_inv : minusOne⁻¹ = minusOne := by
  apply Subtype.ext
  change star (-(1 : Mat)) = -(1 : Mat)
  simp

def face (β : ℝ) (u v : SU2) : ℝ :=
  β * (2 - (u.val * (v⁻¹).val).trace.re)

def normalizedAction {n : ℕ} (β : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  β * (1 - A.trace.re / (n : ℝ))

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills in
theorem site_cost_eq {g : GaugeGroup} {l : ℕ+} (β : ℝ) (U : Configuration g l)
    (p : YangMillsWilsonLink.Face l) :
    β * YangMillsWilsonLink.cost U p =
      normalizedAction β (plaquette U p.1 p.2.1.1 p.2.1.2).val.val := rfl

def normalizedFace (β : ℝ) (u v : SU2) : ℝ :=
  normalizedAction β (u.val * (v⁻¹).val)

theorem face_eq_twice_normalized (β : ℝ) (u v : SU2) :
    face β u v = 2 * normalizedFace β u v := by
  unfold face normalizedFace normalizedAction
  push_cast
  ring

/-- Changing the opposite edge from identity to its negative changes the
single-plaquette action by this function of the updated edge. -/
def changeAt (β : ℝ) (u : SU2) := face β u minusOne - face β u 1

theorem change_formula (β : ℝ) (u : SU2) :
    changeAt β u = 2 * β * u.val.trace.re := by
  unfold changeAt face
  rw [minusOne_inv, inv_one]
  change β * (2 - (u.val * -(1 : Mat)).trace.re) -
    β * (2 - (u.val * (1 : Mat)).trace.re) = _
  simp
  ring

theorem witnessed_oscillation (β : ℝ) :
    changeAt β 1 - changeAt β minusOne = 8 * β := by
  rw [change_formula, change_formula]
  change 2 * β * (1 : Mat).trace.re - 2 * β * (-(1 : Mat)).trace.re = _
  simp
  ring

private theorem trace_bounds (u : SU2) : -2 ≤ u.val.trace.re ∧ u.val.trace.re ≤ 2 := by
  let A := u.val
  have hu : A * star A = 1 := Matrix.mem_unitaryGroup_iff.mp
    (Matrix.specialUnitaryGroup_le_unitaryGroup u.property)
  have diag_bound (i : Fin 2) : -1 ≤ (A i i).re ∧ (A i i).re ≤ 1 := by
    have row : ∑ j, Complex.normSq (A i j) = 1 := by
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.mul_conj, Complex.re_sum] using
        congrArg (fun M : Mat => (M i i).re) hu
    have h := Finset.single_le_sum (f := fun j => Complex.normSq (A i j))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    rw [row, Complex.normSq_apply] at h
    constructor
    · by_contra! hneg
      nlinarith [mul_pos (by linarith : 0 < -(A i i).re - 1)
        (by linarith : 0 < -(A i i).re + 1), sq_nonneg (A i i).im]
    · by_contra! hpos
      nlinarith [mul_pos (by linarith : 0 < (A i i).re - 1)
        (by linarith : 0 < (A i i).re + 1), sq_nonneg (A i i).im]
  change -2 ≤ A.trace.re ∧ A.trace.re ≤ 2
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re]
  constructor <;> linarith [(diag_bound 0).1, (diag_bound 0).2,
    (diag_bound 1).1, (diag_bound 1).2]

theorem exact_oscillation {β : ℝ} (hβ : 0 ≤ β) :
    IsGreatest (range fun p : SU2 × SU2 => changeAt β p.1 - changeAt β p.2) (8*β) := by
  refine ⟨⟨(1,minusOne), witnessed_oscillation β⟩, ?_⟩
  rintro _ ⟨⟨u,v⟩,rfl⟩
  simp only [change_formula]
  have ht := sub_le_sub (trace_bounds u).2 (trace_bounds v).1
  linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*β by positivity)]

theorem normalized_witness (β : ℝ) :
    (normalizedFace β 1 minusOne - normalizedFace β 1 1) -
      (normalizedFace β minusOne minusOne - normalizedFace β minusOne 1) = 4*β := by
  have h := witnessed_oscillation β
  simp only [changeAt, face_eq_twice_normalized] at h
  linarith

/-- No tail in the weak-coupling regime has a uniform C/β bound,
even using the smaller trace-normalized action from the problem. -/
theorem no_inverse_beta_bound (C lower : ℝ) :
    ∃ β : ℝ, lower < β ∧ 0 < β ∧ C/β <
      (normalizedFace β 1 minusOne - normalizedFace β 1 1) -
      (normalizedFace β minusOne minusOne - normalizedFace β minusOne 1) := by
  let β := max (max 1 C) lower + 1
  have h1 : (1:ℝ) < β := by
    dsimp [β]
    linarith [le_max_left (1:ℝ) C, le_max_left (max 1 C) lower]
  have hC : C < β := by
    dsimp [β]
    linarith [le_max_right (1:ℝ) C, le_max_left (max 1 C) lower]
  have hL : lower < β := by
    dsimp [β]
    linarith [le_max_right (max 1 C) lower]
  refine ⟨β, hL, by linarith, ?_⟩
  rw [normalized_witness, div_lt_iff₀ (show 0 < β by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ β - 1 by linarith) (show 0 ≤ β by linarith)]

end
end YangMillsPlaquetteOscillation

