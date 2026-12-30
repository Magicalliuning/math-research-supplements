import Marginal
import CubicObstruction

/-! Transfer the matrix cubic estimate to the spectral witness tests of the
original problem, and exclude the scalar vector from ScalarLimit.lean. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius ComplexConjugate
namespace Qutrit.Wick
open Qutrit.Cubic

theorem orbit_herm (V : Frame) (w : Spec) : (orbit V w).IsHermitian := by
  have hd : (diagonal (fun i => (w i : ℂ))).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases h : i = j
    · simp [h]
    · simp [h,Ne.symm h]
  rw [orbit,IsHermitian,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,hd.eq,Matrix.mul_assoc]

theorem orbit_positive {V : Frame} {w : Spec} (hb : Block V w) :
    BlockPositive (orbit V w) := by
  refine ⟨orbit_herm ..,fun x y => ?_⟩
  have he := (block_iff _ _).mp hb x y
  change 0 ≤ (orbit V w * vecMulVec (ket x y) (star (ket x y))).trace.re at he
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at he
  exact he

theorem orbit_trace {V : Frame} (hv : Unitary V) (w : Spec) :
    (orbit V w).trace = (total w : ℂ) := by
  rw [orbit,trace_mul_cycle,hv.1,one_mul,Matrix.trace_diagonal,total,Complex.ofReal_sum]

theorem orbit_prod {V : Frame} (hv : Unitary V) (w z : Spec) :
    orbit V w * orbit V z = orbit V (w*z) := by
  simp only [orbit,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ,hv.1,Matrix.one_mul,← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  simp

theorem orbit_tr2 {V : Frame} (hv : Unitary V) (w : Spec) :
    (tr2 (orbit V w)).re = squareSum w := by
  rw [tr2,orbit_prod hv,orbit_trace hv, Complex.ofReal_re]
  simp [total,squareSum,sq]

theorem orbit_tr3 {V : Frame} (hv : Unitary V) (w : Spec) :
    (tr3 (orbit V w)).re = cubeSum w := by
  rw [tr3,orbit_prod hv,orbit_prod hv,orbit_trace hv, Complex.ofReal_re]
  simp [total,cubeSum,pow_succ]

theorem rev_herm {W : Big} (h : W.IsHermitian) : (revA W).IsHermitian := by
  ext ⟨i,j⟩ ⟨k,l⟩
  exact h.apply (k,j) (i,l)

theorem rev_purity (W : Big) : tr2 (revA W) = tr2 W := by
  rw [tr2,tr2,trace_two,trace_two,Finset.sum_comm]
  simp only [sub_revA]

theorem spectral_cubic {V : Frame} {w : Spec} (hv : Unitary V) (hw : total w = 1)
    (hb : Block V w) :
    ∃ z : Spec, squareSum z = squareSum w ∧
      floor3 (squareSum w) ≤ cubeSum w + cubeSum z := by
  have hp := orbit_positive hb
  obtain ⟨U,z,hu,_,he⟩ := decompose (rev_herm hp.1)
  have h1 : (orbit V w).trace = 1 := by rw [orbit_trace hv, hw,Complex.ofReal_one]
  have h := W333 hp h1
  refine ⟨z, ?_, ?_⟩
  · rw [← orbit_tr2 hu, ← he,rev_purity,orbit_tr2 hv]
  · rw [he,orbit_tr2 hv,orbit_tr3 hv,orbit_tr3 hu] at h
    exact h

theorem exclude_sample (V : Frame) (hv : Unitary V) : ¬ Block V TailSix.sampleW := by
  intro hb
  exact sample_excluded (spectral_cubic hv TailSix.sample_laws.2.1 hb)

def passesCubic (w : Spec) : Prop :=
  floor3 (squareSum w) ≤ cubeSum w + Real.sqrt (squareSum w) * squareSum w

theorem cubic_filter {V : Frame} {w : Spec} (hv : Unitary V) (hw : total w = 1)
    (hb : Block V w) : passesCubic w := by
  obtain ⟨_,he,h⟩ := spectral_cubic hv hw hb
  exact necessary he h

theorem remaining_face :
    OnFace TailSix.FaceSix ↔
      ∀ (V : Frame) (w : Spec), Unitary V → Monotone w → total w = 1 → Block V w →
        passesCubic w → w 2 < 0 → 2*(-w 0)*(-w 1) < -w 2 →
        TailSix.score3 (-w 0) (-w 1) (-w 2) ≤ 1 := by
  rw [TailSix.face_gate]
  exact ⟨fun h V w hv ho hw hb _ => h V w hv ho hw hb,
    fun h V w hv ho hw hb => h V w hv ho hw hb (cubic_filter hv hw hb)⟩

#print axioms spectral_cubic
#print axioms exclude_sample
#print axioms remaining_face
end Qutrit.Wick
