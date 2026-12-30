import Mixture

/-! Apply Hildebrand to the reflected spectrum. The result bounds the
partial transpose in every orientation, including spectra of indefinite
operators. All uses below are for a block-positive witness and its own
partial transpose. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace Qutrit.Cubic
open Qutrit.Wick

def reflected (w : Spec) (r : ℝ) : Spec := fun i => r - w i

theorem reflected_orbit {V : Frame} (hv : Unitary V) (w : Spec) (r : ℝ) :
    orbit V (reflected w r) = r • (1 : Op) - orbit V w := by
  rw [expansion,expansion]
  simp only [reflected,sub_smul,Finset.sum_sub_distrib,← Finset.smul_sum,full_frame hv]

theorem reflected_rev {V : Frame} (hv : Unitary V) (w : Spec) (r : ℝ) :
    revA (orbit V (reflected w r)) = r • (1 : Op) - revA (orbit V w) := by
  rw [reflected_orbit hv]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [revA,Matrix.one_apply,eq_comm (a:=k) (b:=i)]

theorem cap_iff {w : Spec} (ho : Monotone w) {r : ℝ} (hr : w 8 ≤ r) :
    Feasible (reflected w r) ↔
      ∀ V : Frame, Unitary V → (r • (1 : Op) - revA (orbit V w)).PosSemidef := by
  have ha : Antitone (reflected w r) := fun _ _ h => sub_le_sub_left (ho h) _
  have hpos : ∀ i, 0 ≤ reflected w r i :=
    fun i => sub_nonneg.mpr ((ho (Fin.le_last i)).trans hr)
  rw [← hildebrand_iff ha hpos]
  exact ⟨fun h V hv => (reflected_rev hv w r) ▸ h V hv,
    fun h V hv => by rw [reflected_rev hv]; exact h V hv⟩

theorem eigen_cap {V U : Frame} {w z : Spec} (hv : Unitary V) (hu : Unitary U)
    (he : revA (orbit V w) = orbit U z) {r : ℝ} (hf : Feasible (reflected w r))
    (i : Fin 9) : z i ≤ r := by
  have hp := sufficient_tests hf V hv
  rw [reflected_rev hv,he,← reflected_orbit hu] at hp
  have hd := hp.conjTranspose_mul_mul_same U
  rw [orbit,← Matrix.mul_assoc,← Matrix.mul_assoc, hu.1,Matrix.one_mul,
    Matrix.mul_assoc,hu.1,Matrix.mul_one] at hd
  have hi := posSemidef_diagonal_iff.mp hd i
  apply sub_nonneg.mp
  change 0 ≤ reflected z r i
  exact_mod_cast hi

theorem partner {V : Frame} {w : Spec} (hv : Unitary V) (hw : total w = 1)
    (hb : Block V w) :
    ∃ z : Spec, Monotone z ∧ total z = 1 ∧ squareSum z = squareSum w ∧
      floor3 (squareSum w) ≤ cubeSum w + cubeSum z ∧
      ∀ r : ℝ, Feasible (reflected w r) → z 8 ≤ r := by
  have hp := orbit_positive hb
  obtain ⟨U,z,hu,ho,he⟩ := decompose (rev_herm hp.1)
  have h1 : (orbit V w).trace = 1 := by rw [orbit_trace hv,hw,Complex.ofReal_one]
  have h := W333 hp h1
  refine ⟨z,ho,?_,?_,?_,fun _ hf => eigen_cap hv hu he hf 8⟩
  · have he' : (revA (orbit V w)).trace = (orbit V w).trace := rfl
    rw [he,h1,orbit_trace hu] at he'
    exact_mod_cast he'
  · rw [← orbit_tr2 hu,← he,rev_purity,orbit_tr2 hv]
  · rw [he,orbit_tr2 hv,orbit_tr3 hv,orbit_tr3 hu] at h
    exact h

#print axioms cap_iff
#print axioms eigen_cap
#print axioms partner
end Qutrit.Cubic
