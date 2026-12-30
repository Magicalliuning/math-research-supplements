import SandwichEquality
import JointContact

/-! The intermediate separable matrix has positive expectations on all
nonzero vectors. Consequently its normalized product decomposition
gives a spanning family of zeros of the original witness. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
namespace Qutrit.Joint
open U117 Wick

def Full (A : Op) : Prop := ∀ z : Ket, z ≠ 0 → 0 < energy A z

theorem full_of_floor {V : Frame} (hv : Unitary V) {x : Spec} (hx : Antitone x)
    (hp : 0 < x 8) {s : ℝ} (hs : s < 1) {A : Op}
    (ha : (A-(1-s) • orbit V x).PosSemidef) : Full A := by
  intro z hz
  have hl : 0 < sqLen z := pow_pos (norm_pos_iff.mpr (fun e => hz (congrArg
    (fun t : EuclideanSpace ℂ Ix => t.ofLp) e))) _
  have he : x 8 * sqLen z ≤ energy (orbit V x) z := by
    rw [← overlap_sum hv,Finset.mul_sum,orbit_energy]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hx (Fin.le_last i))
      (Complex.normSq_nonneg _)
  have hh := energy_nonneg ha z
  rw [energy_sub,energy_scale] at hh
  exact (mul_pos (sub_pos.mpr hs) ((mul_pos hp hl).trans_le he)).trans_le (sub_nonneg.mp hh)

theorem full_trace {A : Op} (ha : Sep A) (hf : Full A) : 0 < tr A := by
  have hp := sep_psd ha
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp hp.trace_nonneg
  apply hr.lt_of_ne
  intro he
  have hz := hp.trace_eq_zero_iff.mp (Complex.ext he.symm hi.symm)
  have hh := hf 1 one_ne_zero
  simp [hz,energy] at hh

theorem normalized_sep {A : Op} (ha : Sep A) (ht : 0 < tr A) :
    Mixture ((tr A)⁻¹ • A) := by
  have hp := sep_psd ha
  have he : A.trace = (tr A : ℂ) := Complex.ext rfl
    (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  apply (sep_iff_mixture _).mp (Sep.scale (inv_pos.mpr ht).le ha)
  rw [trace_smul,he,Complex.real_smul,← Complex.ofReal_mul,inv_mul_cancel₀ ht.ne',
    Complex.ofReal_one]

def ZeroFrame (W A : Op) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (a b : Fin n → LocalVec), n ≤ 81 ∧
    (∀ i, 0 ≤ p i ∧ star (a i) ⬝ᵥ a i = 1 ∧ star (b i) ⬝ᵥ b i = 1) ∧
    (∑ i, p i) = 1 ∧ (tr A)⁻¹ • A = ∑ i, p i • outer (productVec (a i) (b i)) ∧
    (∀ i, 0 < p i → energy W (productVec (a i) (b i)) = 0) ∧
    ∀ z : Ket, z ≠ 0 → ∃ i, 0 < p i ∧ overlap (productVec (a i) (b i)) z ≠ 0

theorem pure_energy (W : Op) (z : Ket) :
    pairing W (outer z) = energy W z := U117.eval_mark W z

theorem zero_frame {W A : Op} (hw : BlockPositive W) (ha : Sep A) (hf : Full A)
    (he : tr (W*A) = 0) : ZeroFrame W A := by
  have ht := full_trace ha hf
  obtain ⟨n,p,a,b,hn,hp,h1,hA⟩ := normalized_sep ha ht
  let u (i : Fin n) := productVec (a i) (b i)
  have hnn (i : Fin n) : 0 ≤ p i * energy W (u i) :=
    mul_nonneg (hp i).1 (hw.2 (a i) (b i))
  refine ⟨n,p,a,b,hn,hp,h1,hA,?_,?_⟩
  · have hh := congrArg (pairing W) hA
    change pairing W A = 0 at he
    simp only [map_smul,map_sum,he,smul_eq_mul,mul_zero,pure_energy] at hh
    intro i hi
    have hl : p i * energy W (u i) ≤ 0 :=
      (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)).trans_eq hh.symm
    exact (mul_eq_zero.mp (hl.antisymm (hnn i))).resolve_left hi.ne'
  · intro z hz
    by_contra! h
    have hh := congrArg (fun R => pairing R (outer z)) hA
    have ht' : 0 < pairing ((tr A)⁻¹ • A) (outer z) := by
      rw [pure_energy,energy_scale]
      exact mul_pos (inv_pos.mpr ht) (hf z hz)
    apply ht'.ne'
    rw [hh,Schmidt.pairing_switch,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,smul_eq_mul,Schmidt.pairing_switch,pure_energy]
    change p i * energy (mark (u i)) z = 0
    rw [mark_energy]
    rcases (hp i).1.eq_or_lt with hi|hi
    · rw [← hi,zero_mul]
    · have he' : star (u i) ⬝ᵥ z = 0 := h i hi
      rw [he']; simp

#print axioms full_of_floor
#print axioms zero_frame
end Qutrit.Joint
