import MatrixCross

/-! Quadratic control for the domination hypotheses in Li–Wang U117.
The functions below use the real Euclidean square on the underlying complex
vectors. All column counts are arbitrary finite types. -/
noncomputable section
open Matrix WithLp
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate Real
namespace Qutrit.U117
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def energy (T : SqM I) (x : I → ℂ) : ℝ := (star x ⬝ᵥ (T *ᵥ x)).re

theorem mark_energy (u x : I → ℂ) : energy (mark u) x = ‖star u ⬝ᵥ x‖^2 := by
  rw [energy,mark,vecMulVec_mulVec,dotProduct_smul]
  have he : star x ⬝ᵥ u = conj (star u ⬝ᵥ x) := star_dotProduct _ _
  rw [he]
  change ((conj (star u ⬝ᵥ x)) * (star u ⬝ᵥ x)).re = _
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem energy_add (A B : SqM I) (x : I → ℂ) :
    energy (A+B) x = energy A x + energy B x := by
  simp [energy,add_mulVec,dotProduct_add]

theorem energy_sub (A B : SqM I) (x : I → ℂ) :
    energy (A-B) x = energy A x - energy B x := by
  simp [energy,sub_mulVec,dotProduct_sub]

theorem energy_of_gram (P : Matrix I J ℂ) (x : I → ℂ) :
    energy (P * Pᴴ) x = sqLen (Pᴴ *ᵥ x) := by rw [energy,eval_gram,Complex.ofReal_re]

theorem energy_nonneg {A : SqM I} (ha : A.PosSemidef) (x : I → ℂ) : 0 ≤ energy A x :=
  (Complex.nonneg_iff.mp (ha.dotProduct_mulVec_nonneg x)).1

theorem energy_bound {A : SqM I} (ha : A.PosSemidef) (x : I → ℂ) :
    energy A x ≤ A.trace.re * sqLen x := by
  classical
  obtain ⟨C,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  let B := Cᴴ
  have he : A = B*Bᴴ := by rw [hc,star_eq_conjTranspose]; simp [B]
  rw [he,energy_of_gram,gram_trace,Complex.ofReal_re]
  simpa only [frobenius_norm_conjTranspose] using sqLen_mul Bᴴ x

theorem psd_of_energy {A : SqM I} (ha : A.IsHermitian) (h : ∀ x, 0 ≤ energy A x) :
    A.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg ha
  intro x
  apply Complex.nonneg_iff.mpr
  refine ⟨h x,?_⟩
  have he : star x ⬝ᵥ (A *ᵥ x) = star (star x ⬝ᵥ (A *ᵥ x)) := by
    conv_lhs => rw [Matrix.star_dotProduct, star_mulVec, ha.eq, ← dotProduct_mulVec]
  have h1 := congrArg Complex.im he
  simp at h1
  linarith

theorem mark_trace (u : I → ℂ) : (mark u).trace.re = sqLen u := by
  rw [mark,trace_vecMulVec,dotProduct_comm,sqLen_dot,Complex.ofReal_re]

structure Dom (P : Matrix I J ℂ) (V : Matrix I K ℂ) (u : I → ℂ) : Prop where
  sum : ‖P‖^2+‖V‖^2=1
  pos : (P*Pᴴ + V*Vᴴ - mark u).PosSemidef

theorem Dom.len {P : Matrix I J ℂ} {V : Matrix I K ℂ} {u : I → ℂ} (h : Dom P V u) :
    sqLen u ≤ 1 := by
  have ht := (Complex.nonneg_iff.mp h.pos.trace_nonneg).1
  rw [trace_sub,trace_add,gram_trace,gram_trace,Complex.sub_re,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_re,h.sum,mark_trace] at ht
  exact sub_nonneg.mp ht

theorem Dom.bounds {P : Matrix I J ℂ} {V : Matrix I K ℂ} {u : I → ℂ} (h : Dom P V u)
    (z : I → ℂ) :
    ‖star u ⬝ᵥ z‖^2 ≤ sqLen (Pᴴ *ᵥ z) + sqLen (Vᴴ *ᵥ z) ∧
    sqLen (Pᴴ *ᵥ z) + sqLen (Vᴴ *ᵥ z) ≤ ‖star u ⬝ᵥ z‖^2 + (1-sqLen u)*sqLen z := by
  have h0 := energy_nonneg h.pos z
  have h1 := energy_bound h.pos z
  rw [trace_sub,trace_add,gram_trace,gram_trace,Complex.sub_re,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_re,h.sum,mark_trace] at h1
  rw [energy_sub,energy_add,energy_of_gram,energy_of_gram,mark_energy] at h0 h1
  constructor <;> linarith

#print axioms Dom.bounds
end Qutrit.U117

namespace Qutrit.U117
open Matrix WithLp
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate Real
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem adjoint_inner (A : Matrix I J ℂ) (x : I → ℂ) (y : J → ℂ) :
    star x ⬝ᵥ (A *ᵥ y) = star (Aᴴ *ᵥ x) ⬝ᵥ y := by
  rw [star_mulVec,conjTranspose_conjTranspose,dotProduct_mulVec]

theorem energy_gram_pair (A : Matrix I J ℂ) (x y : I → ℂ) :
    star x ⬝ᵥ ((A * Aᴴ) *ᵥ y) = star (Aᴴ *ᵥ x) ⬝ᵥ (Aᴴ *ᵥ y) := by
  rw [← mulVec_mulVec,adjoint_inner]

theorem psd_cs {T : SqM I} (ht : T.PosSemidef) (x y : I → ℂ) :
    ‖star x ⬝ᵥ (T *ᵥ y)‖^2 ≤ energy T x * energy T y := by
  classical
  obtain ⟨C,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ht.nonneg
  have he : T = Cᴴ*(Cᴴ)ᴴ := by rw [hc,star_eq_conjTranspose,conjTranspose_conjTranspose]
  rw [he,energy_of_gram,energy_of_gram,energy_gram_pair]
  exact dot_sq_le _ _

theorem mark_pair (u x y : I → ℂ) :
    star x ⬝ᵥ (mark u *ᵥ y) = (star x ⬝ᵥ u) * (star u ⬝ᵥ y) := by
  rw [mark,vecMulVec_mulVec,dotProduct_smul]
  rfl

theorem Dom.residual {P : Matrix I J ℂ} {V : Matrix I K ℂ} {u : I → ℂ}
    (h : Dom P V u) (v : I → ℂ) (hv : sqLen v ≤ 1) :
    ‖star u ⬝ᵥ v‖ ≤ (1-sqLen u) + ‖star u ⬝ᵥ ((P*Pᴴ + V*Vᴴ) *ᵥ v)‖ := by
  classical
  let T := P*Pᴴ+V*Vᴴ
  have htr : T.trace.re = 1 := by
    unfold T
    rw [trace_add,gram_trace,gram_trace,
      Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,h.sum]
  let m := 1 - sqLen u
  have hm : 0 ≤ m := sub_nonneg.mpr h.len
  have hcc : (m • (1 : SqM I) - (T - mark u)).PosSemidef := by
    apply psd_of_energy ((isHermitian_one.smul (by rfl)).sub h.pos.1)
    intro x
    rw [energy_sub]
    have h1 : energy (m • (1 : SqM I)) x = m * sqLen x := by
      rw [energy,smul_mulVec,one_mulVec,dotProduct_smul,sqLen_dot,Complex.real_smul,
        ← Complex.ofReal_mul,Complex.ofReal_re]
    have he := energy_bound h.pos x
    change energy (T-mark u) x ≤ (T-mark u).trace.re * sqLen x at he
    rw [trace_sub,Complex.sub_re,htr,mark_trace] at he
    rw [h1]
    exact sub_nonneg.mpr he
  let L := m • (1 : SqM I) - (T - mark u)
  have he (x : I → ℂ) : energy L x = m * sqLen x - energy (T-mark u) x := by
    unfold L
    rw [energy_sub,energy,smul_mulVec,one_mulVec,dotProduct_smul,sqLen_dot,Complex.real_smul,
      ← Complex.ofReal_mul,Complex.ofReal_re]
  have h1 (x : I → ℂ) : energy L x ≤ m * sqLen x :=
    (he x).trans_le (sub_le_self _ (energy_nonneg h.pos x))
  have haux := psd_cs hcc u v
  have heq : star u ⬝ᵥ (L *ᵥ v) = star u ⬝ᵥ v - star u ⬝ᵥ (T *ᵥ v) := by
    unfold L
    rw [sub_mulVec,smul_mulVec,one_mulVec,sub_mulVec,dotProduct_sub,dotProduct_smul,
      dotProduct_sub,mark_pair,sqLen_dot,Complex.real_smul]
    simp only [m,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  change ‖star u ⬝ᵥ (L *ᵥ v)‖^2 ≤ energy L u * energy L v at haux
  rw [heq] at haux
  have hle : ‖star u ⬝ᵥ v - star u ⬝ᵥ (T *ᵥ v)‖ ≤ m := by
    apply le_of_sq_le_sq _ hm
    rw [sq m]
    exact haux.trans (mul_le_mul ((h1 u).trans (mul_le_of_le_one_right hm h.len))
      ((h1 v).trans (mul_le_of_le_one_right hm hv)) (energy_nonneg hcc _) hm)
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left hle _)

#print axioms Dom.residual
end Qutrit.U117
