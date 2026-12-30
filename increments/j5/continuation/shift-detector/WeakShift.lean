import WeakProjection
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! A quantitative extension of the compression step. A detector can
be compressed to a conditional form and shifted back into the test cone
by a finite multiple of the distinguished ray. No compactness of the
test-vector set is needed. -/
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Qutrit.WeakProjection
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {S : Set (Vec ι)} {X W Z C : Mat ι} {z : Vec ι}

theorem pay_add (X A B : Mat ι) : pay X (A+B) = pay X A + pay X B := by
  simp only [pay,Matrix.mul_add,trace_add,Complex.add_re]

theorem Test.scale (h : Test S W) {t : ℝ} (ht : 0 ≤ t) : Test S (t • W) := by
  refine ⟨h.1.smul (by rfl),?_⟩
  intro v hv
  rw [smul_mulVec,dotProduct_smul]
  simpa [Complex.real_smul] using mul_nonneg ht (h.2 v hv)

theorem Test.add (h : Test S W) (k : Test S Z) : Test S (W+Z) := by
  refine ⟨h.1.add k.1,?_⟩
  intro v hv
  rw [add_mulVec,dotProduct_add,Complex.add_re]
  exact add_nonneg (h.2 v hv) (k.2 v hv)

theorem test_psd (S : Set (Vec ι)) {A : Mat ι} (h : A.PosSemidef) : Test S A :=
  ⟨h.isHermitian,fun v _ => (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1⟩

theorem test_ray (S : Set (Vec ι)) (z : Vec ι) : Test S (ray z) :=
  test_psd S (posSemidef_vecMulVec_self_star z)

theorem ray_square (hz : star z ⬝ᵥ z = 1) : ray z * ray z = ray z := by
  rw [ray,vecMulVec_mul_vecMulVec,hz,one_smul]

theorem sandwiched (z : Vec ι) (hh : W.IsHermitian) :
    ray z * W * ray z = pay W (ray z) • ray z := by
  have he : star z ⬝ᵥ (W *ᵥ z) = star (star z ⬝ᵥ (W *ᵥ z)) := by
    conv_lhs => rw [Matrix.star_dotProduct,star_mulVec,hh.eq,← dotProduct_mulVec]
  have him := congrArg Complex.im he
  rw [Complex.star_def,Complex.conj_im] at him
  have hr : star z ⬝ᵥ (W *ᵥ z) = (pay W (ray z) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re,pay_ray]
    · rw [Complex.ofReal_im]; linarith
  rw [Matrix.mul_assoc, show W * ray z = vecMulVec (W *ᵥ z) (star z) from mul_vecMulVec _ _ _]
  conv_lhs => rw [ray,vecMulVec_mul_vecMulVec,hr,vecMulVec_smul]
  ext i j
  simp [ray,Complex.real_smul]

/-- Exact square completion, with an identity added before compression. -/
theorem shift_identity (hz : star z ⬝ᵥ z = 1) (hh : Z.IsHermitian) :
    perp z * (Z+1) * perp z +
      (pay (Z*Z) (ray z) - pay Z (ray z) + 1) • ray z =
      Z + (1-Z*ray z)ᴴ * (1-Z*ray z) := by
  have hzz : (Z * Z).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_mul,hh.eq]
  have h₁ := sandwiched z hh
  have h₂ := sandwiched z hzz
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,hh.eq,(ray_herm z).eq]
  simp only [perp,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,ray_square hz,h₁,add_smul,sub_smul,one_smul]
  rw [show ray z * Z * (Z * ray z) = pay (Z*Z) (ray z) • ray z by
    rw [← h₂,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]]
  abel

/-- When X annihilates the distinguished ray, a strictly negative
detector yields a conditional detector B and a finite shift l for which
B+lP is a genuine test. There is no sign assumption on l or trace B. -/
theorem shift_detector (hx : X.PosSemidef) (hz : star z ⬝ᵥ z = 1)
    (he : pay X (ray z) = 0) (hd : Detected S X) :
    ∃ (B : Mat ι) (l : ℝ), Cond S z B ∧ pay X B < 0 ∧ Test S (B + l • ray z) := by
  obtain ⟨Z,hZ,hneg⟩ := hd
  let a := (1+|pay X 1|) / (-pay X Z)
  have ha : 0 ≤ a := div_nonneg (add_nonneg zero_le_one (abs_nonneg _))
    (neg_nonneg.mpr hneg.le)
  have hmul : a * (-pay X Z) = 1+|pay X 1| := div_mul_cancel₀ _ (neg_pos.mpr hneg).ne'
  let A := a • Z
  have hA : Test S A := hZ.scale ha
  have h₁ : Test S 1 := test_psd S PosSemidef.one
  refine ⟨perp z * (A+1) * perp z, pay (A*A) (ray z) - pay A (ray z) + 1,
    (hA.add h₁).compress hz,?_,?_⟩
  · rw [pay_compress hx he,pay_add,show pay X A = a * pay X Z from pay_smul _ _ _]
    linarith only [hmul,le_abs_self (pay X 1)]
  · rw [shift_identity hz hA.1]
    exact hA.add (test_psd S (posSemidef_conjTranspose_mul_self _))

#print axioms sandwiched
#print axioms shift_identity
#print axioms shift_detector
end Qutrit.WeakProjection
