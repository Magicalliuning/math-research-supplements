import Exposure
import Mathlib.Algebra.QuadraticDiscriminant

/-! Second-order product tests at an exposed zero. The proof averages
the perturbations of parameters t and −t before passing to zero. -/
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.Frobenius
namespace Qutrit.ZeroTest
open U117 U126

abbrev Bi (I J : Type) := Matrix (I × J) (I × J) ℂ
abbrev ProdKet (I J : Type) := I × J → ℂ
variable {I J : Type} [Fintype I] [Fintype J]

def ket (u : I → ℂ) (v : J → ℂ) : ProdKet I J := fun i => u i.1 * v i.2

def revA (W : Bi I J) : Bi I J := Matrix.of fun i j => W (j.1,i.2) (i.1,j.2)

def BlockPositive (W : Bi I J) : Prop :=
  W.IsHermitian ∧ ∀ a b, 0 ≤ energy W (ket a b)


theorem expansion_energy {W : Bi I J} (hw : W.IsHermitian) (u v : ProdKet I J) (z : ℂ) :
    energy W (z • u + v) =
      ‖z‖^2 * energy W u + energy W v + 2 * (conj z * evalC W u v).re := by
  have he : evalC W (z • u + v) (z • u + v) =
      (conj z * z) * evalC W u u + evalC W v v +
        (conj z * evalC W u v + conj (conj z * evalC W u v)) := by
    rw [map_mul,Complex.conj_conj,← eval_swap hw v u]
    simp only [evalC,star_add,star_smul,add_dotProduct,smul_dotProduct,
      mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul,Complex.star_def]
    ring
  rw [mul_comm (conj z) z,Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
  have h := congrArg Complex.re he
  simp only [Complex.add_re,Complex.re_ofReal_mul,Complex.conj_re] at h
  change (evalC W (z • u + v) (z • u + v)).re =
    ‖z‖^2 * (evalC W u u).re + (evalC W v v).re + _
  linarith only [h]

theorem expansion_real {W : Bi I J} (hw : W.IsHermitian) (u v : ProdKet I J) (t : ℝ) :
    energy W (t • u + v) =
      t^2 * energy W u + energy W v + 2*t * (evalC W u v).re := by
  have h := expansion_energy hw u v (t : ℂ)
  have he : (t : ℂ) • u = t • u := by funext i; simp [Complex.real_smul]
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.conj_ofReal,
    Complex.re_ofReal_mul,he] at h
  rw [h,mul_assoc (2:ℝ)]

theorem leading_term {W : Bi I J} (hw : W.IsHermitian) (p y z : ProdKet I J) (hp : energy W p = 0)
    (h : ∀ t : ℝ, 0 ≤ energy W (t • y + (t^2 • z+p))) :
    0 ≤ energy W y + 2*(evalC W z p).re := by
  let f : ℝ → ℝ := fun t => energy W y + 2*(evalC W z p).re + t^2 * energy W z
  have hf : Continuous f := by unfold f; fun_prop
  have hnn : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ f t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ha := h t
    have hb := h (-t)
    rw [neg_sq] at hb
    rw [expansion_real hw,expansion_real hw z p,hp] at ha hb
    have hpos : 0 < t := ht
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hpos)
    unfold f
    linarith only [ha,hb]
  have he : 0 ≤ f 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hf.continuousWithinAt hnn
  simpa [f] using he

omit [Fintype I] [Fintype J] in
theorem ket_expansion (a u : I → ℂ) (b v : J → ℂ) (t : ℝ) :
    ket (a+t • u) (b+t • v) =
      t • (ket u b + ket a v) + (t^2 • ket u v + ket a b) := by
  funext i
  simp [ket,Complex.real_smul]; ring

theorem second_order {W : Bi I J} (hw : BlockPositive W) {a : I → ℂ} {b : J → ℂ} (u : I → ℂ) (v : J → ℂ)
    (hz : energy W (ket a b) = 0) :
    0 ≤ energy W (ket u b + ket a v) + 2*(evalC W (ket u v) (ket a b)).re := by
  apply leading_term hw.1 _ _ _ hz
  intro t
  rw [← ket_expansion]
  exact hw.2 _ _

omit [Fintype I] [Fintype J] in
theorem ket_first (z : ℂ) (u : I → ℂ) (v : J → ℂ) : ket (z • u) v = z • ket u v := by
  funext i; simp [ket,mul_assoc]

omit [Fintype I] [Fintype J] in
theorem ket_second (z : ℂ) (u : I → ℂ) (v : J → ℂ) : ket u (z • v) = z • ket u v := by
  funext i; simp [ket,mul_left_comm]

theorem form_first (W : Bi I J) (z : ℂ) (x y : ProdKet I J) :
    evalC W (z • x) y = conj z * evalC W x y := by
  simp only [evalC,star_smul,smul_dotProduct,smul_eq_mul,Complex.star_def]

theorem form_second (W : Bi I J) (z : ℂ) (x y : ProdKet I J) :
    evalC W x (z • y) = z * evalC W x y := by
  simp only [evalC,mulVec_smul,dotProduct_smul,smul_eq_mul]

theorem scalar_cs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (D : ℂ)
    (h : ∀ z : ℂ, 0 ≤ ‖z‖^2*a + b + 2*(conj z * D).re) :
    ‖D‖^2 ≤ a*b := by
  by_cases hz : D = 0
  · simpa [hz] using mul_nonneg ha hb
  have ht (t : ℝ) : 0 ≤ (‖D‖^2*a)*(t*t) + (2*‖D‖^2)*t + b := by
    have hh := h ((t : ℂ)*D)
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,map_mul,
      Complex.conj_ofReal,mul_assoc (t : ℂ),mul_comm (conj D),Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul,Complex.ofReal_re] at hh
    linarith only [hh]
  have he := discrim_le_zero ht
  unfold discrim at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))
  linarith only [he]

#print axioms second_order
#print axioms scalar_cs
end Qutrit.ZeroTest
