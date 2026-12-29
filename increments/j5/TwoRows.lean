import LowerAngle
/-! Passage from the two input columns to the row estimates of
Li–Wang U117 (3)–(4). No assumption of independent columns is needed. -/
noncomputable section
open Matrix WithLp
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius ComplexConjugate Real
namespace Qutrit.U117
variable {I : Type} [Fintype I]

abbrev Twin (I : Type) := Matrix I (Fin 2) ℂ
def p (F : Twin I) : ℝ := sqLen (F.col 0)
def a (F : Twin I) : ℝ := sqLen (F.col 1)
def pair (F : Twin I) : ℂ := star (F.col 0) ⬝ᵥ F.col 1

theorem diagGram (F : Twin I) (i : Fin 2) :
    (Fᴴ * F) i i = (sqLen (F.col i) : ℂ) := sqLen_dot _

theorem gram2 (F : Twin I) :
    Fᴴ * F = !![(p F : ℂ),pair F; conj (pair F),(a F : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact diagGram F 0
  · rfl
  · exact star_dotProduct (F.col 1) (F.col 0)
  · exact diagGram F 1

theorem twin_norm (F : Twin I) : ‖F‖^2 = p F + a F := by
  have he := gram_trace F
  rw [trace_mul_comm,gram2,Matrix.trace_fin_two] at he
  exact Complex.ofReal_injective (by rw [Complex.ofReal_add]; exact he.symm)

theorem twin_cross (F G : Twin I) :
    ‖F*Gᴴ‖^2 = p F*p G + a F*a G +
      2*((pair F).re*(pair G).re+(pair F).im*(pair G).im) := by
  have he := gram_trace (F*Gᴴ)
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc,Matrix.mul_assoc (Fᴴ*F),gram2 F,gram2 G] at he
  have hh := congrArg Complex.re he
  simp only [Complex.ofReal_re] at hh
  simp [Matrix.trace_fin_two] at hh
  linarith

def perturbGram (F G : Twin I) (r : ℝ) : SqM (Fin 2) :=
  Fᴴ*F + Gᴴ*G + !![0,0;0,(r : ℂ)]

theorem perturb_norm (F G : Twin I) (r : ℝ) :
    ‖perturbGram F G r‖^2 =
    (p F+p G)^2+(a F+a G+r)^2+
      2*(((pair F).re+(pair G).re)^2+((pair F).im+(pair G).im)^2) := by
  rw [perturbGram,gram2,gram2,fsum]
  simp [Fin.sum_univ_succ,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem basic_budget {F G : Twin I} {r : ℝ}
    (hh : ‖perturbGram F G r‖^2 ≤ 4) :
    a F+a G+r ≤ 2 ∧ ‖F*Gᴴ‖^2 ≤ D (a F) (a G) r ∧
      ∃ U : ℝ, U^2 = 4-(a F+a G+r)^2 ∧ ‖F‖^2 ≤ U+a F ∧ ‖G‖^2 ≤ U+a G := by
  rw [perturb_norm] at hh
  have he : (p F+p G)^2 ≤ 4-(a F+a G+r)^2 := by
    linarith [sq_nonneg ((pair F).re+(pair G).re),sq_nonneg ((pair F).im+(pair G).im)]
  have hp : 0 ≤ p F := sqLen_nn _
  have hq : 0 ≤ p G := sqLen_nn _
  have hc := Real.le_sqrt_of_sq_le he
  refine ⟨by nlinarith [sq_nonneg (p F+p G)], ?_, _, Real.sq_sqrt ((sq_nonneg _).trans he), ?_, ?_⟩
  · rw [twin_cross]
    exact frobenius_bound hh
  · rw [twin_norm]; linarith
  · rw [twin_norm]; linarith

#print axioms basic_budget
end Qutrit.U117

namespace Qutrit.U117
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem twin_payment (F G : Twin I) {r : ℝ} (hr : 0 < r)
    (ha : 0 < a G) (hab : a G ≤ a F)
    (hh : ‖perturbGram F G r‖^2 ≤ 4)
    {P₀ P₁ : Matrix I J ℂ} {V₀ V₁ : Matrix I K ℂ} {u v : I → ℂ}
    (h0 : Dom P₀ V₀ u) (h1 : Dom P₁ V₁ v)
    {z : I → ℂ} (hz : sqLen z = 1) :
    ((F*Gᴴ)*(P₀*P₁ᴴ+V₁*V₀ᴴ)ᴴ).trace.re^2 ≤
    (1-r*a F*‖star z ⬝ᵥ u‖^2 + sqLen (Fᴴ *ᵥ u)) *
    (1-r*a G*‖star z ⬝ᵥ v‖^2 + sqLen (Gᴴ *ᵥ v)) := by
  obtain ⟨hs,hX,U,hU,hF,hG⟩ := basic_budget hh
  exact joint_payment h0 h1 F G hz (ha.trans_le hab) ha hr hab hs hU hF hG hX

#print axioms twin_payment
end Qutrit.U117

namespace Qutrit.U117
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def charge (F : Twin I) (r : ℝ) (u z : I → ℂ) : ℝ :=
  1-r*a F*‖star z ⬝ᵥ u‖^2 + sqLen (Fᴴ *ᵥ u)

theorem charge_nn (F : Twin I) {r : ℝ} (hr : 0 ≤ r) (hs : a F+r ≤ 2)
    {z u : I → ℂ} (hz : sqLen z = 1) (hu : sqLen u ≤ 1) : 0 ≤ charge F r u z := by
  have ha : 0 ≤ a F := sqLen_nn _
  have hm : r*a F ≤ 1 := by nlinarith [sq_nonneg (a F - r)]
  have hv : ‖star z ⬝ᵥ u‖^2 ≤ 1 :=
    (dot_sq_le z u).trans (by rw [hz,one_mul]; exact hu)
  exact add_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_right (mul_nonneg hr ha) hv).trans hm))
    (sqLen_nn _)

theorem amortize {p q x : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : x^2 ≤ p*q)
    (s t : ℝ) : 0 ≤ s^2*p + t^2*q + 2*s*t*x := by
  have h1 : 0 ≤ s^2*p + t^2*q :=
    add_nonneg (mul_nonneg (sq_nonneg _) hp) (mul_nonneg (sq_nonneg _) hq)
  have he : -(2*s*t*x) ≤ s^2*p+t^2*q := by
    apply le_of_sq_le_sq _ h1
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (2*s*t)),sq_nonneg (s^2*p-t^2*q)]
  linarith

theorem twin_nonnegative (F G : Twin I) {r : ℝ} (hr : 0 < r)
    (ha : 0 < a G) (hab : a G ≤ a F)
    (hh : ‖perturbGram F G r‖^2 ≤ 4)
    {P₀ P₁ : Matrix I J ℂ} {V₀ V₁ : Matrix I K ℂ} {u v : I → ℂ}
    (h0 : Dom P₀ V₀ u) (h1 : Dom P₁ V₁ v)
    {z : I → ℂ} (hz : sqLen z = 1) (s t : ℝ) :
    0 ≤ s^2*charge F r u z + t^2*charge G r v z +
      2*s*t*((F*Gᴴ)*(P₀*P₁ᴴ+V₁*V₀ᴴ)ᴴ).trace.re := by
  have hsum := (basic_budget hh).1
  exact amortize (charge_nn F hr.le (by linarith) hz h0.len)
    (charge_nn G hr.le (by linarith) hz h1.len) (twin_payment F G hr ha hab hh h0 h1 hz) s t

#print axioms twin_nonnegative
end Qutrit.U117
