import EffectCore
import Mathlib.Tactic.Module

/-! A single pair of row costs works in the ordinary and transposed tests.
The local Schmidt projections may be zero. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius Real ComplexConjugate
namespace Qutrit.U126
open Qutrit.U117
variable {I : Type} [Fintype I] [DecidableEq I]

def rowCost (b p q : ℝ) (P Q : SqM I) :=
  e b p q • (1 : SqM I) + A b p • Q + B b p q • P

def off (b : ℝ) (x y : I → ℂ) (R : SqM I) := c b • dy x y + t b • R

omit [Fintype I] in
theorem row_pos {b p q : ℝ} (h : Range b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1)
    {P Q : SqM I} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (rowCost b p q P Q).PosSemidef :=
  ((PosSemidef.one.smul (h.e_pos hp hq).le).add (hQ.smul (h.A_nn hp))).add
    (hP.smul (h.B_nn hp (by linarith) (by linarith)))

omit [DecidableEq I] in
theorem eval_dir {x : I → ℂ} {p : ℝ} {P : SqM I} (he : mark x = p • P) (u : I → ℂ) :
    ‖star u ⬝ᵥ x‖^2 = p*energy P u := by
  rw [star_dotProduct u x,norm_star,← mark_energy,he,energy_scale]

omit [Fintype I] in
theorem forward_cost {b p q : ℝ} {P Q : SqM I} {x : I → ℂ}
    (he : mark x = p • P) :
    rowCost b p q P Q - (e b p q • complement x + (p*pay b p q) • P) =
      A b p • Q := by
  rw [rowCost,complement,he,B]
  module

omit [Fintype I] in
theorem reverse_cost {b p q : ℝ} {P Q : SqM I} {y : I → ℂ}
    (he : mark y = q • Q) :
    rowCost b p q P Q - (e b p q • complement y + F b p q • Q) = B b p q • P := by
  rw [rowCost,complement,he,F]
  module

theorem effect_edge {b p q : ℝ} (h : Range b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p+q ≤ 1) {x y : I → ℂ} {P Q R : SqM I}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hex : mark x = p • P) (hey : mark y = q • Q)
    (hx : sqLen x = p) (hy : sqLen y = q)
    (hc : ∀ u v, ‖evalC R u v‖^2 ≤ energy (complement x) u*energy (complement y) v) :
    LocalPPT (rowCost b p q P Q) (off b x y R) (rowCost b q p Q P) := by
  have hx' := complement_pos (hx.trans_le (by linarith : p ≤ 1))
  have hy' := complement_pos (hy.trans_le (by linarith : q ≤ 1))
  have h1 := (h.e_pos hp hq).le
  have h2 := (h.e_pos hq hp).le
  have ht := (h.e_prod hp hq).ge
  have hpay (u v : ℝ) : 0 ≤ pay b u v :=
    div_nonneg (mul_nonneg h.c_pos.le (ell_pos ..).le) (ell_pos ..).le
  constructor
  · have hmain := two_terms hx' hy' hP hQ hc h1 h2
      (mul_nonneg hp (hpay p q)) (mul_nonneg hq (hpay q p)) ht (x:=x) (y:=y) (t:=c b)
      (fun u v => by
        rw [eval_dir hex,star_dotProduct y v,norm_star,eval_dir hey,← pay_prod b p q]
        exact le_of_eq (by ring))
    exact edge_increase hmain (by rw [forward_cost hex]; exact hQ.smul (h.A_nn hp))
      (by rw [forward_cost hey]; exact hP.smul (h.A_nn hq))
  · have hrev (u v : I → ℂ) :
        ‖evalC Rᴴ u v‖^2 ≤ energy (complement y) u * energy (complement x) v := by
      unfold evalC
      rw [adjoint_inner,conjTranspose_conjTranspose,star_dotProduct (R *ᵥ u) v,norm_star,
        mul_comm (energy _ _)]
      exact hc v u
    have hf : 0 ≤ F b p q := add_nonneg (h.A_nn hp) (mul_nonneg h1 hq)
    have hg : 0 ≤ F b q p := add_nonneg (h.A_nn hq) (mul_nonneg h2 hp)
    have hmain := two_terms hy' hx' hQ hP hrev h1 h2 hf hg ht (x:=y) (y:=x) (t:=c b)
      (fun u v => by
        rw [eval_dir hey,star_dotProduct x v,norm_star,eval_dir hex]
        have hmul := mul_le_mul_of_nonneg_right (h.F_prod hp hq hs)
          (mul_nonneg (energy_nonneg hQ u) (energy_nonneg hP v))
        linarith only [hmul])
    have he : (off b x y R)ᴴ = c b • dy y x + t b • Rᴴ := by
      simp only [off,conjTranspose_add,conjTranspose_smul,star_trivial,dy_adj]
    have hpos := edge_increase (C:=rowCost b p q P Q) (D:=rowCost b q p Q P) hmain
      (by rw [reverse_cost hey]; exact hP.smul (h.B_nn hp (by linarith) (by linarith)))
      (by rw [reverse_cost hex]; exact hQ.smul (h.B_nn hq (by linarith) (by linarith)))
    rwa [← he,conjTranspose_conjTranspose] at hpos

#print axioms effect_edge
end Qutrit.U126
