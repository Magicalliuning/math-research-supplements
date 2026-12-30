import EffectBudget
import StrongPair

/-! Centering the effect in U126. The estimate is stated for actual complex
forms and uses both PSD inequalities. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real ComplexConjugate
namespace Qutrit.U126
open Qutrit.U117

variable {I : Type} [Fintype I]

def evalC (T : SqM I) (x y : I → ℂ) := star x ⬝ᵥ (T *ᵥ y)

theorem eval_add (T S : SqM I) (x y : I → ℂ) :
    evalC (T+S) x y = evalC T x y + evalC S x y := by
  rw [evalC,add_mulVec,dotProduct_add]; rfl

theorem eval_sub (T S : SqM I) (x y : I → ℂ) :
    evalC (T-S) x y = evalC T x y - evalC S x y := by
  rw [evalC,sub_mulVec,dotProduct_sub]; rfl

theorem eval_smul (T : SqM I) (x y : I → ℂ) (r : ℝ) :
    evalC (r • T) x y = (r : ℂ) * evalC T x y := by
  rw [evalC,smul_mulVec,dotProduct_smul,Complex.real_smul]; rfl

theorem eval_swap {T : SqM I} (ht : T.IsHermitian) (x y : I → ℂ) :
    evalC T x y = conj (evalC T y x) := by
  unfold evalC
  rw [star_dotProduct x,star_mulVec,ht.eq,← dotProduct_mulVec]
  rfl

theorem split_cs {a b c d x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : x^2 ≤ a*b) (hy : y^2 ≤ c*d) :
    (x+y)^2 ≤ (a+c)*(b+d) := by
  have he : 2*x*y ≤ a*d+c*b := by
    apply le_of_sq_le_sq _ (by positivity)
    have hh := mul_le_mul hx hy (sq_nonneg _) (mul_nonneg ha hb)
    linarith only [hh,sq_nonneg (a*d-c*b)]
  linarith

theorem centered {Q P : SqM I} (hq : Q.PosSemidef) (hp : (P-Q).PosSemidef) (x y : I → ℂ) :
    ‖evalC (Q-(P-Q)) x y‖^2 ≤ energy P x * energy P y := by
  rw [eval_sub]
  have he := split_cs (energy_nonneg hq x) (energy_nonneg hq y)
    (energy_nonneg hp x) (energy_nonneg hp y) (psd_cs hq x y) (psd_cs hp x y)
  rw [energy_sub,energy_sub,add_sub_cancel,add_sub_cancel] at he
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans he

theorem edge_pos {A B X : SqM I} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : ∀ u v, ‖evalC X u v‖^2 ≤ energy A u * energy B v) :
    (fromBlocks A X Xᴴ B).PosSemidef := by
  classical
  apply psd_of_energy (IsHermitian.fromBlocks ha.1 (by simp) hb.1)
  intro z
  rw [edge_energy]
  let u := z ∘ Sum.inl
  let v := z ∘ Sum.inr
  have hs := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (evalC X u v)) 2
  rw [sq_abs] at hs
  have hn := amortize (energy_nonneg ha u) (energy_nonneg hb v) (hs.trans (h u v)) 1 1
  change 0 ≤ energy A u + energy B v + 2*(evalC X u v).re
  linarith

#print axioms centered
#print axioms edge_pos
end Qutrit.U126

namespace Qutrit.U126
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius Real ComplexConjugate
open Qutrit.U117
variable {I : Type} [Fintype I] [DecidableEq I]

def complement (y : I → ℂ) : SqM I := 1 - mark y

theorem complement_pos {y : I → ℂ} (hy : sqLen y ≤ 1) :
    (complement y).PosSemidef := by
  have hm : (mark y).PosSemidef := posSemidef_vecMulVec_self_star _
  refine psd_of_energy (isHermitian_one.sub hm.1) ?_
  intro x
  rw [complement,energy_sub,mark_energy,energy,one_mulVec,sqLen_dot,Complex.ofReal_re]
  exact sub_nonneg.mpr ((dot_sq_le y x).trans (mul_le_of_le_one_left (sqLen_nn _) hy))

omit [DecidableEq I] in
theorem two_terms {A B : SqM I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {P Q : SqM I} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    {R : SqM I} (hr : ∀ u v, ‖evalC R u v‖^2 ≤ energy A u*energy B v)
    {x y : I → ℂ} {d e α β s t : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hst : s^2 ≤ d*e)
    (htt : ∀ u v, t^2*‖star u ⬝ᵥ x‖^2*‖star y ⬝ᵥ v‖^2 ≤
      (α*energy P u)*(β*energy Q v)) :
    (fromBlocks (d • A+α • P) (t • dy x y+s • R)
      (t • dy x y+s • R)ᴴ (e • B+β • Q)).PosSemidef := by
  apply edge_pos ((hA.smul hd).add (hp.smul ha)) ((hB.smul he).add (hq.smul hb))
  intro u v
  have h1 : ‖evalC (s • R) u v‖^2 ≤ energy (d • A) u * energy (e • B) v := by
    rw [eval_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
      energy_scale,energy_scale]
    exact (mul_le_mul hst (hr u v) (sq_nonneg _) (mul_nonneg hd he)).trans_eq (by ring)
  have h2 : ‖evalC (t • dy x y) u v‖^2 ≤ energy (α • P) u * energy (β • Q) v := by
    have heq : evalC (dy x y) u v = (star u ⬝ᵥ x)*(star y ⬝ᵥ v) := by
      rw [evalC,dy,vecMulVec_mulVec,dotProduct_smul]
      rfl
    rw [eval_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
      heq,norm_mul,mul_pow,← mul_assoc,energy_scale,energy_scale]
    exact htt u v
  rw [eval_add,energy_add,energy_add]
  have h3 := split_cs (energy_nonneg (hA.smul hd) u) (energy_nonneg (hB.smul he) v)
    (energy_nonneg (hp.smul ha) u) (energy_nonneg (hq.smul hb) v) h1 h2
  rw [add_comm (evalC _ _ _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans h3

omit [DecidableEq I] in
theorem edge_increase {A B X C D : SqM I}
    (h : (fromBlocks A X Xᴴ B).PosSemidef)
    (hc : (C-A).PosSemidef) (hd : (D-B).PosSemidef) :
    (fromBlocks C X Xᴴ D).PosSemidef := by
  have hp := (embed_psd hc hd).add h
  rwa [embed,fromBlocks_add,sub_add_cancel,sub_add_cancel,zero_add,zero_add] at hp

#print axioms two_terms
end Qutrit.U126
