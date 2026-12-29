import Unscaled
import Feasibility
import OperatorDual

/-! Weak-row allocations for two columns. The two positive budgets are
constructed together in the metric I − min(1,r) zz†. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real ComplexConjugate
namespace Qutrit.U117
variable {I : Type} [Fintype I]

theorem zero_energy {T : SqM I} (ht : T.PosSemidef) {u : I → ℂ}
    (h : energy T u = 0) : T *ᵥ u = 0 := by
  apply (ht.dotProduct_mulVec_zero_iff u).mp
  exact Complex.ext h (Complex.nonneg_iff.mp (ht.dotProduct_mulVec_nonneg u)).2.symm

theorem split_orthogonal {T : SqM I} (ht : T.PosSemidef)
    (x y : I → ℂ) (hxy : star x ⬝ᵥ (T *ᵥ y) = 0) :
    ∃ B C : SqM I, B.PosSemidef ∧ C.PosSemidef ∧ B+C = T ∧
      B *ᵥ x = T *ᵥ x ∧ C *ᵥ y = T *ᵥ y := by
  by_cases hzero : energy T x = 0
  · exact ⟨0,T,PosSemidef.zero,ht,zero_add _,by rw [zero_energy ht hzero,zero_mulVec],rfl⟩
  obtain ⟨u,hu,he⟩ := mark_at ht x
  have hz : (T - mark u) *ᵥ x = 0 := by
    apply zero_energy hu
    rw [energy_sub,mark_energy,star_dotProduct u x,norm_star,he,sub_self]
  have hux : mark u *ᵥ x = T *ᵥ x := by
    rw [sub_mulVec] at hz
    exact (sub_eq_zero.mp hz).symm
  have hmy : mark u *ᵥ y = 0 := by
    have hop := congrArg (fun v => star v ⬝ᵥ y) hux
    rw [star_mulVec,star_mulVec,(show (mark u).IsHermitian from (posSemidef_vecMulVec_self_star u).1).eq,ht.1.eq,
      ← dotProduct_mulVec,← dotProduct_mulVec,mark_pair,hxy] at hop
    have hne : star x ⬝ᵥ u ≠ 0 := by intro h; rw [h,norm_zero,zero_pow (by decide)] at he; exact hzero he.symm
    have hy := (mul_eq_zero.mp hop).resolve_left hne
    rw [mark,vecMulVec_mulVec,hy]; simp
  exact ⟨mark u,T-mark u,posSemidef_vecMulVec_self_star _,hu,add_sub_cancel _ _,hux,
    by rw [sub_mulVec,hmy,sub_zero]⟩

variable [DecidableEq I]
def metric (r : ℝ) (z : I → ℂ) : SqM I := 1 - (min 1 r) • mark z

theorem metric_psd {r : ℝ} (hr : 0 ≤ r) {z : I → ℂ} (hz : sqLen z = 1) :
    (metric r z).PosSemidef := by
  have hpos : 0 ≤ min 1 r := le_min zero_le_one hr
  have hm : (mark z).PosSemidef := posSemidef_vecMulVec_self_star _
  refine psd_of_energy (isHermitian_one.sub (hm.1.smul (by rfl))) ?_
  intro x
  rw [metric,energy_sub,energy,one_mulVec,sqLen_dot,Complex.ofReal_re,energy_scale,mark_energy]
  have hh := dot_sq_le z x
  rw [hz,one_mul] at hh
  exact sub_nonneg.mpr ((mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)).trans hh)

def Fixed (T : SqM I) (u : I → ℂ) : Prop := T *ᵥ u = u

theorem split_metric {r : ℝ} (hr : 0 ≤ r) {z : I → ℂ} (hz : sqLen z = 1)
    (x y : I → ℂ) (hxy : star x ⬝ᵥ (metric r z *ᵥ y) = 0) :
    ∃ B C : SqM I, B.PosSemidef ∧ C.PosSemidef ∧ B+C = metric r z ∧
      Fixed ((min 1 r) • mark z+B) x ∧ Fixed ((min 1 r) • mark z+C) y := by
  obtain ⟨B,C,hb,hc,he,hx,hy⟩ := split_orthogonal (metric_psd hr hz) x y hxy
  refine ⟨B,C,hb,hc,he,?_,?_⟩
  · rw [Fixed,add_mulVec,hx,metric,sub_mulVec,one_mulVec,add_sub_cancel]
  · rw [Fixed,add_mulVec,hy,metric,sub_mulVec,one_mulVec,add_sub_cancel]
#print axioms split_metric
end Qutrit.U117

namespace Qutrit.U117
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]

def dy (u v : I → ℂ) : SqM I := vecMulVec u (star v)

omit [Fintype I] [DecidableEq I] in
theorem dy_adj (x y : I → ℂ) : (dy x y)ᴴ = dy y x := by
  ext i j
  simp [dy,vecMulVec_apply,mul_comm]

omit [DecidableEq I] in
theorem mark_fix {T : SqM I} (ht : T.PosSemidef) {u : I → ℂ}
    (h : Fixed T u) : (sqLen u • T - mark u).PosSemidef := by
  have hm : (mark u).IsHermitian := (posSemidef_vecMulVec_self_star u).1
  apply psd_of_energy ((ht.1.smul (by rfl)).sub hm)
  intro x
  rw [energy_sub, mark_energy, energy_scale]
  have hh := psd_cs ht x u
  unfold Fixed at h
  rw [h,star_dotProduct x u,norm_star] at hh
  have he : energy T u = sqLen u := by rw [energy,h,sqLen_dot,Complex.ofReal_re]
  rw [he,mul_comm (energy T x)] at hh
  exact sub_nonneg.mpr hh

omit [DecidableEq I] in
theorem from_pair (u v : I → ℂ) :
    (fromBlocks (mark u) (dy u v) (dy v u) (mark v)).PosSemidef := by
  let w := Sum.elim u v
  have he : fromBlocks (mark u) (dy u v) (dy v u) (mark v) = mark w := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [he]
  exact posSemidef_vecMulVec_self_star w

omit [Fintype I] [DecidableEq I] in
theorem mark_scale (t : ℝ) (v : I → ℂ) : mark (t • v) = t^2 • mark v := by
  ext i j
  simp [mark,vecMulVec_apply,Complex.real_smul]
  ring

omit [Fintype I] [DecidableEq I] in
theorem dy_scale (s t : ℝ) (u v : I → ℂ) :
    dy (s • u) (t • v) = (s*t) • dy u v := by
  ext i j
  simp [dy,vecMulVec_apply,Complex.real_smul]
  ring

end Qutrit.U117

namespace Qutrit.U117
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real
variable {I : Type} [Fintype I]

def LocalPPT (A X B : SqM I) : Prop :=
  (fromBlocks A X Xᴴ B).PosSemidef ∧ (fromBlocks A Xᴴ X B).PosSemidef

theorem weak_ordinary {A B : SqM I} {x z : I → ℂ} {r s t : ℝ}
    (ha : (A-s^2 • mark x).PosSemidef)
    (hb : (B-t^2 • mark z).PosSemidef) (he : s*t = r) :
    (fromBlocks A (r • dy x z) (r • dy x z)ᴴ B).PosSemidef := by
  have h := (embed_psd ha hb).add (from_pair (s • x) (t • z))
  rw [embed,fromBlocks_add,mark_scale,mark_scale,dy_scale,dy_scale,he,mul_comm t s,
    he,zero_add,zero_add,sub_add_cancel,sub_add_cancel] at h
  rwa [conjTranspose_smul,star_trivial,dy_adj]

theorem weak_transposed {A B : SqM I} {x z : I → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (ha : (A - (r * sqLen x) • mark z).PosSemidef)
    (hb : B.PosSemidef) (hfix : Fixed B x) :
    (fromBlocks A (√r • dy x z)ᴴ (√r • dy x z) B).PosSemidef := by
  by_cases hz : sqLen x = 0
  · have he : x = 0 := by
      have hn := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
      exact congrArg (fun p : EuclideanSpace ℂ I => p.ofLp) hn
    rw [hz,mul_zero,zero_smul,sub_zero] at ha
    simpa [he,dy,embed] using embed_psd ha hb
  have hp : 0 < sqLen x := (sqLen_nn _).lt_of_ne (Ne.symm hz)
  let s := √r * √(sqLen x)
  let t := (√(sqLen x))⁻¹
  have hs : s^2 = r * sqLen x := by
    unfold s; rw [mul_pow,Real.sq_sqrt hr,Real.sq_sqrt hp.le]
  have ht : (B - t^2 • mark x).PosSemidef := by
    have hh := (mark_fix hb hfix).smul (inv_pos.mpr hp).le
    rw [smul_sub,inv_smul_smul₀ hp.ne'] at hh
    rwa [show t^2 = (sqLen x)⁻¹ by unfold t; rw [inv_pow,Real.sq_sqrt hp.le]]
  have he : s*t = √r := by
    unfold s t
    rw [mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne',mul_one]
  have h := weak_ordinary (x:=z) (z:=x) (s:=s) (by rwa [hs] : (A-s^2 • mark z).PosSemidef) ht he
  simpa only [conjTranspose_smul,star_trivial,dy_adj] using h

theorem free_edge {B S : SqM I} {x z : I → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hb : B.PosSemidef) (hfix : Fixed B x) (hd : (B - r • mark z).PosSemidef)
    (hs : S.PosSemidef) (hc : (S-((r*sqLen x) • mark z-mark x)).PosSemidef) :
    LocalPPT (mark x + S) (√r • dy x z) B := by
  constructor
  · exact weak_ordinary (s:=1) (t:=√r)
      (by simpa using hs) (by rwa [Real.sq_sqrt hr]) (one_mul _)
  · exact weak_transposed hr (by convert hc using 1; abel) hb hfix

variable [DecidableEq I]
theorem mark_cap (x : I → ℂ) : (sqLen x • (1 : SqM I) - mark x).PosSemidef :=
  mark_fix PosSemidef.one (one_mulVec x)

theorem paid_edge {B : SqM I} {x z : I → ℂ} {r : ℝ} (hr : 1 ≤ r)
    (hz : sqLen z = 1) (hb : B.PosSemidef) (hd : (B-mark z).PosSemidef)
    (hdom : (sqLen x • B - mark x).PosSemidef) :
    LocalPPT (mark x + (r*sqLen x) • (1 : SqM I)) (√r • dy x z) B := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  constructor
  · apply weak_ordinary (s:=√r) (t:=1) _ _ (mul_one _)
    · rw [Real.sq_sqrt hr0,add_sub_right_comm]
      have h := (mark_cap x).smul hr0
      rw [smul_sub,smul_smul] at h
      rw [show mark x - r • mark x + (r*sqLen x) • (1 : SqM I) =
          mark x + ((r*sqLen x) • (1 : SqM I) - r • mark x) by abel]
      exact (posSemidef_vecMulVec_self_star x).add h
    · simpa using hd
  · have hcap : (1 - mark z).PosSemidef := by simpa [hz] using mark_cap z
    have ha : (mark x + (r*sqLen x) • (1 : SqM I) -
        (r*sqLen x) • mark z).PosSemidef := by
      rw [add_sub_assoc,← smul_sub]
      exact (posSemidef_vecMulVec_self_star x).add (hcap.smul (mul_nonneg hr0 (sqLen_nn _)))
    have hx0 := sqLen_nn x
    rcases hx0.eq_or_lt with hx|hx
    · have he : x = 0 := congrArg (fun p : EuclideanSpace ℂ I => p.ofLp)
        (norm_eq_zero.mp (sq_eq_zero_iff.mp hx.symm))
      exact weak_transposed hr0 ha hb (by simp [Fixed,he])
    have hbot : (B - (√(sqLen x))⁻¹ ^ 2 • mark x).PosSemidef := by
      rw [inv_pow,Real.sq_sqrt hx.le]
      have hh := hdom.smul (inv_pos.mpr hx).le
      rwa [smul_sub,inv_smul_smul₀ hx.ne'] at hh
    have he : (√r * √(sqLen x)) * (√(sqLen x))⁻¹ = √r := by
      rw [mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr hx).ne',mul_one]
    have hh := weak_ordinary (x:=z) (z:=x)
      (s:=√r*√(sqLen x)) (A:=mark x+(r*sqLen x) • (1 : SqM I))
      (by rwa [mul_pow,Real.sq_sqrt hr0,Real.sq_sqrt hx.le]) hbot he
    simpa only [conjTranspose_smul,star_trivial,dy_adj] using hh

#print axioms free_edge
#print axioms paid_edge
end Qutrit.U117
