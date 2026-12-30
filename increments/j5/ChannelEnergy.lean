import FiberBound
import ChannelBounds
/-! Evaluate the partially transposed strong plane in the Schmidt basis
of the one prescribed test. No choice of a common Schmidt basis for
different test vectors is assumed. -/
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Real Matrix.Norms.Frobenius ComplexConjugate
namespace Qutrit.U711
open U117

def twoTest (p q : ℝ) (u v : LocalVec) : PlaneVec :=
  singleRow 0 (√p • u) + singleRow 1 (√q • v)

def readout (x : PlaneVec) (i : Fin 2) (u : LocalVec) : ℝ := ‖star u ⬝ᵥ fiber x i‖^2

theorem real_eval (x : PlaneVec) (i : Fin 2) (u : LocalVec) :
    energy (mark (singleRow i u)) x = readout x i u := by
  rw [mark_energy,Matrix.star_dotProduct,norm_star,single_ip,Matrix.star_dotProduct,
    norm_star,readout]

theorem cross_eval (G H x : PlaneVec) :
    energy (dy G H + dy H G) x ≤ 2 * ‖star G ⬝ᵥ x‖ * ‖star H ⬝ᵥ x‖ := by
  have he (u v : PlaneVec) : energy (dy u v) x ≤ ‖star u ⬝ᵥ x‖*‖star v ⬝ᵥ x‖ := by
    rw [energy,dy,vecMulVec_mulVec,dotProduct_smul,Matrix.star_dotProduct x u]
    change ((star (star u ⬝ᵥ x))*(star v ⬝ᵥ x)).re ≤ _
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_star])
  rw [energy_add]; linarith only [he G H,he H G]

theorem two_expansion {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (u v : LocalVec) :
    rev (mark (twoTest p q u v)) =
      p • mark (singleRow 0 u) + q • mark (singleRow 1 v) +
        (√p*√q) • (dy (singleRow 0 v) (singleRow 1 u) + dy (singleRow 1 u) (singleRow 0 v)) := by
  let e (i : Fin 2) := (Pi.single i 1 : Fin 2 → ℂ)
  have he (i : Fin 2) (w : LocalVec) : Zeta2.tensorCol (e i) w = singleRow i w := by
    funext j; simp [e,Zeta2.tensorCol,singleRow,Pi.single_apply]
  have hs (i : Fin 2) : star (e i) = e i := by
    funext j; simp [e,Pi.single_apply,apply_ite (starRingEnd ℂ)]
  have hh := Zeta2.schmidt_expansion (e 0) (e 1) u v (√p) (√q)
  simp only [he,hs,Real.sq_sqrt hp,Real.sq_sqrt hq] at hh
  exact hh

theorem switch_form (z x : PlaneVec) :
    energy (rev (mark x)) z = energy (rev (mark z)) x := by
  change (star z ⬝ᵥ (Zeta2.rowPT (mark x) *ᵥ z)).re = (star x ⬝ᵥ (Zeta2.rowPT (mark z) *ᵥ x)).re
  rw [← Zeta2.trace_form,← Zeta2.trace_form,Zeta2.pt_pair,trace_mul_comm]; rfl

theorem single_sum {u v : LocalVec} (hu : Pair u v) (x : PlaneVec) (i : Fin 2) :
    readout x i u + readout x i v ≤ sqLen (fiber x i) := hu.bessel _

theorem single_test {u v : LocalVec} (hu : Pair u v) {p q l m : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : q ≤ m) (hl : m ≤ l) (hd : p*q ≤ l*m)
    (x : PlaneVec) :
    energy (rev (mark x)) (twoTest p q u v) ≤
      (p-l)*readout x 0 u + l*sqLen (fiber x 0) + m*sqLen (fiber x 1) := by
  rw [switch_form,two_expansion hp hq,energy_add,energy_add,energy_scale,energy_scale,
    energy_scale,real_eval,real_eval]
  have hh : (√p*√q)^2 ≤ l*m := by rw [mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq];exact hd
  have ha := mul_le_mul_of_nonneg_left (cross_eval (singleRow 0 v) (singleRow 1 u) x)
    (show 0 ≤ √p*√q by positivity)
  have hb := positive_two ((hq.trans hm).trans hl) (hq.trans hm) hh
    ‖star (singleRow 0 v) ⬝ᵥ x‖ ‖star (singleRow 1 u) ⬝ᵥ x‖
  have he (i : Fin 2) (w : LocalVec) :
      ‖star (singleRow i w) ⬝ᵥ x‖^2 = readout x i w := by rw [← mark_energy,real_eval]
  rw [he,he] at hb
  linarith only [ha,hb,mul_le_mul_of_nonneg_left (single_sum hu x 0) ((hq.trans hm).trans hl),
    mul_le_mul_of_nonneg_left (single_sum hu x 1) (hq.trans hm),
    mul_le_mul_of_nonneg_right hm (show 0 ≤ readout x 1 v from sq_nonneg _)]

theorem strong_price {x y : PlaneVec} (h : Pair x y) {A B : ℝ} (hb : 0 ≤ B) (ha : B ≤ A)
    {u v : LocalVec} (hu : Pair u v) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : q ≤ p) (hs : p+q = 1) :
    energy (rev (mark2 A B x y)) (twoTest p q u v) ≤
      A*p+B*envelope (clip x y) p q := by
  have hg := clip_range x y
  obtain ⟨l,m,hqm,hml,hlp,hd,he,heq⟩ := majorant hg.1 hg.2 hp hq hpq hs
  have h0 := single_test hu hp hq hqm hml hd x
  have h1 := single_test hu hp hq hqm hml hd y
  have h2 : A*readout x 0 u + B*readout y 0 u ≤ A := by
    have he' := h.row_bessel 0 u
    rw [hu.len.1,Matrix.star_dotProduct (fiber x 0),Matrix.star_dotProduct (fiber y 0),
      norm_star,norm_star] at he'
    unfold readout
    linarith only [mul_le_mul_of_nonneg_left he' (hb.trans ha),
      mul_le_mul_of_nonneg_right ha (sq_nonneg ‖star u ⬝ᵥ fiber y 0‖)]
  have h3 : (l-m)*(B*clip x y) ≤ (l-m)*concentrated x y A B := by
    rcases hg.1.eq_or_lt with ht|ht
    · rw [heq ht.symm,sub_self,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (clip_lower hb ha ht) (sub_nonneg.mpr hml)
  rw [mark2,map_add,map_smul,map_smul,energy_add,energy_scale,energy_scale,← he]
  unfold concentrated at h3
  have hs0 := (split_mass x).trans h.len.1
  have hs1 := (split_mass y).trans h.len.2
  linarith only [mul_le_mul_of_nonneg_left h0 (hb.trans ha),mul_le_mul_of_nonneg_left h1 hb,
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hlp),h3,
    congrArg (fun z => A*l*z) hs0,congrArg (fun z => B*l*z) hs1]

#print axioms single_test
#print axioms strong_price
end Qutrit.U711
