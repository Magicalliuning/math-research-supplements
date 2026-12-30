import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! A weak projection inequality suffices at a detected positive matrix.

The cone may be given by any family of test vectors S in any finite
complex dimension. In the two-qutrit application S consists of products,
X is the partial transpose of the state, and W is the partial transpose
of a contact witness. The test is required on ALL conditional forms at
one unit vector. The same X and the same vector are used throughout. -/
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Qutrit.WeakProjection
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℂ
abbrev Vec (ι : Type*) := ι → ℂ

def pay (X A : Mat ι) : ℝ := (X * A).trace.re
def ray (z : Vec ι) : Mat ι := vecMulVec z (star z)
def perp (z : Vec ι) : Mat ι := 1 - ray z

def Test (S : Set (Vec ι)) (W : Mat ι) : Prop :=
  W.IsHermitian ∧ ∀ v ∈ S, 0 ≤ (star v ⬝ᵥ (W *ᵥ v)).re

def Cond (S : Set (Vec ι)) (z : Vec ι) (C : Mat ι) : Prop :=
  C.IsHermitian ∧ C *ᵥ z = 0 ∧ ∀ v ∈ S, star v ⬝ᵥ z = 0 →
    0 ≤ (star v ⬝ᵥ (C *ᵥ v)).re

def Weak (S : Set (Vec ι)) (z : Vec ι) (X : Mat ι) (r : ℝ) : Prop :=
  ∀ C : Mat ι, Cond S z C → C.trace.re = 1 → 0 ≤ pay X (ray z) + r * pay X C

def Detected (S : Set (Vec ι)) (X : Mat ι) : Prop :=
  ∃ Z, Test S Z ∧ pay X Z < 0

variable {S : Set (Vec ι)} {X W Z C : Mat ι} {z : Vec ι} {μ r : ℝ}

theorem ray_herm (z : Vec ι) : (ray z).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp [ray, vecMulVec_apply, mul_comm]

theorem perp_herm (z : Vec ι) : (perp z).IsHermitian :=
  isHermitian_one.sub (ray_herm z)

theorem ray_unit (hz : star z ⬝ᵥ z = 1) : ray z *ᵥ z = z := by
  rw [ray, vecMulVec_mulVec, hz]; simp

theorem ray_kill {v : Vec ι} (h : star v ⬝ᵥ z = 0) : ray z *ᵥ v = 0 := by
  have he : star z ⬝ᵥ v = 0 := by rw [Matrix.star_dotProduct, h, star_zero]
  rw [ray, vecMulVec_mulVec, he]; simp

theorem pay_ray (X : Mat ι) (z : Vec ι) :
    pay X (ray z) = (star z ⬝ᵥ (X *ᵥ z)).re := by
  rw [pay, ray, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

theorem pay_smul (X A : Mat ι) (c : ℝ) : pay X (c • A) = c * pay X A := by
  simp [pay, Matrix.mul_smul, trace_smul, Complex.real_smul]

theorem trace_re_smul (A : Mat ι) (c : ℝ) : (c • A).trace.re = c * A.trace.re := by
  simp [trace_smul, Complex.real_smul]

theorem Cond.scale (h : Cond S z C) (c : ℝ) (hc : 0 ≤ c) : Cond S z (c • C) := by
  refine ⟨h.1.smul (by rfl), by rw [smul_mulVec, h.2.1, smul_zero], ?_⟩
  intro v hv ho
  rw [smul_mulVec, dotProduct_smul]
  simpa [Complex.real_smul] using mul_nonneg hc (h.2.2 v hv ho)

theorem Cond.plus {A B : Mat ι} (ha : Cond S z A) (hb : Cond S z B) :
    Cond S z (A + B) := by
  refine ⟨ha.1.add hb.1, by rw [add_mulVec, ha.2.1, hb.2.1, add_zero], ?_⟩
  intro v hv ho
  rw [add_mulVec, dotProduct_add, Complex.add_re]
  exact add_nonneg (ha.2.2 v hv ho) (hb.2.2 v hv ho)

theorem Test.subtract_ray (h : Test S W) (hz : star z ⬝ᵥ z = 1)
    (he : W *ᵥ z = (μ : ℂ) • z) : Cond S z (W - μ • ray z) := by
  refine ⟨h.1.sub ((ray_herm z).smul (by rfl)), ?_, ?_⟩
  · rw [sub_mulVec, he, smul_mulVec, ray_unit hz]
    exact sub_eq_zero.mpr (by ext i; simp [Complex.real_smul])
  · intro v hv ho
    rw [sub_mulVec, smul_mulVec, ray_kill ho, smul_zero, sub_zero]
    exact h.2 v hv

theorem Test.compress (h : Test S Z) (hz : star z ⬝ᵥ z = 1) :
    Cond S z (perp z * Z * perp z) := by
  have hq := perp_herm z
  refine ⟨?_, ?_, ?_⟩
  · unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, hq.eq, h.1.eq, Matrix.mul_assoc]
  · have hn : perp z *ᵥ z = 0 := by
      rw [perp, sub_mulVec, one_mulVec, ray_unit hz, sub_self]
    rw [← mulVec_mulVec, hn, mulVec_zero]
  · intro v hv ho
    have hfix : perp z *ᵥ v = v := by
      rw [perp, sub_mulVec, one_mulVec, ray_kill ho, sub_zero]
    have hleft : star v ᵥ* perp z = star v := by
      simpa only [star_mulVec, hq.eq] using congrArg star hfix
    rw [← mulVec_mulVec, hfix, ← mulVec_mulVec, dotProduct_mulVec, hleft]
    exact h.2 v hv

theorem pay_compress (hx : X.PosSemidef) (he : pay X (ray z) = 0) (Z : Mat ι) :
    pay X (perp z * Z * perp z) = pay X Z := by
  rw [pay_ray] at he
  have him := (Complex.nonneg_iff.mp (hx.dotProduct_mulVec_nonneg z)).2
  have hk := (hx.dotProduct_mulVec_zero_iff z).mp (Complex.ext he him.symm)
  have hq : X * perp z = X := by
    rw [perp, Matrix.mul_sub, Matrix.mul_one, ray, mul_vecMulVec, hk]
    simp
  have hq' : perp z * X = X := by
    simpa only [conjTranspose_mul, hx.isHermitian.eq, (perp_herm z).eq]
      using congrArg Matrix.conjTranspose hq
  rw [pay, pay, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hq,
    trace_mul_comm, ← Matrix.mul_assoc, hq']

theorem Weak.homogeneous (h : Weak S z X r) (hc : Cond S z C) (ht : 0 < C.trace.re) :
    0 ≤ C.trace.re * pay X (ray z) + r * pay X C := by
  have ht' : (C.trace.re⁻¹ • C).trace.re = 1 := by
    rw [trace_re_smul, inv_mul_cancel₀ ht.ne']
  have hy := h _ (hc.scale _ (inv_pos.mpr ht).le) ht'
  rw [pay_smul] at hy
  have hx := mul_nonneg ht.le hy
  rw [mul_add, mul_left_comm _ r, ← mul_assoc C.trace.re, mul_inv_cancel₀ ht.ne', one_mul] at hx
  exact hx

/-- At a zero direction, compress the detector, then add a conditional
zero-price anchor to fix the trace. No sign of the detector's trace, or
of its compressed trace, is assumed. -/
theorem kernel_contradiction (hx : X.PosSemidef) (hz : star z ⬝ᵥ z = 1)
    (he : pay X (ray z) = 0) (hd : Detected S X)
    (hc : Cond S z C) (ht : 0 < C.trace.re) (hc0 : pay X C = 0)
    (hr : 0 < r) (hw : Weak S z X r) : False := by
  obtain ⟨Z,hZ,hneg⟩ := hd
  let B := perp z * Z * perp z
  let a := (1 + |B.trace.re|) / C.trace.re
  have ha : 0 ≤ a := div_nonneg (add_nonneg zero_le_one (abs_nonneg _)) ht.le
  have htr : 0 < (B + a • C).trace.re := by
    rw [trace_add, Complex.add_re, trace_re_smul, show a = (1 + |B.trace.re|) / C.trace.re from rfl,
      div_mul_cancel₀ _ ht.ne']
    linarith [neg_le_abs B.trace.re]
  have hy := hw.homogeneous ((hZ.compress hz).plus (hc.scale a ha)) htr
  have heq : pay X (B + a • C) = pay X Z := by
    rw [show pay X (B + a • C) = pay X B + pay X (a • C) by
      simp only [pay, Matrix.mul_add, trace_add, Complex.add_re],
      pay_smul, hc0, mul_zero, add_zero]
    exact pay_compress hx he Z
  rw [heq, he, mul_zero, zero_add] at hy
  exact (mul_neg_of_pos_of_neg hr hneg).not_ge hy

/-- A single normalized conditional form makes the price strictly
negative for *all* slopes above the critical one. If the pure price
vanishes, the same form works for every positive slope. -/
theorem simultaneous_obstruction (hx : X.PosSemidef) (hd : Detected S X)
    (hz : star z ⬝ᵥ z = 1) (hW : Test S W) (ht : W.trace.re = 1)
    (he : W *ᵥ z = (μ : ℂ) • z) (hμ : μ < 1) (hn : pay X W ≤ 0) :
    ∃ C : Mat ι, Cond S z C ∧ C.trace.re = 1 ∧
      ∀ r : ℝ, 0 < r → (1 < (1+r)*μ ∨ pay X (ray z) = 0) →
        pay X (ray z) + r * pay X C < 0 := by
  have hc := hW.subtract_ray hz he
  have htr : (W - μ • ray z).trace.re = 1 - μ := by
    rw [trace_sub, Complex.sub_re, ht, trace_re_smul, ray, trace_vecMulVec,
      dotProduct_comm, hz, Complex.one_re, mul_one]
  have hpos : 0 < (W - μ • ray z).trace.re := by rw [htr]; exact sub_pos.mpr hμ
  have hsub : pay X (W - μ • ray z) = pay X W - μ * pay X (ray z) := by
    rw [← pay_smul]; simp only [pay, Matrix.mul_sub, trace_sub, Complex.sub_re]
  have hp : 0 ≤ pay X (ray z) := by
    rw [pay_ray]
    exact (Complex.nonneg_iff.mp (hx.dotProduct_mulVec_nonneg z)).1
  by_cases hp0 : pay X (ray z) = 0
  · have hbad : ¬ Weak S z X 1 := by
      intro hw
      have hy := hw.homogeneous hc hpos
      rw [hp0, mul_zero, zero_add, one_mul] at hy
      have h0 : pay X (W - μ • ray z) = 0 := by rw [hp0] at hsub; linarith
      exact kernel_contradiction hx hz hp0 hd hc hpos h0 zero_lt_one hw
    unfold Weak at hbad
    push Not at hbad
    obtain ⟨C,hC,hCt,hneg⟩ := hbad
    rw [hp0, zero_add, one_mul] at hneg
    refine ⟨C,hC,hCt,?_⟩
    intro r hr _
    rw [hp0, zero_add]
    exact mul_neg_of_pos_of_neg hr hneg
  · have hp' := hp.lt_of_ne (Ne.symm hp0)
    let d := (W - μ • ray z).trace.re
    refine ⟨_, hc.scale d⁻¹ (inv_pos.mpr hpos).le, ?_, ?_⟩
    · rw [trace_re_smul]
      exact inv_mul_cancel₀ hpos.ne'
    intro r hr hg
    have hgt := mul_pos (sub_pos.mpr (hg.resolve_right hp0)) hp'
    suffices hn' : d * (pay X (ray z) + r * pay X (d⁻¹ • (W - μ • ray z))) < 0 by
      exact lt_of_not_ge fun hh => hn'.not_ge (mul_nonneg hpos.le hh)
    rw [pay_smul, mul_add, mul_left_comm d r, ← mul_assoc d, mul_inv_cancel₀ hpos.ne',
      one_mul, hsub]
    dsimp only [d]
    rw [htr]
    nlinarith only [hgt, mul_nonpos_of_nonneg_of_nonpos hr.le hn]

/-- Strict conclusion from a weak projection test. The strict hypothesis
is on the eigenvalue threshold. Equality at the threshold is not covered. -/
theorem strict_of_weak (hx : X.PosSemidef) (hd : Detected S X)
    (hz : star z ⬝ᵥ z = 1) (hW : Test S W) (ht : W.trace.re = 1)
    (he : W *ᵥ z = (μ : ℂ) • z) (hμ : μ < 1) (hr : 0 < r)
    (hg : 1 < (1+r)*μ) (hw : Weak S z X r) : 0 < pay X W := by
  by_contra! hn
  obtain ⟨C,hC,hCt,hneg⟩ := simultaneous_obstruction hx hd hz hW ht he hμ hn
  exact (hneg r hr (.inl hg)).not_ge (hw C hC hCt)

#print axioms Test.compress
#print axioms pay_compress
#print axioms kernel_contradiction
#print axioms simultaneous_obstruction
#print axioms strict_of_weak
end Qutrit.WeakProjection
