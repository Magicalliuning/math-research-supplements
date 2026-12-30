import WeakShift

/-! Weak projection tests subject to a second positivity condition.
One conditional matrix works for every slope on the open far side
of the contact. The lower anchor must be strictly on the near side. -/
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Qutrit.WeakProjection
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {S : Set (Vec ι)} {X W Z C : Mat ι} {z : Vec ι} {a μ r : ℝ}

def Anchored (S : Set (Vec ι)) (z : Vec ι) (X : Mat ι) (a r : ℝ) : Prop :=
  ∀ C, Cond S z C → C.trace.re = 1 → Test S (ray z + a • C) →
    0 ≤ pay X (ray z) + r * pay X C

theorem normalize_anchor (ht : 0 < C.trace.re)
    (hh : Test S (C.trace.re • ray z + a • C)) :
    Test S (ray z + a • (C.trace.re⁻¹ • C)) := by
  have h := hh.scale (inv_pos.mpr ht).le
  rw [smul_add,smul_smul,inv_mul_cancel₀ ht.ne',one_smul,smul_comm C.trace.re⁻¹ a C] at h
  exact h

theorem negative_correction (hx : X.PosSemidef) (hz : star z ⬝ᵥ z = 1)
    (he : pay X (ray z) = 0) (hd : Detected S X)
    (hC : Cond S z C) (hp : pay X C ≤ 0)
    (ht : 0 < C.trace.re) (hW : Test S (C + μ • ray z))
    (ha : 0 ≤ a) (hg : a*μ < C.trace.re) :
    ∃ B, Cond S z B ∧ B.trace.re = 1 ∧ Test S (ray z + a • B) ∧ pay X B < 0 := by
  obtain ⟨B,l,hB,hneg,hZ⟩ := shift_detector hx hz he hd
  let c := max 0 (max ((1 - B.trace.re)/C.trace.re)
    ((a*l-B.trace.re)/(C.trace.re-a*μ)))
  have hc : 0 ≤ c := le_max_left _ _
  have h₁ : 1 - B.trace.re ≤ c*C.trace.re :=
    (div_le_iff₀ ht).mp ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ : a*l-B.trace.re ≤ c*(C.trace.re-a*μ) :=
    (div_le_iff₀ (sub_pos.mpr hg)).mp ((le_max_right _ _).trans (le_max_right _ _))
  let D := B + c • C
  have hD : Cond S z D := hB.plus (hC.scale c hc)
  have hdtr : D.trace.re = B.trace.re + c*C.trace.re := by
    rw [show D = B + c • C from rfl,trace_add,Complex.add_re,trace_re_smul]
  have htD : 0 < D.trace.re := by rw [hdtr]; linarith only [h₁]
  have hm : 0 ≤ D.trace.re - a*l - a*c*μ := by
    rw [hdtr]; linarith only [h₂]
  have hanch : Test S (D.trace.re • ray z + a • D) := by
    have hi := ((hZ.scale ha).add (hW.scale (mul_nonneg ha hc))).add ((test_ray S z).scale hm)
    have heq : D.trace.re • ray z + a • D =
        a • (B + l • ray z) + (a*c) • (C + μ • ray z) +
        (D.trace.re - a*l - a*c*μ) • ray z := by
      unfold D
      module
    rwa [heq]
  have hpD : pay X D < 0 := by
    rw [show D = B + c • C from rfl,pay_add,pay_smul]
    exact add_neg_of_neg_of_nonpos hneg (mul_nonpos_of_nonneg_of_nonpos hc hp)
  refine ⟨_,hD.scale _ (inv_pos.mpr htD).le,?_,normalize_anchor htD hanch,?_⟩
  · rw [trace_re_smul,inv_mul_cancel₀ htD.ne']
  · rw [pay_smul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr htD) hpD

theorem anchored_obstruction (hx : X.PosSemidef) (hd : Detected S X)
    (hz : star z ⬝ᵥ z = 1) (hW : Test S W) (ht : W.trace.re = 1)
    (he : W *ᵥ z = (μ : ℂ) • z) (hμ : μ < 1) (hn : pay X W ≤ 0)
    (ha : 0 ≤ a) (hg : (1+a)*μ < 1) :
    ∃ C : Mat ι, Cond S z C ∧ C.trace.re = 1 ∧ Test S (ray z + a • C) ∧
      ∀ r : ℝ, 0 < r → (1 < (1+r)*μ ∨ pay X (ray z) = 0) →
        pay X (ray z) + r * pay X C < 0 := by
  let C := W - μ • ray z
  have hc : Cond S z C := hW.subtract_ray hz he
  have htr : C.trace.re = 1 - μ := by
    rw [show C = W - μ • ray z from rfl,trace_sub, Complex.sub_re, ht, trace_re_smul,
      ray, trace_vecMulVec,dotProduct_comm, hz, Complex.one_re, mul_one]
  have hpos : 0 < C.trace.re := by rw [htr]; exact sub_pos.mpr hμ
  have hsub : pay X C = pay X W - μ * pay X (ray z) := by
    rw [← pay_smul]; simp only [C,pay, Matrix.mul_sub, trace_sub, Complex.sub_re]
  have hp : 0 ≤ pay X (ray z) := by
    rw [pay_ray]
    exact (Complex.nonneg_iff.mp (hx.dotProduct_mulVec_nonneg z)).1
  have hW' : Test S (C + μ • ray z) := by unfold C; rw [sub_add_cancel]; exact hW
  have hlim : a*μ < C.trace.re := by rw [htr]; linarith
  by_cases hp0 : pay X (ray z) = 0
  · have hc0 : pay X C ≤ 0 := by rw [hsub,hp0,mul_zero,sub_zero]; exact hn
    obtain ⟨D,hD,hDtr,hDa,hDneg⟩ := negative_correction hx hz hp0 hd hc hc0 hpos hW' ha hlim
    refine ⟨D,hD,hDtr,hDa,?_⟩
    intro r hr _
    rw [hp0,zero_add]
    exact mul_neg_of_pos_of_neg hr hDneg
  · have hp' := hp.lt_of_ne (Ne.symm hp0)
    have hanch : Test S (C.trace.re • ray z + a • C) := by
      have hi := (hW'.scale ha).add ((test_ray S z).scale (sub_nonneg.mpr hlim.le))
      rwa [show C.trace.re • ray z + a • C =
        a • (C + μ • ray z) + (C.trace.re-a*μ) • ray z by module]
    refine ⟨_, hc.scale _ (inv_pos.mpr hpos).le, ?_,normalize_anchor hpos hanch,?_⟩
    · rw [trace_re_smul, inv_mul_cancel₀ hpos.ne']
    intro r hr ht'
    have hgt := mul_pos (sub_pos.mpr (ht'.resolve_right hp0)) hp'
    suffices hh : C.trace.re * (pay X (ray z) + r * pay X (C.trace.re⁻¹ • C)) < 0 by
      exact lt_of_not_ge fun h => hh.not_ge (mul_nonneg hpos.le h)
    rw [pay_smul, mul_add, mul_left_comm C.trace.re r, ← mul_assoc C.trace.re,
      mul_inv_cancel₀ hpos.ne', one_mul, hsub,htr]
    nlinarith only [hgt,mul_nonpos_of_nonneg_of_nonpos hr.le hn]

theorem strict_of_anchored (hx : X.PosSemidef) (hd : Detected S X)
    (hz : star z ⬝ᵥ z = 1) (hW : Test S W) (ht : W.trace.re = 1)
    (he : W *ᵥ z = (μ : ℂ) • z) (hμ : μ < 1) (ha : 0 ≤ a)
    (hg : (1+a)*μ < 1) (hr : 0 < r) (hk : 1 < (1+r)*μ)
    (hw : Anchored S z X a r) : 0 < pay X W := by
  by_contra! hn
  obtain ⟨C,hC,htr,hanchor,hneg⟩ := anchored_obstruction hx hd hz hW ht he hμ hn ha hg
  exact (hneg _ hr (.inl hk)).not_ge (hw C hC htr hanchor)

#print axioms negative_correction
#print axioms anchored_obstruction
#print axioms strict_of_anchored
end Qutrit.WeakProjection
