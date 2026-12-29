import EffectPairing

/-! Uniform completion is equivalent to separability after *any*
perturbation between zero and dI, when the leading increments have
first been reduced by d. This formulation permits noncommuting effects. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace Qutrit.TailSix
open U117 U126 Wick

def UniformEffects : Prop :=
  ∀ a b d : ℝ, b ≤ a → d ≤ b → 0 ≤ d → a^2+b^2+d^2+a*b*d ≤ 4 →
    ∀ U : Frame, Unitary U → ∀ R : Op, R.PosSemidef → (d • (1 : Op) - R).PosSemidef →
      Sep (orbit U (arc (a-d) (b-d)) + R)

theorem of_gate (h : TailGate) : UniformEffects := by
  intro a b d ha hb hd hc U hu R hr hr'
  have hf := (triple_test ha hb hd).mpr hc
  have ho : Antitone (arc (a-d) (b-d)) := by
    apply sorted <;> norm_num [arc] <;> linarith
  apply dual_matrix ((orbit_herm _ _).add hr.isHermitian)
  · rw [map_add,trace_orbit hu]
    have ht : 0 ≤ tr R := (Complex.nonneg_iff.mp hr.trace_nonneg).1
    norm_num [arc,Fin.sum_univ_succ]
    linarith
  intro V w hv hw hsum hbl
  have hl := spectral_lower hv hu ho hw
  change price _ _ ≤ _ at hl
  rw [arc_price,hsum] at hl
  have he := effect_pair hv w hr hr'
  have ht := tail_bound h ha hb hd hf hv hw hsum hbl
  have h0 : -w 0 ≤ negPart w 0 := le_max_right _ _
  have h1 : -w 1 ≤ negPart w 1 := le_max_right _ _
  rw [map_add]
  linarith only [hl,he,ht,mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr (hb.trans ha)),
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hb)]

theorem effects_uniform (h : UniformEffects) : UniformFour := by
  rintro a b d ha hb hd hc x ⟨ho,h0,h1,h2,h8⟩ U hu
  let y := arc (a-d) (b-d)
  let z := x - y
  have hs (i : Fin 9) : 0 ≤ z i ∧ z i ≤ d := by
    have hi8 : 1 ≤ x i := h8.symm.trans_le (ho (Fin.le_last i))
    by_cases h : i = 0
    · subst i; norm_num [z,y,arc,h0]; exact hd
    by_cases h' : i = 1
    · subst i; norm_num [z,y,arc,h1]; exact hd
    have htop := ho (show (2 : Fin 9) ≤ i by omega)
    have he : y i = 1 := by
      simp [y,arc,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega]
    rw [show z i = x i - y i from rfl,he]
    constructor <;> linarith
  have hp (i : Fin 9) : (outer (U.col i)).PosSemidef := posSemidef_vecMulVec_self_star _
  have hr : (orbit U z).PosSemidef := by
    rw [expansion]
    exact posSemidef_sum _ fun i _ => (hp i).smul (hs i).1
  have hr' : (d • (1 : Op) - orbit U z).PosSemidef := by
    have he : d • (1 : Op) - orbit U z = ∑ i, (d-z i) • outer (U.col i) := by
      rw [expansion]
      simp only [sub_smul,Finset.sum_sub_distrib,← Finset.smul_sum,full_frame hu]
    rw [he]
    exact posSemidef_sum _ fun i _ => (hp i).smul (sub_nonneg.mpr (hs i).2)
  have he := h a b d ha hb hd hc U hu _ hr hr'
  rw [← orbit_add,show arc (a-d) (b-d) + z = x from add_sub_cancel _ _] at he
  exact he

theorem effects_iff : UniformEffects ↔ UniformFour :=
  ⟨effects_uniform,fun h => of_gate (uniform_iff.mp h)⟩

theorem effects_gate : UniformEffects ↔ TailGate := effects_iff.trans uniform_iff

#check effects_gate
#print axioms effects_uniform
#print axioms effects_gate
end Qutrit.TailSix
