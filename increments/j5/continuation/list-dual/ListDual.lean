import ListCollapse
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Tactic.Abel

/-! An exact dual for any mask of the eight gaps. Compare the spectral
duality of Johnston and Patterson (2018), Theorem 5. Here both dual
matrices can be taken to have rank at most one, and failure yields an
ordered spectrum with the specified ties. -/
noncomputable section
open Matrix Set
open scoped BigOperators Pointwise Real
namespace Qutrit.CommonList

def sphere : Set Param := {p | both p = 1}
def slack (S : Mask) : Set Fees := {d | ∀ i ∈ S, d i ≤ 0}

theorem mass_box {p : Triple} (h : mass p ≤ 1) :
    p ∈ Icc (-1 : Triple) 1 := by
  have hi (j : Fin 3) : -1 ≤ p j ∧ p j ≤ 1 := by
    unfold mass at h
    have hj : p j ^ 2 ≤ 1 := by
      have h0 : p 0 ^ 2 ≤ 1 := by linarith only [h,sq_nonneg (p 1),sq_nonneg (p 2)]
      have h1 : p 1 ^ 2 ≤ 1 := by linarith only [h,sq_nonneg (p 0),sq_nonneg (p 2)]
      have h2 : p 2 ^ 2 ≤ 1 := by linarith only [h,sq_nonneg (p 0),sq_nonneg (p 1)]
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    constructor <;> nlinarith
  exact ⟨fun j => (hi j).1, fun j => (hi j).2⟩

theorem sphere_compact : IsCompact sphere := by
  have hbox : IsCompact (Icc (-1 : Triple) 1) := isCompact_Icc
  apply (hbox.prod hbox).of_isClosed_subset
  · have hc : Continuous both := by unfold both mass; fun_prop
    exact isClosed_eq hc continuous_const
  · intro p hp
    change mass p.1 + mass p.2 = 1 at hp
    exact ⟨mass_box (by linarith [mass_nonneg p.2]),mass_box (by linarith [mass_nonneg p.1])⟩

theorem score_continuous : Continuous score := by
  apply continuous_pi
  intro i
  simp only [score,charge,halfForm,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply]
  fun_prop

theorem envelope_closed (S : Mask) : IsClosed (Envelope S) := by
  have ht : IsClosed (slack S) := by
    simp only [slack, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) continuous_const
  have he : Envelope S = (score '' sphere) + slack S := by
    ext b
    constructor
    · rintro ⟨p,hp,h⟩
      refine ⟨_,⟨p,hp,rfl⟩,b - score p,?_,by abel⟩
      exact fun i hi => sub_nonpos.mpr (h i hi)
    · rintro ⟨_,⟨p,hp,rfl⟩,d,hd,rfl⟩
      exact ⟨p,hp,fun i hi => add_le_of_nonpos_right (hd i hi)⟩
  rw [he]
  exact ht.add_left_of_isCompact (sphere_compact.image score_continuous)

theorem slack_subset (S : Mask) : slack S ⊆ Envelope S := by
  let p : Param := ((fun i => if i = 0 then 1 else 0),0)
  have hp : both p = 1 := by
    change (1:ℝ)^2 + 0^2 + 0^2 + (0^2 + 0^2 + 0^2) = 1
    norm_num
  have he : score p = 0 := by
    funext i
    have hz : step i 8 = 0 := if_neg (show ¬ (8 : Fin 9).val ≤ i.val by omega)
    simp [score,p,charge_zero,charge,halfForm,hz]
  intro d hd
  exact ⟨p,hp,fun i hi => by rw [he]; exact hd i hi⟩

theorem mass_scale (t : ℝ) (p : Triple) : mass (t • p) = t^2 * mass p := by
  simp only [mass,Pi.smul_apply,smul_eq_mul]; ring

theorem charge_scale (d e : Fin 9) (t : ℝ) (p : Triple) (i : Fin 8) :
    charge d e (t • p) i = t^2 * charge d e p i := by
  simp only [charge,halfForm,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul]
  ring

theorem halfForm_test {r : ℝ} {g : Fees} (d e : Fin 9)
    (h : ∀ p, mass p = 1 → ∑ i, g i * charge d e p i ≤ r) :
    (H (fromGaps r g) d e).PosSemidef := by
  refine (halfForm_psd _ _ _).mpr (fun p => ?_)
  rw [halfForm_fromGaps]
  rcases (mass_nonneg p).eq_or_lt with hz|hp
  · have hp0 : p = 0 := by
      unfold mass at hz
      funext j
      fin_cases j <;> simp <;> nlinarith [sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 2)]
    rw [hp0,mass_zero,charge_zero]
    simp
  · let t := (√(mass p))⁻¹
    have ht : t^2 * mass p = 1 := by
      rw [show t = (√(mass p))⁻¹ from rfl, inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
    have hv := h (t • p) ((mass_scale t p).trans ht)
    have he : (∑ i, g i * charge d e (t • p) i) * mass p =
        ∑ i, g i * charge d e p i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [charge_scale]
      calc
        _ = (t^2 * mass p) * (g i * charge d e p i) := by ring
        _ = _ := by rw [ht,one_mul]
    exact sub_nonneg.mpr (he.symm.trans_le (mul_le_mul_of_nonneg_right hv hp.le))

def basisFee (i : Fin 8) : Fees := Pi.single i 1

theorem functional_eval (f : Fees →L[ℝ] ℝ) (b : Fees) :
    f b = ∑ i, f (basisFee i) * b i := by
  have he : (∑ i, b i • basisFee i) = b := by
    funext j
    simp [basisFee, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← he]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem gap_separation {S : Mask} {b : Fees} (h : b ∉ Envelope S) :
    ∃ (r : ℝ) (g : Fees), 0 < r ∧ (∀ i, 0 ≤ g i) ∧ (∀ i, i ∉ S → g i = 0) ∧
      (∀ p, both p = 1 → ∑ i, g i * score p i < r) ∧
      r < ∑ i, g i * b i := by
  obtain ⟨f,r,hf,hb⟩ :=
    geometric_hahn_banach_closed_point (envelope_convex S) (envelope_closed S) h
  have hr : 0 < r := by
    have h0 : (0 : Fees) ∈ slack S := fun _ _ => le_rfl
    simpa using hf 0 (slack_subset S h0)
  have hn (d : Fees) (hd : d ∈ slack S) : f d ≤ 0 := by
    by_contra! hp
    have hx : (r / f d) • d ∈ slack S := fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hr.le hp.le) (hd i hi)
    have ht := hf _ (slack_subset S hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne'] at ht
    exact lt_irrefl _ ht
  have hg (i : Fin 8) : 0 ≤ f (basisFee i) := by
    have hd : -basisFee i ∈ slack S := by
      intro j _
      simp only [basisFee, Pi.neg_apply, Pi.single_apply]
      split <;> norm_num
    simpa using hn _ hd
  refine ⟨r,fun i => f (basisFee i),hr,hg,?_,?_,(hb.trans_eq (functional_eval f b))⟩
  · intro i hi
    have hd : basisFee i ∈ slack S := by
      intro j hj
      have he : j ≠ i := fun he => hi (he ▸ hj)
      simp [basisFee,he]
    exact le_antisymm (hn _ hd) (hg i)
  · intro p hp
    rw [← functional_eval]
    exact hf _ ⟨p,hp,fun _ _ => le_rfl⟩

/-- Return an ordered feasible spectrum and a strict violation.
Only gaps requested by S are allowed to be nonzero. -/
theorem return_spectrum {S : Mask} {b : Fees} (h : b ∉ Envelope S) :
    ∃ x, Feasible x ∧ usesGaps S x ∧ 0 < x 8 ∧ x 8 < bill b x := by
  obtain ⟨r,g,hr,hg,hz,ht,hb⟩ := gap_separation h
  have hl := fromGaps_last r g
  have hd := gaps_fromGaps r g
  have ho : Antitone (fromGaps r g) := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    apply sub_nonneg.mp
    change 0 ≤ gaps (fromGaps r g) i
    rw [hd]; exact hg i
  have hp : ∀ i, 0 ≤ fromGaps r g i := by
    intro i
    exact (hr.le.trans_eq hl.symm).trans (ho (Fin.le_last i))
  refine ⟨fromGaps r g,⟨ho,hp,halfForm_test _ _ ?_,halfForm_test _ _ ?_⟩,?_,?_,?_⟩
  · intro p h1
    have h' := ht (p,0) (by simp [both,h1,mass_zero])
    simpa only [score,charge_zero,add_zero] using h'.le
  · intro p h1
    have h' := ht (0,p) (by simp [both,h1,mass_zero])
    simpa only [score,charge_zero,zero_add] using h'.le
  · unfold usesGaps; rw [hd]; exact hz
  · rw [hl]; exact hr
  · change fromGaps r g 8 < ∑ i, gaps (fromGaps r g) i * b i
    rw [hl,hd]
    exact hb

theorem exact_dual (S : Mask) (b : Fees) : ValidOn S b ↔ b ∈ Envelope S := by
  refine ⟨?_,envelope_valid⟩
  intro h
  by_contra hn
  obtain ⟨x,hx,hm,_,hb⟩ := return_spectrum hn
  exact hb.not_ge (h x hx hm)

theorem all_gaps (b : Fees) :
    Valid b ↔ ∃ p : Param, both p = 1 ∧ (∀ j, 0 ≤ p.1 j ∧ 0 ≤ p.2 j) ∧
      ∀ i, b i ≤ score p i := by
  rw [← valid_univ, exact_dual]
  constructor
  · intro h
    obtain ⟨p,hp,hn,hc⟩ := positive_pair h
    exact ⟨p,hp,hn,fun i => hc i trivial⟩
  · rintro ⟨p,hp,_,hc⟩
    exact ⟨p,hp,fun i _ => hc i⟩

theorem absent_sixth (S : Mask) (hS : (5 : Fin 8) ∉ S) (b : Fees) :
    ValidOn S b ↔
    ∃ p : Triple, mass p = 1 ∧ (∀ j, 0 ≤ p j) ∧ ∀ i ∈ S, b i ≤ charge 5 6 p i := by
  rw [exact_dual]
  constructor
  · exact one_triple hS
  · rintro ⟨p,hp,_,hc⟩
    exact ⟨(p,0),by simp [both,hp,mass_zero],fun i hi => by
      simpa only [score,charge_zero,add_zero] using hc i hi⟩

#print axioms envelope_closed
#print axioms gap_separation
#print axioms return_spectrum
#print axioms exact_dual
#print axioms all_gaps
#print axioms absent_sixth
end Qutrit.CommonList
