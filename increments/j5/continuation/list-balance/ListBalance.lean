import ListOrdered

/-! The two sorted triples may be chosen with opposite middle-order
preferences and zero mixed middle-order form. A closed orthogonal change
of the two columns preserves the seven common coordinates. The proof
works for every admissible list, without assuming contact with a given
spectrum. Compare the two-kernel identity in Qutrit.cross for a different
application of this bilinear form. -/
noncomputable section
open Set
open scoped Real
namespace Qutrit.CommonList

def bias (p : Triple) := p 1 ^ 2 - p 0 * p 2
def mixed (p q : Triple) := 2 * p 1 * q 1 - p 0 * q 2 - p 2 * q 0

def Compatible (p q : Triple) : Prop :=
  Ordered p ∧ Ordered q ∧ 0 ≤ bias p ∧ bias q ≤ 0 ∧ mixed p q = 0

def holdSeven (b : Fees) : Set Param :=
  sphere ∩ {v | ∀ i : Fin 8, i ≠ 5 → b i ≤ score v i}

def TopSix (p q : Triple) : Prop :=
  ∀ v ∈ holdSeven (score (p,q)), score v 5 ≤ score (p,q) 5

theorem hold_compact (b : Fees) : IsCompact (holdSeven b) := by
  apply sphere_compact.inter_right
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((continuous_apply i).comp score_continuous)

theorem ordered_top {v : Param} (hv : both v = 1) :
    ∃ p q : Triple, Ordered p ∧ Ordered q ∧ both (p,q) = 1 ∧
      (∀ i, score v i ≤ score (p,q) i) ∧ TopSix p q := by
  have hc : Continuous (fun r : Param => score r 5) :=
    (continuous_apply _).comp score_continuous
  obtain ⟨r,hr,hmax⟩ := (hold_compact (score v)).exists_isMaxOn
    ⟨v,hv,fun _ _ => le_rfl⟩ hc.continuousOn
  have hs : ValidOn univ (score r) :=
    (exact_dual _ _).mpr ⟨r,hr.1,fun _ _ => le_rfl⟩
  obtain ⟨p,q,hp,hq,hm,hb⟩ := (ordered_dual _ _).mp hs
  have h₁ (i : Fin 8) : score v i ≤ score r i := by
    by_cases h : i = 5
    · subst i; exact hmax (show v ∈ holdSeven (score v) from ⟨hv,fun _ _ => le_rfl⟩)
    · exact hr.2 i h
  have h₂ (i : Fin 8) : score r i ≤ score (p,q) i := hb i trivial
  refine ⟨p,q,hp,hq,hm,fun i => (h₁ i).trans (h₂ i),?_⟩
  intro y hy
  exact le_trans (hmax (show y ∈ holdSeven (score v) from
    ⟨hy.1,fun i hi => (h₁ i).trans ((h₂ i).trans (hy.2 i hi))⟩)) (h₂ 5)

theorem bias_eq (p : Triple) : charge 5 6 p 5 - charge 6 5 p 5 = bias p := by
  norm_num [charge,halfForm,step,bias]
  <;> ring

theorem top_signs {p q : Triple} (hm : both (p,q) = 1) (h : TopSix p q) :
    0 ≤ bias p ∧ bias q ≤ 0 := by
  let z := rms 1 1 p q
  have hz : mass z = 1 := by
    rw [show z = rms 1 1 p q from rfl,rms_mass zero_le_one zero_le_one,one_mul,one_mul]
    exact hm
  have bd (d e : Fin 9) (hd : 1 ≤ d) (i : Fin 8) :
      charge d e p i + charge d e q i ≤ charge d e z i := by
    simpa only [one_mul] using charge_rms zero_le_one zero_le_one hd e p q i
  have h₀ : (0,z) ∈ holdSeven (score (p,q)) := by
    refine ⟨show both (0,z) = 1 by simp [both,hz,mass_zero],fun i hi => ?_⟩
    simp only [score,charge_zero,Pi.zero_apply,zero_add,Pi.add_apply,charge_agree p i hi]
    exact bd 6 5 (by decide) i
  have h₁ : (z,0) ∈ holdSeven (score (p,q)) := by
    refine ⟨show both (z,0) = 1 by simp [both,hz,mass_zero],fun i hi => ?_⟩
    simp only [score,charge_zero,Pi.zero_apply,add_zero,Pi.add_apply,← charge_agree q i hi]
    exact bd 5 6 (by decide) i
  have hu := h _ h₀
  have hv := h _ h₁
  simp only [score,charge_zero,Pi.zero_apply,zero_add,add_zero,Pi.add_apply] at hu hv
  constructor
  · linarith only [hu,bd 6 5 (by decide) 5,bias_eq p]
  · linarith only [hv,bd 5 6 (by decide) 5,bias_eq q]

def twist (p q : Triple) (t : ℝ) : Param :=
  (p + t • q, q - t • p)

def turn (p q : Triple) (t : ℝ) : Param :=
  (√(1+t^2))⁻¹ • twist p q t

theorem twist_mass (p q : Triple) (t : ℝ) :
    both (twist p q t) = (1+t^2) * both (p,q) := by
  simp only [twist,both,mass,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem twist_seven (p q : Triple) (t : ℝ) (i : Fin 8) (hi : i ≠ 5) :
    score (twist p q t) i = (1+t^2) * score (p,q) i := by
  simp only [twist,score,Pi.add_apply,charge_agree _ i hi,charge,halfForm,
    LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  all_goals
    have he : step i 5 = step i 6 := by
      simp only [step]; split_ifs <;> first | rfl | omega
    simp only [he]
    ring

theorem twist_six (p q : Triple) (t : ℝ) :
    score (twist p q t) 5 - (1+t^2) * score (p,q) 5 =
      t * mixed p q - t^2 * (bias p - bias q) := by
  norm_num [twist,score,charge,halfForm,step,mixed,bias]
  <;> ring

theorem turn_weight (p q : Triple) (t : ℝ) :
    (1+t^2) * both (turn p q t) = both (twist p q t) ∧
    ∀ i, (1+t^2) * score (turn p q t) i = score (twist p q t) i := by
  have hp : 0 < 1+t^2 := by positivity
  have h : (1+t^2) * (√(1+t^2))⁻¹ ^ 2 = 1 := by
    rw [inv_pow,Real.sq_sqrt hp.le,mul_inv_cancel₀ hp.ne']
  constructor
  · simp only [both,turn,Prod.smul_fst,Prod.smul_snd,mass_scale,← mul_add,← mul_assoc,h,one_mul]
  · intro i
    simp only [score,turn,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,charge_scale,
      ← mul_add,← mul_assoc,h,one_mul]

theorem turn_mem {p q : Triple} (hm : both (p,q) = 1) (t : ℝ) :
    turn p q t ∈ holdSeven (score (p,q)) := by
  have ht : 0 < 1+t^2 := by positivity
  have h := turn_weight p q t
  refine ⟨show both (turn p q t) = 1 from mul_left_cancel₀ ht.ne'
    (h.1.trans (by rw [twist_mass,hm])),fun i hi => ?_⟩
  exact le_of_eq (mul_left_cancel₀ ht.ne' ((twist_seven p q t i hi).symm.trans (h.2 i).symm))

theorem top_mixed {p q : Triple} (hm : both (p,q) = 1) (h : TopSix p q) :
    mixed p q = 0 := by
  have hd : 0 < 1+(bias p - bias q) := by
    obtain ⟨hu,hv⟩ := top_signs hm h
    linarith
  let t := mixed p q / (1+(bias p-bias q))
  have ht : mixed p q = t * (1+(bias p-bias q)) := (div_mul_cancel₀ _ hd.ne').symm
  have hle := mul_le_mul_of_nonneg_left (h _ (turn_mem hm t)) (show 0 ≤ 1+t^2 by positivity)
  rw [(turn_weight p q t).2] at hle
  have h₁ : t^2 ≤ 0 := by
    linear_combination hle - twist_six p q t - t * ht
  have hz : t = 0 := by nlinarith
  rw [ht,hz,zero_mul]

theorem balanced_dual (S : Mask) (b : Fees) :
    ValidOn S b ↔ ∃ p q : Triple, Compatible p q ∧ mass p + mass q = 1 ∧
      ∀ i ∈ S, b i ≤ score (p,q) i := by
  rw [exact_dual]
  constructor
  · rintro ⟨v,hv,hb⟩
    obtain ⟨p,q,hp,hq,hm,hh,ht⟩ := ordered_top hv
    obtain ⟨h1,h2⟩ := top_signs hm ht
    exact ⟨p,q,⟨hp,hq,h1,h2,top_mixed hm ht⟩,hm,fun i hi => (hb i hi).trans (hh i)⟩
  · rintro ⟨p,q,_,hm,hb⟩
    exact ⟨(p,q),hm,hb⟩

#print axioms ordered_top
#print axioms top_signs
#print axioms turn_mem
#print axioms top_mixed
#print axioms balanced_dual
end Qutrit.CommonList
