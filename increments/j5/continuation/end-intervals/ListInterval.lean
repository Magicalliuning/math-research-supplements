import ListOrdered

/-! Rank-one and the two final prefix tests have a one-parameter
description. The simultaneous test on these three indices is equivalent
to its three pairwise restrictions. Indices are zero-based. -/
noncomputable section
open Set
open scoped Real
namespace Qutrit.CommonList

def endRanks : Mask := {i | i = 0 ∨ i = 6 ∨ i = 7}

def scalarTest (i : Fin 8) (b t : ℝ) : Prop :=
  (b + (if i = 0 then 0 else 1)) * (1+t^2) ≤
    (if i = 0 then 0 else 1) + (if i = 7 then 0 else 1) * t

@[simp] theorem scalar_first (b t : ℝ) : scalarTest 0 b t ↔ b * (1+t^2) ≤ t := by
  change (b+0)*(1+t^2) ≤ 0+1*t ↔ _
  simp

@[simp] theorem scalar_seventh (b t : ℝ) : scalarTest 6 b t ↔ (b+1)*(1+t^2) ≤ 1+t := by
  change (b+1)*(1+t^2) ≤ 1+1*t ↔ _
  simp

@[simp] theorem scalar_eighth (b t : ℝ) : scalarTest 7 b t ↔ (b+1)*(1+t^2) ≤ 1 := by
  change (b+1)*(1+t^2) ≤ 1+0*t ↔ _
  simp

def Meets (S : Mask) (b : Fees) (t : ℝ) : Prop :=
  t ∈ Icc (0 : ℝ) 1 ∧ ∀ i ∈ S, scalarTest i (b i) t

theorem first_charge (p : Triple) : charge 5 6 p 0 = p 0*p 1 := by
  norm_num [charge,halfForm,step]

theorem seventh_charge {p : Triple} (hm : mass p = 1) :
    charge 5 6 p 6 + 1 = p 0*p 1 + p 0^2 := by
  norm_num [charge,halfForm,step]
  unfold mass at hm
  linarith

theorem eighth_charge {p : Triple} (hm : mass p = 1) :
    charge 5 6 p 7 + 1 = p 0^2 := by
  norm_num [charge,halfForm,step]
  unfold mass at hm
  linarith

theorem ordered_compress {p : Triple} (hp : Ordered p) (hm : mass p = 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∀ i ∈ endRanks, scalarTest i (charge 5 6 p i) t := by
  have h0 : 0 < p 0 := by
    by_contra! hn
    have h₀ := le_antisymm hn (hp.1 0)
    have h₁ := le_antisymm (hp.2.1.trans hn) (hp.1 1)
    have h₂ := le_antisymm (hp.2.2.trans (hp.2.1.trans hn)) (hp.1 2)
    simp [mass,h₀,h₁,h₂] at hm
  let t := p 1 / p 0
  have ht : 0 ≤ t := div_nonneg (hp.1 1) h0.le
  have h01 : p 1 = p 0*t := (mul_div_cancel₀ _ h0.ne').symm
  have hs : p 0 ^ 2 * (1+t^2) ≤ 1 := by
    have he := hm
    unfold mass at he
    rw [h01] at he
    nlinarith only [he,sq_nonneg (p 2)]
  refine ⟨t,⟨ht,(div_le_one h0).mpr hp.2.1⟩,?_⟩
  intro i hi
  rcases hi with rfl | rfl | rfl
  · rw [scalar_first,first_charge,h01]
    linear_combination mul_le_mul_of_nonneg_right hs ht
  · rw [scalar_seventh,seventh_charge hm,h01]
    linear_combination mul_le_mul_of_nonneg_right hs (show 0 ≤ 1+t by linarith)
  · rw [scalar_eighth,eighth_charge hm]
    exact hs

theorem realize_end {S : Mask} (hS : S ⊆ endRanks) {b : Fees} {t : ℝ}
    (h : Meets S b t) :
    ∃ p : Triple, mass p = 1 ∧ Nonneg p ∧ p 2 = 0 ∧ ∀ i ∈ S, b i ≤ charge 5 6 p i := by
  obtain ⟨ht,hb⟩ := h
  let c := (√(1+t^2))⁻¹
  have hpos : 0 < 1+t^2 := by positivity
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have he : c^2 * (1+t^2) = 1 := by
    rw [show c = (√(1+t^2))⁻¹ from rfl,inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
  let p : Triple := ![c,c*t,0]
  have hm : mass p = 1 := by
    simp only [p,mass,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons]
    linear_combination he
  refine ⟨p,hm,?_,rfl,?_⟩
  · intro i
    fin_cases i
    · exact hc
    · exact mul_nonneg hc ht.1
    · exact le_rfl
  intro i hi
  have h := hb i hi
  apply le_of_mul_le_mul_right _ hpos
  rcases hS hi with rfl|rfl|rfl
  · rw [first_charge]
    rw [scalar_first] at h
    change b 0 * (1+t^2) ≤ c*(c*t)*(1+t^2)
    linear_combination h - t * he
  · have hl := seventh_charge hm
    rw [scalar_seventh] at h
    rw [show charge 5 6 p 6 = c*(c*t) + c^2 - 1 by
      change charge 5 6 p 6 + 1 = c*(c*t) + c^2 at hl; linarith]
    linear_combination h - (1+t) * he
  · have hl := eighth_charge hm
    rw [scalar_eighth] at h
    rw [show charge 5 6 p 7 = c^2 - 1 by
      change charge 5 6 p 7 + 1 = c^2 at hl; linarith]
    linear_combination h - he


theorem end_iff {S : Mask} (hS : S ⊆ endRanks) (b : Fees) :
    ValidOn S b ↔ ∃ t, Meets S b t := by
  have hn : (5 : Fin 8) ∉ S := fun h => (by simp [endRanks] : (5 : Fin 8) ∉ endRanks) (hS h)
  rw [absent_sixth S hn]
  constructor
  · rintro ⟨p,hp,hp0,hb⟩
    obtain ⟨q,hq,he⟩ := sorted_exists (p := p) hp0
    obtain ⟨t,ht,hc⟩ := ordered_compress hq (he.1.trans hp)
    refine ⟨t,ht,?_⟩
    intro i hi
    have hle := (hb i hi).trans (he.2 i).1
    exact (mul_le_mul_of_nonneg_right (add_le_add_left hle _) (show 0 ≤ 1+t^2 by positivity)).trans
      (hc i (hS hi))
  · rintro ⟨t,h⟩
    obtain ⟨p,hp,hn,_,hd⟩ := realize_end hS h
    exact ⟨p,hp,hn,hd⟩

theorem scalar_between (i : Fin 8) (b : ℝ) {x y t : ℝ}
    (ht : 0 ≤ t) (hl : x ≤ t) (hr : t ≤ y)
    (hx : scalarTest i b x) (hy : scalarTest i b y) : scalarTest i b t := by
  let a : ℝ := if i = 0 then 0 else 1
  let d : ℝ := if i = 7 then 0 else 1
  let c := b+a
  change c*(1+x^2) ≤ a+d*x at hx
  change c*(1+y^2) ≤ a+d*y at hy
  change c*(1+t^2) ≤ a+d*t
  rcases le_total c 0 with hc|hc
  · have ha : 0 ≤ a := by unfold a; split <;> norm_num
    have hd : 0 ≤ d := by unfold d; split <;> norm_num
    exact (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)).trans
      (add_nonneg ha (mul_nonneg hd ht))
  rcases (hl.trans hr).eq_or_lt with he|he
  · rwa [le_antisymm (hr.trans_eq he.symm) hl]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  have h₁ := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr)
  have h₂ := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hl)
  have h₃ := mul_nonneg (mul_nonneg hc (sub_nonneg.mpr (hl.trans hr)))
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr))
  linear_combination h₁ + h₂ + h₃

#print axioms ordered_compress
#print axioms realize_end
#print axioms end_iff
#print axioms scalar_between
end Qutrit.CommonList
