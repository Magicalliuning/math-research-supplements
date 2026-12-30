import ListDual

/-! Why two triples occur. A rational admissible list attaining equality
on four gaps cannot be covered on those gaps by one unit triple for
either order. This statement is about admissible lists and does not
assert realization as a block-positive matrix spectrum. -/
noncomputable section
open Matrix Set
open scoped BigOperators
namespace Qutrit.CommonList

def sample : Spec := fun i =>
  if i = 0 then 1462 else if i = 1 then 1428 else if i.val < 5 then 735
    else if i = 5 then 588 else 578
def active : Mask := {i | i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5}
def v56 : Triple := ![119,91,68]
def v65 : Triple := ![294,221,170]
@[simp] theorem v56_0 : v56 0 = 119 := rfl
@[simp] theorem v56_1 : v56 1 = 91 := rfl
@[simp] theorem v56_2 : v56 2 = 68 := rfl
@[simp] theorem v65_0 : v65 0 = 294 := rfl
@[simp] theorem v65_1 : v65 1 = 221 := rfl
@[simp] theorem v65_2 : v65 2 = 170 := rfl
def mix : Fees := fun i => score (v56,v65) i / 191243

theorem q56 (p : Triple) :
    halfForm 5 6 p sample =
      578 * (p 1 - (13/17)*p 0)^2 + 735 * (p 2 - (4/7)*p 0)^2 := by
  norm_num [sample,halfForm,Fin.ext_iff]
  ring

theorem q65 (p : Triple) :
    halfForm 6 5 p sample =
      588 * (p 1 - (221/294)*p 0)^2 + 735 * (p 2 - (85/147)*p 0)^2 := by
  norm_num [sample,halfForm,Fin.ext_iff]
  ring

theorem sample_feasible : Feasible sample ∧ usesGaps active sample := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · apply Fin.antitone_iff_succ_le.mpr
    intro i; fin_cases i <;> norm_num [sample, Fin.ext_iff]
  · intro i; fin_cases i <;> norm_num [sample, Fin.ext_iff]
  · apply (halfForm_psd _ _ _).mpr
    intro p; rw [q56]; positivity
  · apply (halfForm_psd _ _ _).mpr
    intro p; rw [q65]; positivity
  · intro i hi
    have hh : ¬(i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5) := hi
    have hr : i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7 := by omega
    rcases hr with rfl | rfl | rfl | rfl <;> exact sub_self _

theorem mix_identity (x : Spec) :
    191243 * (x 8 - bill mix x) =
      halfForm 5 6 v56 x + halfForm 6 5 v65 x := by
  have hp : mass v56 = 27066 := by norm_num [mass]
  have hq : mass v65 = 164177 := by norm_num [mass]
  rw [halfForm_price,halfForm_price,hp,hq]
  have he : 191243 * bill mix x = bill (charge 5 6 v56) x + bill (charge 6 5 v65) x := by
    unfold bill
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mix,score,Pi.add_apply]
    ring
  linarith only [he]

theorem mix_valid : Valid mix := by
  intro x hx
  have h := mix_identity x
  linarith only [h,(halfForm_psd _ _ _).mp hx.2.2.1 v56,(halfForm_psd _ _ _).mp hx.2.2.2 v65]

theorem mix_tight : bill mix sample = 578 := by
  have h := mix_identity sample
  rw [q56,q65] at h
  norm_num [show sample 8 = 578 from rfl] at h
  linarith

theorem mix_price (b : Fees) :
    bill b sample = 34*b 0 + 693*b 1 + 147*b 4 + 10*b 5 := by
  rw [bill_formula]
  norm_num [sample, Fin.ext_iff]

theorem charge_first (d e : Fin 9) (hd : 1 ≤ d) (he : 1 ≤ e) (p : Triple) :
    charge d e p 0 = p 0 * p 1 := by
  have hd' : d ≠ 0 := by omega
  have he' : e ≠ 0 := by omega
  simp [charge,halfForm,step,hd',he']

theorem first_mix : mix 0 = 75803/191243 := by
  simp only [mix,score,Pi.add_apply,charge_first 5 6 (by decide) (by decide),
    charge_first 6 5 (by decide) (by decide)]
  norm_num

theorem single_tight {p : Triple} (hp : mass p = 1)
    {d e : Fin 9} (hd : 1 ≤ d) (he : 1 ≤ e)
    (h : ∀ i ∈ active, mix i ≤ charge d e p i)
    (hn : 0 ≤ halfForm d e p sample) :
    halfForm d e p sample = 0 ∧ p 0 * p 1 = 75803/191243 := by
  have h₀ := h 0 (Or.inl rfl)
  have h₁ := h 1 (Or.inr (Or.inl rfl))
  have h₄ := h 4 (Or.inr (Or.inr (Or.inl rfl)))
  have h₅ := h 5 (Or.inr (Or.inr (Or.inr rfl)))
  have ht := mix_tight
  rw [mix_price] at ht
  have hv := halfForm_price d e p sample
  rw [mix_price,hp,show sample 8 = 578 from rfl] at hv
  have h₀' : charge d e p 0 = mix 0 := by linarith
  rw [charge_first d e hd he,first_mix] at h₀'
  exact ⟨by linarith,h₀'⟩

theorem no_single (p : Triple) (hp : mass p = 1) :
    ¬ (∀ i ∈ active, mix i ≤ charge 5 6 p i) ∧
    ¬ (∀ i ∈ active, mix i ≤ charge 6 5 p i) := by
  constructor
  · intro h
    obtain ⟨hz,ha⟩ := single_tight hp (by decide : (1 : Fin 9) ≤ 5)
      (by decide : (1 : Fin 9) ≤ 6) h (by rw [q56]; positivity)
    rw [q56] at hz
    have h₁ : p 1 = 13/17*p 0 := by
      have hl : (p 1 - 13/17*p 0)^2 = 0 := by
        linarith only [hz,sq_nonneg (p 1-13/17*p 0),sq_nonneg (p 2-4/7*p 0)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hl)
    have h₂ : p 2 = 4/7*p 0 := by
      rw [h₁,sub_self] at hz
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linarith
    unfold mass at hp
    rw [h₁,h₂] at hp
    rw [h₁] at ha
    nlinarith only [hp,ha]
  · intro h
    obtain ⟨hz,ha⟩ := single_tight hp (by decide : (1 : Fin 9) ≤ 6)
      (by decide : (1 : Fin 9) ≤ 5) h (by rw [q65]; positivity)
    rw [q65] at hz
    have h₁ : p 1 = 221/294*p 0 := by
      have hl : (p 1 - 221/294*p 0)^2 = 0 := by
        linarith only [hz,sq_nonneg (p 1-221/294*p 0),sq_nonneg (p 2-85/147*p 0)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hl)
    have h₂ : p 2 = 85/147*p 0 := by
      rw [h₁,sub_self] at hz
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linarith
    unfold mass at hp
    rw [h₁,h₂] at hp
    rw [h₁] at ha
    nlinarith only [hp,ha]

theorem two_needed :
    mix ∈ Envelope Set.univ ∧ ∀ p : Triple, mass p = 1 →
    ¬ (∀ i ∈ active, mix i ≤ charge 5 6 p i) ∧
    ¬ (∀ i ∈ active, mix i ≤ charge 6 5 p i) :=
  ⟨(exact_dual _ _).mp ((valid_univ _).mpr mix_valid),no_single⟩

#print axioms sample_feasible
#print axioms mix_valid
#print axioms mix_tight
#print axioms two_needed
end Qutrit.CommonList
