import BudgetDomains

/-! Closed-form allocation in the two-row budget of U711.
In both branches the first cost is no greater than the second. This
makes the transfer to physical row costs independent of the test vector. -/
noncomputable section
open scoped Real
namespace Qutrit.U711

def Costs (c m α β U : ℝ) : Prop :=
  ∃ e f : ℝ, 0 < e ∧ e ≤ f ∧ f ≤ c ∧ α/e+β/f ≤ 1 ∧ U ≤ (c-e)*(m-f)

theorem split_eq {α β e f : ℝ} (he : 0 < e) (hf : 0 < f)
    (hh : (e-α)*(f-β) = α*β) : α/e+β/f = 1 := by
  field_simp
  linarith only [hh]

theorem easy_split {c m α β U : ℝ} (ha : 0 < α) (hb : 0 < β) (hc : α+β ≤ c)
    (hd : U*(c-β) ≤ c*(c-α-β)*(m-c)) : Costs c m α β U := by
  have hp : 0 < c-β := by linarith
  have hpos : 0 < c := by linarith
  let e := α*c/(c-β)
  have he : 0 < e := by unfold e; positivity
  have h1 : e*(c-β) = α*c := div_mul_cancel₀ _ hp.ne'
  have h2 : e ≤ c := (div_le_iff₀ hp).mpr
    (by linarith only [mul_le_mul_of_nonneg_right hc hpos.le])
  refine ⟨e,c,he,h2,le_rfl,(split_eq he hpos (by linarith only [h1])).le,?_⟩
  apply le_of_mul_le_mul_right _ hp
  linarith only [hd,congrArg (fun z => z*(m-c)) h1]

theorem middle_split {c m α β q : ℝ}
    (ha : 0 < α) (hb : 0 < β) (hq : 0 ≤ q) (hc : α+β ≤ c) (hm : c ≤ m)
    (horder : α*(c-α) ≤ β*(m-β))
    (hcap : α*β*(m-β) ≤ (c-β)^2*(c-α))
    (hdet : (√(α*β)+q)^2 ≤ (c-α)*(m-β)) :
    Costs c m α β (q^2) := by
  let u := √(α*β)
  let v := √((c-α)*(m-β))
  have h1 : 0 < c-α := by linarith
  have h2 : 0 < m-β := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hu2 : u^2 = α*β := Real.sq_sqrt (by positivity)
  have hv2 : v^2 = (c-α)*(m-β) := Real.sq_sqrt (by positivity)
  have huq : u+q ≤ v := le_of_sq_le_sq (hdet.trans_eq hv2.symm) hv.le
  let e := α+(c-α)*u/v
  let f := β+(m-β)*u/v
  have he : 0 < e := add_pos ha (by positivity)
  have hf : 0 < f := add_pos hb (by positivity)
  have heq : (e-α)*v = (c-α)*u := by unfold e; rw [add_sub_cancel_left,div_mul_cancel₀ _ hv.ne']
  have hfq : (f-β)*v = (m-β)*u := by unfold f; rw [add_sub_cancel_left,div_mul_cancel₀ _ hv.ne']
  have hsplit : (e-α)*(f-β) = α*β := by
    apply mul_right_cancel₀ (sq_pos_of_pos hv).ne'
    calc
      _ = ((e-α)*v)*((f-β)*v) := by ring
      _ = _ := by rw [heq,hfq,show α*β*v^2 = (c-α)*(m-β)*u^2 by rw [hv2,hu2,mul_comm]]; ring
  have he' : e-α ≤ β := by
    apply le_of_mul_le_mul_right _ hv
    rw [heq]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,hu2,hv2]
    linarith only [mul_le_mul_of_nonneg_left horder (mul_nonneg hb.le h1.le)]
  have hf' : α ≤ f-β := by
    apply le_of_mul_le_mul_left _ (show 0 < e-α from
      pos_of_mul_pos_left (heq.symm ▸ mul_pos h1 hu) hv.le)
    linarith only [hsplit,mul_le_mul_of_nonneg_left he' ha.le]
  have hfmax : f ≤ c := by
    suffices h : f-β ≤ c-β by linarith
    apply le_of_mul_le_mul_right _ hv
    rw [hfq]
    have hp : 0 ≤ c-β := by linarith
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,hu2,hv2]
    linarith only [mul_le_mul_of_nonneg_left hcap h2.le]
  refine ⟨e,f,he,by linarith,hfmax,(split_eq he hf hsplit).le,?_⟩
  have he'v : (c-e)*v = (c-α)*(v-u) := by linarith only [heq]
  have hf'v : (m-f)*v = (m-β)*(v-u) := by linarith only [hfq]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hv)
  calc
    _ ≤ (v-u)^2*v^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq (by linarith) 2) (sq_nonneg _)
    _ = ((c-e)*v)*((m-f)*v) := by rw [he'v,hf'v,hv2]; ring
    _ = _ := by ring

theorem transfer {c m α β U r₀ r₁ : ℝ} (h : Costs c m α β U)
    (hr : r₀ ≤ α) (ht : r₀+r₁ ≤ α+β) :
    ∃ e f : ℝ, 0 < e ∧ e ≤ f ∧ f ≤ c ∧ r₀/e+r₁/f ≤ 1 ∧ U ≤ (c-e)*(m-f) := by
  obtain ⟨e,f,he,hef,hf,hb,hp⟩ := h
  have hf0 := he.trans_le hef
  refine ⟨e,f,he,hef,hf,le_trans ?_ hb,hp⟩
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ht he.le,
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hef)]

#print axioms easy_split
#print axioms middle_split
#print axioms transfer
end Qutrit.U711
