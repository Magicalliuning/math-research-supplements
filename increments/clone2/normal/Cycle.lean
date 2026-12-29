import normal.Contact

/-! Consequences for the sharp three-cycle data. The independent variable is t = s - x. -/
noncomputable section
namespace Clone2.Normal
open Polynomial Set
variable {s : ℝ} {p : ℝ[X]} {n : ℕ}

def pass (s : ℝ) (p : ℝ[X]) :=
  1+(32/3)*p.eval (s-2)+(16/3)*p.eval (s+1) ≤ s

def dominates (s : ℝ) (p : ℝ[X]) :=
  ∀ t ∈ Icc (s-2) (s+2), 1/t ≤ p.eval t

def full (s t z : ℝ) := (1+(t/(s-2)-1)*(1-t/(s+1))^2*z)/t

theorem at_cycle (hs : 2 < s) (hc : s^3-2*s^2-17*s+2=0)
    (ha : pass s p) (hp : dominates s p) : p.eval (s+1) ≤ 1/(s+1) := by
  have h : 1+(32/3)*(1/(s-2))+(16/3)*(1/(s+1)) = s := by
    have h₁ : 0 < s-2 := by linarith
    have h₂ : 0 < s+1 := by linarith
    field_simp
    linarith only [hc]
  unfold pass at ha
  linarith only [h,ha,hp (s-2) ⟨le_rfl,by linarith⟩]

theorem cycle (hs : 2 < s) (hc : s^3-2*s^2-17*s+2=0)
    (ha : pass s p) (hp : dominates s p) (hd : p.natDegree ≤ n+2) :
    ∃ f, Shape (s-2) (s+2) n f ∧
      ∀ t ∈ Icc (s-2) (s+2), 1/t ≤ full s t (f t) ∧ full s t (f t) ≤ p.eval t :=
  contact (sub_pos.mpr hs) ⟨by linarith,by linarith⟩ hd hp (at_cycle hs hc ha hp)

theorem converse (hs : 2 < s) {f : ℝ → ℝ} (hf : Shape (s-2) (s+2) n f) :
    ∃ q : ℝ[X], q.natDegree ≤ n+2 ∧ dominates s q ∧
      ∀ t ∈ Icc (s-2) (s+2), q.eval t = full s t (f t) := by
  have h := Shape.pair (s+1) ⟨by linarith,by linarith⟩ hf
  obtain ⟨q,hq,he⟩ := h.realize
  have h₀ := sub_pos.mpr hs
  refine ⟨q,hq,?_,?_⟩
  · intro t ht
    rw [div_le_iff₀ (h₀.trans_le ht.1),mul_comm,he]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ((one_le_div h₀).mpr ht.1))
      (h.nonneg h₀ t ht))
  · intro t ht
    unfold full
    rw [eq_div_iff (h₀.trans_le ht.1).ne',mul_comm,he]
    ring

theorem six (hs : 2 < s) (hc : s^3-2*s^2-17*s+2=0)
    (ha : pass s p) (hp : dominates s p) (hd : p.natDegree ≤ 6) :
    ∃ u ∈ Icc (s-2) (s+2), ∃ v ∈ Icc (s-2) (s+2),
      ∀ t ∈ Icc (s-2) (s+2),
      full s t ((1-t*(1/u+1/v-t/(u*v)))^2) ≤ p.eval t := by
  obtain ⟨f,hf,he⟩ := cycle (n:=4) hs hc ha hp hd
  cases hf with
  | pair u hu h =>
    cases h with
    | pair v hv h' =>
      cases h'
      refine ⟨u,hu,v,hv,fun t ht => ?_⟩
      rw [show (1-t*(1/u+1/v-t/(u*v)))^2 = (1-t/u)^2*((1-t/v)^2*1) by
        simp only [div_eq_mul_inv,mul_inv_rev]; ring]
      exact (he t ht).2

theorem five (hs : 2 < s) (hc : s^3-2*s^2-17*s+2=0)
    (ha : pass s p) (hp : dominates s p) (hd : p.natDegree ≤ 5) :
    ∃ u ∈ Icc (s-2) (s+2), ∀ t ∈ Icc (s-2) (s+2),
      full s t ((1-t/u)^2*(1-t/(s+2))) ≤ p.eval t := by
  obtain ⟨f,hf,he⟩ := cycle (n:=3) hs hc ha hp hd
  cases hf with
  | pair u hu h =>
    cases h
    exact ⟨u,hu,fun t ht => (he t ht).2⟩

end Clone2.Normal
