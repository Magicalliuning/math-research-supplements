import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A two-column feasibility test. The index set need not be finite.
All tests use the same nonnegative weights, not both zero. -/
noncomputable section
open Set
namespace Qutrit.CommonList
variable {ι : Type*}

def Pairs (S : Set ι) (f g : ι → ℝ) : Prop :=
  (∀ i ∈ S, 0 ≤ f i ∨ 0 ≤ g i) ∧
  ∀ i ∈ S, ∀ j ∈ S, f i < 0 → g j < 0 → f i * g j ≤ g i * f j

def Weights (S : Set ι) (f g : ι → ℝ) : Prop :=
  ∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ 0 < a+c ∧ ∀ i ∈ S, 0 ≤ a*f i + c*g i

theorem Weights.pairs {S : Set ι} {f g : ι → ℝ} (h : Weights S f g) : Pairs S f g := by
  obtain ⟨a,c,ha,hc,hp,hb⟩ := h
  have hs (i : ι) (hi : i ∈ S) : 0 ≤ f i ∨ 0 ≤ g i := by
    by_contra! hn
    have hf := mul_nonpos_of_nonneg_of_nonpos ha hn.1.le
    have hg := mul_nonpos_of_nonneg_of_nonpos hc hn.2.le
    rcases ha.eq_or_lt with hz|h₁
    · have hc' : 0 < c := by linarith
      exact (not_lt_of_ge (hb i hi)) (add_neg_of_nonpos_of_neg hf (mul_neg_of_pos_of_neg hc' hn.2))
    · exact (not_lt_of_ge (hb i hi)) (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h₁ hn.1) hg)
  refine ⟨hs,?_⟩
  intro i hi j hj hf hg
  have hgi := (hs i hi).resolve_left (not_le.mpr hf)
  have ha' : 0 < a := by
    rcases ha.eq_or_lt with hz|h₁
    · have hc' : 0 < c := by linarith
      have hh := hb j hj
      rw [← hz,zero_mul,zero_add] at hh
      exact False.elim ((mul_neg_of_pos_of_neg hc' hg).not_ge hh)
    · exact h₁
  apply le_of_mul_le_mul_left _ ha'
  linear_combination mul_nonneg (neg_nonneg.mpr hg.le) (hb i hi) +
    mul_nonneg hgi (hb j hj)

theorem Pairs.weights {S : Set ι} {f g : ι → ℝ} (h : Pairs S f g) : Weights S f g := by
  by_cases hf : ∀ i ∈ S, 0 ≤ f i
  · exact ⟨1,0,zero_le_one,le_rfl,by norm_num,fun i hi => by simpa using hf i hi⟩
  by_cases hg : ∀ i ∈ S, 0 ≤ g i
  · exact ⟨0,1,le_rfl,zero_le_one,by norm_num,fun i hi => by simpa using hg i hi⟩
  push Not at hf hg
  obtain ⟨u,hu,hfu⟩ := hf
  obtain ⟨v,hv,hgv⟩ := hg
  let L : Set ℝ := {r | ∃ j ∈ S, g j < 0 ∧ r = (-g j)/f j}
  have hvL : -g v / f v ∈ L := ⟨v,hv,hgv,rfl⟩
  have hfpos (j : ι) (hj : j ∈ S) (hgj : g j < 0) : 0 < f j := by
    have he := h.2 u hu j hj hfu hgj
    have hp := (mul_pos_of_neg_of_neg hfu hgj).trans_le he
    exact pos_of_mul_pos_right hp ((h.1 u hu).resolve_left (not_le.mpr hfu))
  have hupp (i : ι) (hi : i ∈ S) (hfi : f i < 0) : g i / (-f i) ∈ upperBounds L := by
    rintro r ⟨j,hj,hgj,rfl⟩
    apply (div_le_div_iff₀ (hfpos j hj hgj) (neg_pos.mpr hfi)).mpr
    rw [neg_mul_neg, mul_comm (g j)]
    exact h.2 i hi j hj hfi hgj
  have hbd : BddAbove L := ⟨_,hupp u hu hfu⟩
  have ha := (div_pos (neg_pos.mpr hgv) (hfpos v hv hgv)).trans_le (le_csSup hbd hvL)
  refine ⟨sSup L,1,ha.le,zero_le_one,by linarith,?_⟩
  intro i hi
  rw [one_mul]
  rcases lt_or_ge (f i) 0 with hfi|hfi
  · have hb := csSup_le (show L.Nonempty from ⟨_,hvL⟩) (hupp i hi hfi)
    linarith only [(le_div_iff₀ (neg_pos.mpr hfi)).mp hb]
  rcases lt_or_ge (g i) 0 with hgi|hgi
  · have hb := le_csSup hbd (show -g i / f i ∈ L from ⟨i,hi,hgi,rfl⟩)
    linarith only [(div_le_iff₀ (hfpos i hi hgi)).mp hb]
  exact add_nonneg (mul_nonneg ha.le hfi) hgi

theorem weights_iff (S : Set ι) (f g : ι → ℝ) : Weights S f g ↔ Pairs S f g :=
  ⟨Weights.pairs,Pairs.weights⟩

#print axioms weights_iff
end Qutrit.CommonList
