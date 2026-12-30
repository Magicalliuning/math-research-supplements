import TwoWeights
import ListChart

/-! A bounded three-variable polynomial criterion for simultaneous
admissibility. Each selected pair of directions uses a common mixture
for all gaps. Pairwise comparisons eliminate that mixture variable. -/
noncomputable section
open Set
open scoped Real
namespace Qutrit.CommonList

def marginAt (d e : Fin 9) (b : Fees) (p : Triple) : Fees :=
  fun i => charge d e p i - mass p * b i

def Section (S : Mask) (b : Fees) (v w r : ℝ) : Prop :=
  Chart v w r ∧
  Pairs S (marginAt 5 6 b (dir v w)) (marginAt 6 5 b (dir r (2*v*r-w)))

theorem weights_of_factor {S : Mask} {b : Fees} {p q : Triple} {a c : ℝ}
    (hm : mass (a • p) + mass (c • q) = 1)
    (hb : ∀ i ∈ S, b i ≤ score (a • p,c • q) i) :
    Weights S (marginAt 5 6 b p) (marginAt 6 5 b q) := by
  rw [mass_scale,mass_scale] at hm
  refine ⟨a^2,c^2,sq_nonneg _,sq_nonneg _,?_,?_⟩
  · by_contra! h
    have h₀ : a^2 = 0 := by linarith [sq_nonneg a,sq_nonneg c]
    have h₁ : c^2 = 0 := by linarith [sq_nonneg a,sq_nonneg c]
    rw [h₀,h₁,zero_mul,zero_mul,zero_add] at hm
    exact zero_ne_one hm
  intro i hi
  have h := hb i hi
  simp only [score,Pi.add_apply,charge_scale] at h
  unfold marginAt
  linear_combination h + b i * hm

theorem accept_weights {S : Mask} {b : Fees} {p q : Triple}
    (hp : 1 ≤ mass p) (hq : 1 ≤ mass q)
    (h : Weights S (marginAt 5 6 b p) (marginAt 6 5 b q)) : ValidOn S b := by
  obtain ⟨a,c,ha,hc,hpos,hw⟩ := h
  let D := a*mass p+c*mass q
  have hd : 0 < D := hpos.trans_le
    (add_le_add (le_mul_of_one_le_right ha hp) (le_mul_of_one_le_right hc hq))
  apply (exact_dual S b).mpr
  refine ⟨(√(a/D) • p,√(c/D) • q),?_,?_⟩
  · change mass _ + mass _ = _
    rw [mass_scale,mass_scale,Real.sq_sqrt (div_nonneg ha hd.le),
      Real.sq_sqrt (div_nonneg hc hd.le),div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    exact div_self hd.ne'
  intro i hi
  simp only [score,Pi.add_apply,charge_scale,Real.sq_sqrt (div_nonneg ha hd.le),
    Real.sq_sqrt (div_nonneg hc hd.le),div_mul_eq_mul_div,← add_div]
  apply (le_div_iff₀ hd).mpr
  have hi' := hw i hi
  unfold marginAt at hi'
  unfold D
  linear_combination hi'

/-- All directions lie in the unit cube, including certificates
supported by only one pencil. No mixture parameter remains. -/
theorem three_variable (S : Mask) (b : Fees) :
    ValidOn S b ↔ ∃ v w r : ℝ, Section S b v w r := by
  constructor
  · intro h
    obtain ⟨p,q,hc,hm,hb⟩ := (balanced_dual S b).mp h
    obtain ⟨v,w,r,hc',hp,hq⟩ := factor_chart hc hm
    refine ⟨v,w,r,hc',Weights.pairs ?_⟩
    rw [hp,hq] at hm hb
    exact weights_of_factor hm hb
  · rintro ⟨v,w,r,_,h⟩
    apply accept_weights _ _ (Pairs.weights h)
    · rw [dir_mass]; linarith [sq_nonneg v,sq_nonneg w]
    · rw [dir_mass]; linarith [sq_nonneg r,sq_nonneg (2*v*r-w)]

theorem chart_box {S : Mask} {b : Fees} {v w r : ℝ} (h : Section S b v w r) :
    v ∈ Icc (0:ℝ) 1 ∧ w ∈ Icc (0:ℝ) 1 ∧ r ∈ Icc (0:ℝ) 1 := by
  obtain ⟨⟨⟨h₀,h₁,h₂⟩,⟨h₃,h₄,h₅⟩,_⟩,_⟩ := h
  exact ⟨⟨h₀.trans h₁,h₂⟩,⟨h₀,h₁.trans h₂⟩,h₃.trans h₄,h₅⟩

theorem fail_three {S : Mask} {b : Fees} (h : ∀ v w r, ¬ Section S b v w r) :
    ∃ x : Spec, Feasible x ∧ usesGaps S x ∧ 0 < x 8 ∧ x 8 < bill b x := by
  apply return_spectrum
  intro he
  obtain ⟨v,w,r,h'⟩ := (three_variable S b).mp (envelope_valid he)
  exact h v w r h'

#print axioms weights_of_factor
#print axioms accept_weights
#print axioms three_variable
#print axioms chart_box
#print axioms fail_three
end Qutrit.CommonList
