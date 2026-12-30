import Bridge

/-!
# Conditional inversion of the measurement probabilities
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
The window belongs to H3 of the minimum-axis reduction.
The Fourier lemmas are reused from Shear.lean.
-/
open private QuquintShear.χ QuquintShear.chi_zero QuquintShear.chi_add
  QuquintShear.star_chi QuquintShear.dot_add_right QuquintShear.parseval_F2 from Shear
namespace QuquintFrame
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
noncomputable section

def freq (f : F2 → ℂ) (v : F2) := ∑ x, f x * ω ^ (dot v x).val
def prob (ψ : F2 → ℂ) (x : F2) : ℂ := ((‖ψ x‖ ^ 2 : ℝ) : ℂ)
def axis (ψ : F2 → ℂ) : ℝ :=
  ∑ v ∈ (univ : Finset F2).erase 0, (‖freq (prob ψ) v‖^2 - 1/26)^2
def window (ψ : F2 → ℂ) : Prop :=
  let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
  let c := C 0
  25 / 24 * (c - 1 / 13) ^ 2 +
    (∑ u ∈ (univ : Finset F2).erase 0, (C u - (1 - c) / 24) ^ 2) < 6 / 105625
def kernel (ψ : F2 → ℂ) : (F2 → ℂ) →ₗ[ℂ] (F2 → ℂ) where
  toFun f u := ∑ x, prob ψ (u - x) * f x
  map_add' f g := by ext1; simp [mul_add,sum_add_distrib]
  map_smul' c f := by ext1; simp [mul_sum,mul_left_comm]

lemma axis_lt (ψ : F2 → ℂ) (hn : IsNormalized ψ) (hw : window ψ) :
    axis ψ < 6/4225 := by
  let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
  let B := ∑ u ∈ (univ : Finset F2).erase 0, (C u - (1 - C 0) / 24) ^ 2
  have hd : axis ψ = 25 * (25 / 24 * (C 0 - 1 / 13) ^ 2 + 2*B / 2) := by
    refine Eq.trans ?_ (QuquintAxis.energy ψ hn).1
    unfold axis
    refine sum_congr rfl fun v _ => ?_
    have hh : freq (prob ψ) v = ∑ x, star (ψ (x+0)) * ω ^ (dot v x).val * ψ x := by
      refine sum_congr rfl fun x _ => ?_
      simp only [prob, add_zero, Complex.star_def]
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    rw [hh]
  change 25 / 24 * (C 0 - 1/13)^2 + B < 6/105625 at hw
  rw [hd]
  linarith only [hw]

lemma freq_neg (ψ : F2 → ℂ) (v : F2) : freq (prob ψ) (-v) = star (freq (prob ψ) v) := by
  unfold freq
  rw [star_sum]
  refine sum_congr rfl fun x _ => ?_
  have h : dot (-v) x = -dot v x := by simp [dot, sum_neg_distrib]
  change prob ψ x * QuquintShear.χ (dot (-v) x) =
    star (prob ψ x * QuquintShear.χ (dot v x))
  rw [h,star_mul,QuquintShear.star_chi]
  simp [prob, mul_comm]

lemma spectrum (ψ : F2 → ℂ) (hn : IsNormalized ψ) (hw : window ψ)
    (v : F2) (hv : v ≠ 0) :
    1/85 < ‖freq (prob ψ) v‖^2 ∧ ‖freq (prob ψ) v‖^2 < 1/15 := by
  have hpair : v ≠ -v := by
    intro e
    apply hv
    funext i
    have h : ∀ a : ZMod 5, a = -a → a = 0 := by decide
    exact h (v i) (congrFun e i)
  let g := fun k => (‖freq (prob ψ) k‖^2 - 1/26)^2
  have hsub : ({v,-v} : Finset F2) ⊆ (univ : Finset F2).erase 0 := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [hv]
  have hs : (∑ k ∈ ({v,-v} : Finset F2), g k) ≤ axis ψ :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  rw [sum_pair hpair] at hs
  simp only [g, freq_neg, norm_star] at hs
  have h := hs.trans_lt (axis_lt ψ hn hw)
  constructor
  · by_contra! e
    nlinarith [sq_nonneg (‖freq (prob ψ) v‖^2 - 1/85)]
  · by_contra! e
    nlinarith [sq_nonneg (‖freq (prob ψ) v‖^2 - 1/15)]

lemma freq_zero (f : F2 → ℂ) : freq f 0 = ∑ x, f x := by simp [freq,dot]

lemma parseval (f : F2 → ℂ) : (∑ v, ‖freq f v‖^2) = 25 * ∑ x, ‖f x‖^2 :=
  QuquintShear.parseval_F2 f

lemma diagonal (ψ f : F2 → ℂ) (v : F2) :
    freq (kernel ψ f) v = freq (prob ψ) v * freq f v := by
  change (∑ u, (∑ x, prob ψ (u-x) * f x) * QuquintShear.χ (dot v u)) = _
  simp only [sum_mul]
  rw [sum_comm, mul_comm, freq, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  unfold freq
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun u => ?_
  have he : QuquintShear.χ (dot v u) =
      QuquintShear.χ (dot v (u-x)) * QuquintShear.χ (dot v x) := by
    rw [← QuquintShear.chi_add, ← QuquintShear.dot_add_right, sub_add_cancel]
  simp only [Equiv.subRight_apply, he]
  unfold QuquintShear.χ
  ring

lemma freq_prob_zero (ψ : F2 → ℂ) (hn : IsNormalized ψ) : freq (prob ψ) 0 = 1 := by
  rw [freq_zero]
  unfold prob
  rw [← Complex.ofReal_sum, show (∑ x, ‖ψ x‖^2) = 1 from hn, Complex.ofReal_one]

theorem frameBounds (ψ : F2 → ℂ) (hn : IsNormalized ψ) (hw : window ψ) (f : F2 → ℂ) :
    let m := ‖∑ x, f x‖^2/25
    let e := (∑ x, ‖f x‖^2) - m
    let t := (∑ u, ‖kernel ψ f u‖^2) - m
    e/85 ≤ t ∧ t ≤ e/15 := by
  intro m e t
  let S := (univ : Finset F2).erase 0
  have a : (∑ v ∈ S, ‖freq f v‖^2) = 25 * e := by
    unfold S
    rw [sum_erase_eq_sub (mem_univ _), parseval, freq_zero]
    unfold e m
    ring
  have b : (∑ v ∈ S, ‖freq (kernel ψ f) v‖^2) = 25 * t := by
    unfold S
    rw [sum_erase_eq_sub (mem_univ _), parseval, diagonal, freq_prob_zero ψ hn, one_mul,
      freq_zero]
    unfold t m
    ring
  have lo : (1/85) * (∑ v ∈ S, ‖freq f v‖^2) ≤ ∑ v ∈ S, ‖freq (kernel ψ f) v‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (spectrum ψ hn hw v (mem_erase.mp hv).1).1.le (sq_nonneg _)
  have hi : (∑ v ∈ S, ‖freq (kernel ψ f) v‖^2) ≤ (1/15) * ∑ v ∈ S, ‖freq f v‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (spectrum ψ hn hw v (mem_erase.mp hv).1).2.le (sq_nonneg _)
  rw [a,b] at lo hi
  constructor <;> linarith only [lo,hi]

theorem invertible (ψ : F2 → ℂ) (hn : IsNormalized ψ) (hw : window ψ) :
    Function.Bijective (kernel ψ) := by
  suffices h : Function.Injective (kernel ψ) from ⟨h, LinearMap.injective_iff_surjective.mp h⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f h
  have b := (frameBounds ψ hn hw f).1
  rw [h] at b
  simp only [Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sum_const_zero] at b
  have he : (∑ x, ‖f x‖^2) = 0 := by
    have nn : (0:ℝ) ≤ ∑ x, ‖f x‖^2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [b,nn,sq_nonneg ‖∑ x, f x‖]
  funext x
  have hx : ‖f x‖^2 = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he x (mem_univ _)
  simpa using hx

theorem recover (ψ : F2 → ℂ) (hn : IsNormalized ψ) (hw : window ψ) (z : F2 → ℂ) :
    ∃! f : F2 → ℂ, ∀ u, ∑ x, prob ψ (u - x) * f x = z u := by
  obtain ⟨f,hf⟩ := (invertible ψ hn hw).2 z
  exact ⟨f, fun u => congrFun hf u, fun g hg => (invertible ψ hn hw).1 ((funext hg).trans hf.symm)⟩

end
end QuquintFrame
