import PeakEnergy

/-!
# R2 compensation from a single line of coherent rectangles
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintDeficit QuquintAlignment
namespace QuquintPeak
noncomputable section

def term (ψ : F2 → ℂ) (u w x : F2) :=
  star (ψ (x+w+u)) * ψ (x+w) * (ψ (x+u) * star (ψ x))

def phaseLine (ψ : F2 → ℂ) (u : F2) : Prop :=
  ∀ w ∈ S, ∃ γ : ℂ, ‖γ‖=1 ∧ ∀ x, Real.sqrt (9/10) * ‖term ψ u w x‖ ≤ (γ * term ψ u w x).re

lemma fromPhase {ψ : F2 → ℂ} {u} (h : phaseLine ψ u) : concentrated ψ u := by
  intro w hw
  obtain ⟨γ,hγ,hp⟩ := h w hw
  let q := term ψ u w
  have leg : Real.sqrt (9/10) * (∑ x, ‖q x‖) ≤ ‖∑ x, q x‖ := by
    have h : Real.sqrt (9/10) * (∑ x, ‖q x‖) ≤ (γ * ∑ x, q x).re := by
      rw [mul_sum,mul_sum,Complex.re_sum]
      exact sum_le_sum fun x _ => hp x
    apply h.trans
    simpa only [norm_mul,hγ,one_mul] using Complex.re_le_norm (γ * ∑ x, q x)
  have hs : (∑ x, ‖q x‖^2) ≤ (∑ x, ‖q x‖)^2 := by
    rw [pow_two (∑ x, ‖q x‖),mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun y => ‖q y‖) (fun y _ => norm_nonneg _) hx) (norm_nonneg _)
  have g := pow_le_pow_left₀ (by positivity) leg 2
  rw [mul_pow,Real.sq_sqrt (by norm_num)] at g
  exact le_trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 9/10)) g

theorem sectors (ψ : F2 → ℂ) (hn : IsNormalized ψ) {u} (hu : u ≠ 0)
    (h₁ : phaseLine ψ u) (h₂ : phaseLine ψ (u+u)) :
    49/625 + 1/50000 ≤ purity ψ :=
  of_cpeaks ψ hn u hu (fromPhase h₁) (fromPhase h₂)

lemma rowPhase (m : F2 → ℝ) (hm : ∀ x, 0 ≤ m x)
    (p : ZMod 5 → ℂ) (h : ∀ j, ‖p j‖ = 1)
    (ψ : F2 → ℂ) (hp : ∀ x, ψ x = (m x:ℂ) * p (x 0))
    (u : F2) (hu : u 0 = 0) : phaseLine ψ u := by
  intro w _
  refine ⟨1,norm_one,fun x => ?_⟩
  have e (j) : p j * star (p j) = 1 := by rw [Complex.star_def,Complex.mul_conj',h]; simp
  let t := m (x+w+u)*m (x+w)*m (x+u)*m x
  have ht : 0 ≤ t := mul_nonneg (mul_nonneg (mul_nonneg (hm _) (hm _)) (hm _)) (hm _)
  have hx : term ψ u w x = (t : ℂ) := by
    unfold term t
    simp only [hp,Pi.add_apply,hu,add_zero,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]
    have e1 := e (x 0+w 0)
    have e2 := e (x 0)
    rw [Complex.star_def] at e1 e2
    conv_rhs =>
      rw [← one_mul (((m (x+w+u):ℂ)*_)*_*_),← e1,← one_mul ((p _ * _) * _),← e2]
    ring
  rw [hx,one_mul,Complex.norm_real,Real.norm_of_nonneg ht,Complex.ofReal_re]
  exact mul_le_of_le_one_left ht (Real.sqrt_le_iff.mpr (by norm_num))

theorem arbitrary_rows (m : F2 → ℝ) (hm : ∀ x, 0 ≤ m x)
    (p : ZMod 5 → ℂ) (h : ∀ j, ‖p j‖ = 1)
    (ψ : F2 → ℂ) (hn : IsNormalized ψ) (hp : ∀ x, ψ x = (m x:ℂ) * p (x 0)) :
    49/625+1/50000 ≤ purity ψ :=
  sectors ψ hn (u := ![0,1]) (by decide) (rowPhase m hm p h ψ hp _ (by decide))
    (rowPhase m hm p h ψ hp _ (by decide))

end
end QuquintPeak
