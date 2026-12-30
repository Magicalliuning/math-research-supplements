import PhaseArc

/-!
# A sector test on just two generating translations
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy
open private QuquintShear.χ QuquintShear.chi_add QuquintShear.norm_chi
  QuquintShear.chi_zero QuquintShear.star_chi QuquintShear.dot_sub_right from Shear
namespace QuquintAlignment
noncomputable section

def aligns (ξ : F2 → ℂ) (u : F2) (t : ℝ) : Prop :=
  ∃ (v : F2) (γ : ℂ), ‖γ‖ = 1 ∧ ∀ x,
    t ≤ (γ * (star (ξ (x+u)) * ω ^ (dot v x).val * ξ x)).re

private lemma unitProduct {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def,Complex.mul_conj',hz]
  simp

private lemma doubleCos {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) (a : t ≤ z.re) (b : t ≤ w.re) :
    2*t^2-1 ≤ (z*w).re := by
  have h (q : ℂ) (hq : ‖q‖ = 1) : q.re^2 + q.im^2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,hq,one_pow]
  have e := mul_le_mul a b ht (ht.trans a)
  rw [Complex.mul_re]
  nlinarith only [h z hz,h w hw,e,pow_le_pow_left₀ ht a 2,
    pow_le_pow_left₀ ht b 2,sq_nonneg (z.im-w.im)]

private lemma char_add (a b x : F2) :
    QuquintShear.χ (dot (a+b) x) =
      QuquintShear.χ (dot a x) * QuquintShear.χ (dot b x) := by
  rw [← QuquintShear.chi_add]
  simp [dot,add_mul,Finset.sum_add_distrib]

lemma reverse {ξ u t} (h : aligns ξ u t) : aligns ξ (-u) t := by
  obtain ⟨v,γ,hγ,h⟩ := h
  refine ⟨-v,star γ * QuquintShear.χ (dot v u),?_,?_⟩
  · rw [norm_mul,norm_star,hγ,QuquintShear.norm_chi,one_mul]
  · intro x
    have e : -dot v (x-u) = dot v u + dot (-v) x := by
      rw [QuquintShear.dot_sub_right]
      simp [dot,Finset.sum_neg_distrib]
      abel
    have id :
        star (γ * (star (ξ (x-u+u)) * QuquintShear.χ (dot v (x-u)) * ξ (x-u))) =
        star γ * QuquintShear.χ (dot v u) *
          (star (ξ (x + -u)) * QuquintShear.χ (dot (-v) x) * ξ x) := by
      rw [sub_add_cancel,← sub_eq_add_neg,star_mul,star_mul,star_mul,star_star,
        QuquintShear.star_chi,e,QuquintShear.chi_add]
      ring
    change t ≤ (star γ * QuquintShear.χ (dot v u) *
          (star (ξ (x + -u)) * QuquintShear.χ (dot (-v) x) * ξ x)).re
    rw [← id,Complex.star_def,Complex.conj_re]
    exact h _

lemma compose {ξ : F2 → ℂ} (hn : ∀ x, ‖ξ x‖ = 1) {u v : F2} {t : ℝ} (ht : 0 ≤ t)
    (hu : aligns ξ u t) (hv : aligns ξ v t) : aligns ξ (u+v) (2*t^2-1) := by
  obtain ⟨a,γ,hγ,h⟩ := hu
  obtain ⟨b,δ,hδ,g⟩ := hv
  refine ⟨a+b,γ * δ * QuquintShear.χ (dot b u),?_,?_⟩
  · rw [norm_mul,norm_mul,hγ,hδ,QuquintShear.norm_chi,one_mul,one_mul]
  · intro x
    let Z := γ * (star (ξ (x+u)) * QuquintShear.χ (dot a x) * ξ x)
    let W := δ * (star (ξ (x+u+v)) * QuquintShear.χ (dot b (x+u)) * ξ (x+u))
    have hz : ‖Z‖ = 1 := by simp [Z,hγ,hn,QuquintShear.norm_chi]
    have hw : ‖W‖ = 1 := by simp [W,hδ,hn,QuquintShear.norm_chi]
    have eq : Z*W = γ * δ * QuquintShear.χ (dot b u) *
        (star (ξ (x+(u+v))) * QuquintShear.χ (dot (a+b) x) * ξ x) := by
      unfold Z W
      rw [← add_assoc x, char_add, show dot b (x+u) = dot b x + dot b u by
        simp [dot,mul_add,Finset.sum_add_distrib], QuquintShear.chi_add]
      conv_rhs => rw [← one_mul (γ * δ * _ * _), ← unitProduct (hn (x+u))]
      ring
    have f := doubleCos hz hw ht (h x) (g (x+u))
    rw [eq] at f
    exact f

def e (i : Fin 2) : F2 := fun j => if i=j then 1 else 0
def high := Real.sqrt ((1+Real.sqrt ((1+Real.sqrt (1/2))/2))/2)
def middle := Real.sqrt ((1+Real.sqrt (1/2))/2)

lemma extend {ξ : F2 → ℂ} (hn : ∀ x, ‖ξ x‖ = 1)
    (gen : ∀ i, aligns ξ (e i) high) (u : F2) : aligns ξ u (Real.sqrt (1/2)) := by
  have step : 2*high^2 - 1 = middle := by
    unfold high middle
    rw [Real.sq_sqrt (by positivity)]
    ring
  have step' : 2*middle^2-1 = Real.sqrt (1/2) := by
    unfold middle
    rw [Real.sq_sqrt (by positivity)]
    ring
  have h0 : aligns ξ 0 high := by
    refine ⟨0,1,by simp,fun x => ?_⟩
    have ha : high ≤ 1 := by
      have hb : Real.sqrt (1/2) ≤ 1 := (Real.sqrt_le_iff).mpr (by norm_num)
      have hc : middle ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
      exact (Real.sqrt_le_iff).mpr ⟨by norm_num,by unfold middle at hc; linarith⟩
    rw [add_zero,show dot 0 x = 0 by simp [dot], ZMod.val_zero,pow_zero,mul_one,
      one_mul,mul_comm,unitProduct (hn x),Complex.one_re]
    exact ha
  have hh (i : Fin 2) : ∀ k : ZMod 5, aligns ξ (fun j => if i=j then k else 0) middle := by
    intro k
    have hc {a b} (h₁ : aligns ξ a high) (h₂ : aligns ξ b high) : aligns ξ (a+b) middle :=
      step ▸ compose hn (by unfold high; positivity) h₁ h₂
    have sel : ∀ c : ZMod 5, c = 0 ∨ c = 1 ∨ c = -1 ∨ c = 1+1 ∨ c = -1 + -1 := by decide
    rcases sel k with rfl|rfl|rfl|rfl|rfl
    · convert hc h0 h0 using 1
      funext j; simp
    · convert hc (gen i) h0 using 1
      rw [add_zero]; rfl
    · convert hc (reverse (gen i)) h0 using 1
      funext j
      by_cases h : i=j <;> simp [e,h]
    · convert hc (gen i) (gen i) using 1
      funext j
      by_cases h : i=j <;> simp [e,h]
    · convert hc (reverse (gen i)) (reverse (gen i)) using 1
      funext j
      by_cases h : i=j <;> simp [e,h]
  have r := compose hn (by unfold middle; positivity) (hh 0 (u 0)) (hh 1 (u 1))
  rw [step'] at r
  convert r using 1
  funext i
  fin_cases i <;> simp

theorem generatorBound (ψ ξ : F2 → ℂ) (hn : IsNormalized ψ)
    (phase : ∀ x, ψ x = (‖ψ x‖ : ℂ) * ξ x) (unit : ∀ x, ‖ξ x‖ = 1)
    (gen : ∀ i, aligns ξ (e i) high) :
    49/625 + 1519439/39936000000 ≤ purity ψ := by
  apply sectors ψ hn
  intro u _
  obtain ⟨v,γ,hγ,h⟩ := extend unit gen u
  refine ⟨v,γ,hγ,fun x => ?_⟩
  have eq : γ * (star (ψ (x+u)) * ω ^ (dot v x).val * ψ x) =
      (γ * (star (ξ (x+u)) * ω ^ (dot v x).val * ξ x)) *
        ((‖ψ (x+u)‖ * ‖ψ x‖ : ℝ) : ℂ) := by
    conv_lhs => rw [phase (x+u),phase x,star_mul,Complex.star_def,Complex.conj_ofReal]
    rw [Complex.star_def,Complex.ofReal_mul]
    ring
  rw [eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right (h x) (by positivity)
end
end QuquintAlignment
