import Global
import Frame

/-!
# An attained normalized minimum in the selected basis
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
open private OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1.minimizeAxis
  OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1.spread from Reduction
namespace QuquintMinimum
noncomputable section

def mass (ψ : F2 → ℂ) : ℝ := ∑ x, ‖ψ x‖ ^ 2

def W (ψ : F2 → ℂ) (u v : F2) : ℝ :=
  (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2 - 1 / 26) ^ 2

def total (ψ : F2 → ℂ) : ℝ := (∑ u, ∑ v, W ψ u v) - W ψ 0 0

def axis (ψ : F2 → ℂ) : ℝ := ∑ v ∈ (univ : Finset F2).erase 0, W ψ 0 v

def sym (Q : F2 → F2) : Prop := Q 0 = 0 ∧ ∀ x y, dot (Q x) y = dot (Q y) x

structure Selected (ψ : F2 → ℂ) : Prop where
  unit : IsNormalized ψ
  below : purity ψ < 49/625
  least : ∀ z, purity ψ * mass z ^ 4 ≤ purity z
  small : QuquintFrame.window ψ
  graph : ∀ Q, sym Q → axis ψ ≤ ∑ v ∈ (univ : Finset F2).erase 0, W ψ v (Q v)
  twice : ∀ Q R, sym Q → sym R → axis ψ ≤
    ∑ v ∈ (univ : Finset F2).erase 0, W ψ (Q v) (R (Q v) - v)

lemma total_eq (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    total ψ = 12/325 + 25 * (purity ψ - 49/625) := by
  unfold total W
  have h := (QuquintAxis.energy ψ hn).2
  dsimp only at h
  rw [h, QuquintGlobal.formula ψ hn]
  ring

lemma compact : IsCompact {ψ | IsNormalized ψ} := by
  refine (isCompact_closedBall (0 : F2 → ℂ) 1).of_isClosed_subset ?_ ?_
  · exact isClosed_eq (f := mass) (g := fun _ => 1) (by unfold mass; fun_prop) continuous_const
  · intro ψ hn
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro x
    have h : ‖ψ x‖ ^ 2 ≤ 1 :=
      (single_le_sum (f := fun y => ‖ψ y‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)).trans_eq hn
    nlinarith [norm_nonneg (ψ x)]

lemma scaled (a : ℂ) (z : F2 → ℂ) : purity (fun x => a * z x) = ‖a‖ ^ 8 * purity z := by
  have e (u v : F2) : (∑ x, star (a*z (x+u)) * ω ^ (dot v x).val * (a*z x)) =
      star a * a * (∑ x, star (z (x+u)) * ω ^ (dot v x).val * z x) := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [star_mul]; ring
  unfold purity
  simp_rw [e,norm_mul,norm_star,mul_pow]
  simp only [← mul_sum]
  ring

lemma homogeneous (ψ : F2 → ℂ)
    (h : ∀ z, IsNormalized z → purity ψ ≤ purity z) :
    ∀ z, purity ψ * mass z ^ 4 ≤ purity z := by
  intro z
  have h0 : 0 ≤ mass z := by unfold mass; positivity
  rcases h0.eq_or_lt with he | hp
  · rw [← he]
    unfold purity
    norm_num
    positivity
  let a : ℂ := (↑(Real.sqrt (mass z)) : ℂ)⁻¹
  have ha : ‖a‖ ^ 2 * mass z = 1 := by
    simp only [a,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt h0, inv_mul_cancel₀ hp.ne']
  have hn : IsNormalized (fun x => a*z x) := by
    unfold IsNormalized
    simp only [norm_mul,mul_pow, ← mul_sum]
    exact ha
  have hh := h _ hn
  rw [scaled] at hh
  apply (mul_le_mul_of_nonneg_right hh (show 0 ≤ mass z ^ 4 by positivity)).trans_eq
  calc
    _ = (‖a‖^2 * mass z)^4 * purity z := by ring
    _ = _ := by rw [ha,one_pow,one_mul]

theorem select (z : F2 → ℂ) (hz : IsNormalized z) (bad : purity z < 49/625) :
    ∃ ψ, Selected ψ := by
  have hc : Continuous purity := by unfold purity; fun_prop
  obtain ⟨x,hx,hmin⟩ := compact.exists_isMinOn ⟨z,hz⟩ hc.continuousOn
  obtain ⟨ψ,hn,ht,h₁,h₂⟩ :=
    OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1.minimizeAxis
      W QuquintShear.shear x hx
  change total ψ = total x at ht
  rw [total_eq ψ hn,total_eq x hx] at ht
  have he : purity ψ = purity x := by linarith
  have hb : purity ψ < 49/625 := by rw [he]; exact (hmin hz).trans_lt bad
  refine ⟨ψ,hn,hb,homogeneous ψ (fun y hy => he.trans_le (hmin hy)),?_,h₁,h₂⟩
  have hs : 26 * axis ψ ≤ total ψ :=
    OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1.spread (W ψ) h₁
  rw [total_eq ψ hn] at hs
  have hA : axis ψ < 6/4225 := by linarith
  unfold axis W at hA
  have heq := (QuquintAxis.energy ψ hn).1
  dsimp only at heq
  rw [heq] at hA
  unfold QuquintFrame.window
  dsimp only
  linarith only [hA]

theorem exact :
    (∀ ψ, IsNormalized ψ → (49/625 : ℝ) ≤ purity ψ) ↔ ¬ ∃ ψ, Selected ψ := by
  constructor
  · rintro h ⟨ψ,hs⟩
    exact hs.below.not_ge (h ψ hs.unit)
  · intro h ψ hn
    exact le_of_not_gt fun bad => h (select ψ hn bad)
end
end QuquintMinimum
