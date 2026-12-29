import OriginFamily
import Stability

/-!
# A uniform tube about the full one-parameter family
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintStability
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset QuquintMinimum
open QuquintCoarse
noncomputable section

theorem transfer_magnitudes (m : F2 → ℝ) (hm : ∀ x, 0 ≤ m x)
    (hn : (∑ x, m x ^ 2) = 1)
    (a : ℝ) (bound : ∀ y : F2 → ℂ, (∀ x, ‖y x‖ = m x) → a ≤ purity y)
    (ψ : F2 → ℂ) (hψ : IsNormalized ψ) (t : ℝ) (ht : 0 < t) :
    t*(a-1/13) ≤ (t+1)*(t*(purity ψ-1/13) + 16*∑ x, (m x-‖ψ x‖)^2) := by
  let p := fun x => if ψ x = 0 then (1:ℂ) else ψ x / (‖ψ x‖:ℂ)
  have hp (x) : ‖p x‖ = 1 := by
    by_cases e : ψ x = 0
    · simp [p,e]
    · simp only [p,if_neg e,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr e)]
  have he (x) : (‖ψ x‖:ℂ)*p x = ψ x := by
    by_cases e : ψ x = 0
    · simp [e]
    · simp only [p,if_neg e,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr e))]
  let y := fun x => (m x:ℂ)*p x
  have mh (x) : ‖y x‖ = m x := by
    unfold y
    rw [norm_mul,hp,Complex.norm_real,Real.norm_of_nonneg (hm _),mul_one]
  have hy : IsNormalized y := by unfold IsNormalized; simp_rw [mh]; exact hn
  have hyb : a ≤ purity y := bound y mh
  have hd : QuquintMinimum.mass (y-ψ) = ∑ x, (m x-‖ψ x‖)^2 := by
    refine sum_congr rfl fun x _ => ?_
    have hh : (y-ψ) x = ((m x-‖ψ x‖:ℝ):ℂ) * p x := by
      rw [Pi.sub_apply, Complex.ofReal_sub,sub_mul,he]
    rw [hh,norm_mul,hp,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have e := QuquintStability.transfer y ψ hy hψ t ht
  rw [hd] at e
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hyb _) ht.le) e

theorem family_ball (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (m : F2 → ℝ) (hm : ∀ x, 0 ≤ m x) (hn : (∑ x, m x ^ 2) = 1)
    (s : ℝ) (hs : 0 ≤ s) (he : ∀ x : F2, x ≠ 0 → m x = s * ‖plus x‖)
    (hd : (∑ x, (m x-‖ψ x‖)^2) ≤ (1/100000 : ℝ)^2) :
    49/625 + 9/10000000 < purity ψ := by
  have g (y : F2 → ℂ) (hy : ∀ x, ‖y x‖ = m x) :
      49/625+1/250000 ≤ purity y := by
    have n : IsNormalized y := by unfold IsNormalized; simp_rw [hy]; exact hn
    exact (QuquintSOS.main y n s hs (fun x hx => (hy x).trans (he x hx))).le
  have h := transfer_magnitudes m hm hn _ g ψ hψ (1/1000) (by norm_num)
  linarith only [hd,h]
end
end QuquintStability
