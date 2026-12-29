import FourShifts
import Generators
open private QuquintAlignment.unitProduct from Generators

/-!
# Complex row weights with arbitrary nonnegative entries along each row
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
-/
namespace QuquintAlignment
open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintDeficit QuquintHalf Finset
noncomputable section

def normal (u : F2) (x : F2) : ZMod 5 := u 0 * x 1 - u 1 * x 0

lemma normalAdd (u x y) : normal u (x+y) = normal u x + normal u y := by
  simp [normal]
  ring

lemma normalSize {u} (h : u ≠ (0 : F2)) : (ray (normal u)).card = 4 := by
  revert u
  decide +kernel

lemma normalLine {u} (h : u ≠ (0 : F2)) (v : F2) (hv : v ∈ ray (normal u)) :
    v = u ∨ v = -u ∨ v = u+u ∨ v = -(u+u) := by
  have t : ∀ a b : F2, a ≠ 0 → b ≠ 0 → normal a b = 0 →
      b = a ∨ b = -a ∨ b = a+a ∨ b = -(a+a) := by decide +kernel
  exact t u v h (mem_erase.mp (mem_filter.mp hv).1).1 (mem_filter.mp hv).2

theorem one_generator (ψ ξ : F2 → ℂ) (hn : IsNormalized ψ) (hw : QuquintFrame.window ψ)
    (phase : ∀ x, ψ x = (‖ψ x‖ : ℂ) * ξ x) (unit : ∀ x, ‖ξ x‖ = 1)
    (u : F2) (hu : u ≠ 0) (he : aligns ξ u (999/1000)) :
    49/625+1/50000 ≤ purity ψ := by
  apply singleLine ψ hn hw (normal u) (normalAdd u) (normalSize hu)
  apply fromSector (by norm_num)
  intro v hv
  have k : Real.sqrt (49/50) ≤ 2*(999/1000)^2 - 1 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have step : aligns ξ (u+u) (2*(999/1000)^2-1) :=
    compose unit (by norm_num) he he
  have g : aligns ξ v (Real.sqrt (49/50)) := by
    have weaken (d) (s t : ℝ) (h : aligns ξ d s) (le : t ≤ s) : aligns ξ d t := by
      obtain ⟨a,b,e,f⟩ := h
      exact ⟨a,b,e,fun x => le.trans (f x)⟩
    rcases normalLine hu v hv with rfl|rfl|rfl|rfl
    · exact weaken _ _ _ he (by linarith)
    · exact weaken _ _ _ (reverse he) (by linarith)
    · exact weaken _ _ _ step k
    · exact weaken _ _ _ (reverse step) k
  obtain ⟨a,γ,hγ,h⟩ := g
  refine ⟨a,γ,hγ,fun x => ?_⟩
  have eq : γ * (star (ψ (x+v)) * ω ^ (dot a x).val * ψ x) =
      (γ * (star (ξ (x+v)) * ω ^ (dot a x).val * ξ x)) *
        ((‖ψ (x+v)‖ * ‖ψ x‖ : ℝ) : ℂ) := by
    conv_lhs => rw [phase (x+v),phase x,star_mul,Complex.star_def,Complex.conj_ofReal]
    rw [Complex.star_def,Complex.ofReal_mul]
    ring
  rw [eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right (h x) (by positivity)

theorem arbitrary_rows (m : F2 → ℝ) (hm : ∀ x, 0 ≤ m x)
    (p : ZMod 5 → ℂ) (h : ∀ j, ‖p j‖ = 1)
    (ψ : F2 → ℂ) (hn : IsNormalized ψ) (hw : QuquintFrame.window ψ)
    (hp : ∀ x, ψ x = (m x:ℂ) * p (x 0)) :
    49/625+1/50000 ≤ purity ψ := by
  apply one_generator ψ (fun x => p (x 0)) hn hw _ (fun x => h _) ![0,1] (by decide)
  · refine ⟨0,1,by simp,fun x => ?_⟩
    have hi : (x+![0,1] : F2) 0 = x 0 := by simp
    dsimp only
    rw [hi,show dot 0 x = 0 by simp [dot],ZMod.val_zero,pow_zero,mul_one,one_mul,
      mul_comm,QuquintAlignment.unitProduct (h _),Complex.one_re]
    norm_num
  · intro x
    rw [hp,norm_mul,h,Complex.norm_real,Real.norm_of_nonneg (hm _),mul_one]
end
end QuquintAlignment
