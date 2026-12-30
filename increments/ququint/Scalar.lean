import Coarse

/-!
# A single measured scalar can suffice for compensation even without recovery
Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6).
-/
namespace QuquintCoarse
open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintDeficit QuquintHalf Finset QuquintAlignment

private theorem totalCap (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    (∑ x ∈ S, row ψ x) ≤ 25*(purity ψ - 49/625) + 24/625 := by
  rw [← decomposition ψ hn,add_assoc,halves]
  exact le_add_of_nonneg_left (show 0 ≤ zeroCost ψ from sum_nonneg (fun v _ => sq_nonneg _))

private theorem rowCap (ψ : F2 → ℂ) (u : F2) (hu : u ≠ 0) :
    row ψ u ≤ ∑ x ∈ S, row ψ x := by
  apply single_le_sum (f := row ψ)
  · intro x _
    exact sum_nonneg (fun v _ => sq_nonneg _)
  · exact mem_erase.mpr ⟨hu,mem_univ u⟩

theorem onePower (ψ : F2 → ℂ) (hn : IsNormalized ψ) (u v : F2) (hu : u ≠ 0)
    (ha : 6/25 ≤ power ψ u v) : 49/625 + 1/15625 ≤ purity ψ := by
  have h1 : (power ψ u v - 1/25)^2 ≤ row ψ u :=
    single_le_sum (f := fun w => (power ψ u w - 1/25)^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have h2 := (rowCap ψ u hu).trans (totalCap ψ hn)
  nlinarith only [h1,h2,ha,sq_nonneg (power ψ u v - 6/25)]

def e : F2 := ![0,1]

lemma readout (z : F2 → ℤ) (u : F2) :
    power (state z) u 0 = (((∑ x, z (x+u)*z x : ℤ):ℝ)/291)^2 := by
  have f (x) : star (state z (x+u)) * ω ^ (dot 0 x).val * state z x =
      (star h * h) * ((z (x+u)*z x : ℤ):ℂ) := by
    simp only [dot,Pi.zero_apply,zero_mul,sum_const_zero,ZMod.val_zero,pow_zero,mul_one,
      state,star_mul,star_intCast,Int.cast_mul]
    ring
  unfold power
  simp_rw [f]
  rw [← mul_sum,← Int.cast_sum,norm_mul,mul_pow,norm_mul,mul_pow,norm_star,scale,isq]
  push_cast
  ring

theorem shared_value :
    power plus e 0 = (179/291)^2 ∧ power minus e 0 = (179/291)^2 := by
  have he : e ∈ axes := by decide
  rw [← samePower e (Or.inl he) 0]
  have h : (∑ x, values 4 (x+e)*values 4 x) = 179 := by decide +kernel
  rw [plus,readout,h]
  norm_num

theorem scalar_completions (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (h : power ψ e 0 = power plus e 0) :
    let c := C ψ 0
    13/12*(c-1/25)*(37/325-c) + 1/15625 ≤ V ψ + off ψ := by
  intro c
  have hx := onePower ψ hn e 0 (by decide) (by rw [h,shared_value.1]; norm_num)
  unfold c
  linarith only [hx,formula ψ hn]
end QuquintCoarse
