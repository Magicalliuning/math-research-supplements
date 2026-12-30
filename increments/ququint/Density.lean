import Extremal

/-!
Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
An open window can be retained under a support-filling perturbation.
The perturbed vector need not minimize purity.
-/
namespace QuquintCycle
open OMA.S_two_ququint_maximal_stabilizer_entropy QuquintMinimum
open Filter Topology Finset
noncomputable section

def score (ψ : F2 → ℂ) :=
  let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
  let c := C 0
  25 / 24 * (c - 1 / 13) ^ 2 +
    (∑ u ∈ (univ : Finset F2).erase 0, (C u - (1 - c) / 24) ^ 2)

theorem fill (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hw : QuquintFrame.window ψ) (hb : purity ψ < 49/625) :
    ∃ z, IsNormalized z ∧ QuquintFrame.window z ∧ purity z < 49/625 ∧ ∀ x, z x ≠ 0 := by
  let η := fun x => if ψ x = 0 then (1:ℂ) else 0
  let y := line ψ η
  let a := fun t => (↑(Real.sqrt (mass (y t))) : ℂ)⁻¹
  let z := fun t x => a t * y t x
  have y0 : y 0 = ψ := by funext x; simp [y,line]
  have m0 : mass (y 0) = 1 := by rw [y0]; exact hn
  have z0 : z 0 = ψ := by funext x; simp [z,a,show mass ψ = 1 from hn,y0]
  have cy : Continuous y := by unfold y line; fun_prop
  have cm : Continuous fun t => mass (y t) := by unfold mass; fun_prop
  have ca : ContinuousAt a 0 := by
    have n : (↑(Real.sqrt (mass (y 0))) : ℂ) ≠ 0 := by rw [m0]; simp
    unfold a
    have cc : ContinuousAt (fun t => (↑(Real.sqrt (mass (y t))) : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp (cm.continuousAt.sqrt)
    exact cc.inv₀ n
  have cz : ContinuousAt z 0 := by unfold z; fun_prop
  have cp : Continuous purity := by unfold purity; fun_prop
  have cs : Continuous score := by unfold score; dsimp only; fun_prop
  have ep : ∀ᶠ t in 𝓝 (0:ℝ), purity (z t) < 49/625 :=
    (cp.continuousAt.comp cz).eventually_lt continuousAt_const (by
      change purity (z 0) < 49 / 625; rwa [z0])
  have es : ∀ᶠ t in 𝓝 (0:ℝ), score (z t) < 6/105625 :=
    (cs.continuousAt.comp cz).eventually_lt continuousAt_const (by
      change score (z 0) < 6/105625; rw [z0]; exact hw)
  have em : ∀ᶠ t in 𝓝 (0:ℝ), 0 < mass (y t) :=
    continuousAt_const.eventually_lt cm.continuousAt (by change 0 < mass (y 0); rw [m0]; norm_num)
  obtain ⟨t,ht,hp,hs,hm⟩ :=
    ((frequently_gt_nhds (0:ℝ)).and_eventually (ep.and (es.and em))).exists
  refine ⟨z t,?_,hs,hp,?_⟩
  · have ha : ‖a t‖^2 * mass (y t) = 1 := by
      simp only [a,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']
    unfold IsNormalized z
    simp only [norm_mul,mul_pow,← mul_sum]
    exact ha
  · intro x
    have ha : a t ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm).ne')
    apply mul_ne_zero ha
    by_cases hx : ψ x = 0
    · simp [y,line,η,hx,ht.ne']
    · simp [y,line,η,hx]

theorem fullWitness (z : F2 → ℂ) (hz : IsNormalized z) (bad : purity z < 49/625) :
    ∃ ψ, IsNormalized ψ ∧ QuquintFrame.window ψ ∧ purity ψ < 49/625 ∧ ∀ x, ψ x ≠ 0 := by
  obtain ⟨ψ,hψ⟩ := select z hz bad
  exact fill ψ hψ.unit hψ.small hψ.below

end
end QuquintCycle
