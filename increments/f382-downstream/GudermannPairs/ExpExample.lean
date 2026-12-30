module

public import GudermannPairs.Rank

/-! The second example in Wei and Wei, Example 6.19. Only three inputs
are needed if the goal is transcendence of gd(e) alone. -/
@[expose] public noncomputable section
namespace GudermannPairs
open IntermediateField F382.Hilbert7
open Complex (I)

lemma e_trans (hS : SchanuelBound) : Transcendental ℚ (Real.exp 1) := by
  intro he
  let v : Fin 1 → ℂ := fun _ => 1
  have hl : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simpa [v, Fin.sum_univ_one, Algebra.smul_def, Subsingleton.elim i 0] using hg
  let K : IntermediateField ℚ ℂ := adjoin ℚ (∅ : Set ℂ)
  have h0 : Algebra.trdeg ℚ K ≤ 0 := by
    simpa using trdeg_intermediateField_adjoin_le_mk (∅ : Set ℂ)
  have heC : IsAlgebraic ℚ (Complex.exp 1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp]; exact he.algHom realEmbedding
  have h1 := transfer_rank hS v hl K (fun _ => isAlgebraic_one) (fun _ => heC.tower_top K)
  have := h1.trans h0
  norm_num at this

theorem gd_e (hS : SchanuelBound) : Transcendental ℚ (gd (Real.exp 1)) := by
  let y := Real.exp 1
  let x := gd y
  have h : IsGudermannPair x y := ⟨Real.exp_pos _, rfl⟩
  have hxp : x ≠ 0 := (gd_pos_of_pos h.1).ne'
  intro hx
  let v : Fin 3 → ℂ := ![I * (x : ℂ), (y : ℂ), 1]
  have hl : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hs : (g 0 : ℂ) * (I * (x : ℂ)) + (g 1 : ℂ) * (y : ℂ) + (g 2 : ℂ) = 0 := by
      simpa [v, Fin.sum_univ_three, Algebra.smul_def, add_assoc] using hg
    have hre := congrArg Complex.re hs
    have him := congrArg Complex.im hs
    simp at hre him
    have hg0 : g 0 = 0 := by simpa [hxp] using him
    have hg1 : g 1 = 0 := by
      by_contra hn
      have hne : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hn
      have heq : y = ((-(g 2 / g 1) : ℚ) : ℝ) := by
        push_cast; field_simp [hne]; linarith
      have het : Transcendental ℚ y := e_trans hS
      rw [heq] at het
      exact het (isAlgebraic_ratCast ℚ _)
    have hg2 : g 2 = 0 := by simpa [hg1] using hre
    fin_cases i <;> assumption
  let u : Fin 2 → ℂ := ![(y : ℂ), Complex.exp (y : ℂ)]
  let K := adjoin ℚ (Set.range u)
  have hm : ∀ i, u i ∈ K := fun i => subset_adjoin ℚ _ ⟨i,rfl⟩
  have hyK : IsAlgebraic K (y : ℂ) := alg_mem (hm 0)
  have heK : IsAlgebraic K (Complex.exp (y : ℂ)) := alg_mem (hm 1)
  have hex : IsAlgebraic K (Complex.exp (I * (x : ℂ))) := by
    apply mem_algebraicClosure_iff.mp
    exact exp_ix_mem h ((algebraicClosure K ℂ).restrictScalars ℚ)
      (mem_algebraicClosure_iff.mpr (I_alg.tower_top K)) (mem_algebraicClosure_iff.mpr heK)
  have hv : ∀ i, IsAlgebraic K (v i) := by
    intro i; fin_cases i
    · exact (I_alg.mul (hx.algHom realEmbedding)).tower_top K
    · exact hyK
    · exact isAlgebraic_one
  have he : ∀ i, IsAlgebraic K (Complex.exp (v i)) := by
    intro i; fin_cases i
    · exact hex
    · exact heK
    · change IsAlgebraic K (Complex.exp 1)
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp]
      exact hyK
  have hhi : Algebra.trdeg ℚ K ≤ 2 := by
    refine (trdeg_intermediateField_adjoin_le_mk _).trans ?_
    simpa using (Cardinal.mk_range_le (f := u))
  have := (transfer_rank hS v hl K hv he).trans hhi
  norm_num at this

#print axioms gd_e
end GudermannPairs
