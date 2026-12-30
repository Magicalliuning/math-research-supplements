module

public import GudermannPairs.Defs

/-! A Schanuel bound transfers to any subfield over which all inputs and outputs
are algebraic. This formulation works without choosing a transcendence basis. -/

@[expose] public noncomputable section
namespace GudermannPairs

open F382.Hilbert7 IntermediateField
open Complex (I)
open scoped Real

abbrev SchanuelBound := F382.Upstream.SchanuelStatement

def realEmbedding : ℝ →ₐ[ℚ] ℂ := { Complex.ofRealHom with commutes' := fun q => by simp }

theorem transfer_rank (hS : SchanuelBound) {n : ℕ} (v : Fin n → ℂ)
    (hl : LinearIndependent ℚ v) (K : IntermediateField ℚ ℂ)
    (hv : ∀ i, IsAlgebraic K (v i)) (he : ∀ i, IsAlgebraic K (Complex.exp (v i))) :
    (n : Cardinal) ≤ Algebra.trdeg ℚ K := by
  let S := Set.range v ∪ Set.range (Complex.exp ∘ v)
  have hsub : adjoin ℚ S ≤ adjoin ℚ ((K : Set ℂ) ∪ S) :=
    IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_right
  refine (hS n v hl).trans ((trdeg_le_of_injective (IntermediateField.inclusion hsub)
    (IntermediateField.inclusion hsub).injective).trans (trdeg_le_of_adjoin_algebraic ?_))
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact hv i
  · exact he i

lemma alg_mem {K : IntermediateField ℚ ℂ} {a : ℂ} (ha : a ∈ K) : IsAlgebraic K a :=
  isAlgebraic_algebraMap (R := K) (⟨a, ha⟩ : K)

theorem pi_trans (hS : SchanuelBound) : Transcendental ℚ π := by
  intro hp
  let v : Fin 1 → ℂ := fun _ => I * (π : ℂ)
  have hl : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hn : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    simpa [v, Fin.sum_univ_one, Algebra.smul_def, Complex.I_ne_zero, hn, Subsingleton.elim i 0] using hg
  let K : IntermediateField ℚ ℂ := adjoin ℚ (∅ : Set ℂ)
  have h0 : Algebra.trdeg ℚ K ≤ 0 := by
    simpa using trdeg_intermediateField_adjoin_le_mk (∅ : Set ℂ)
  have h1 := transfer_rank hS v hl K
    (fun _ => (I_alg.mul (hp.algHom realEmbedding)).tower_top K)
    (fun _ => by dsimp [v]; rw [mul_comm, Complex.exp_pi_mul_I]; exact isAlgebraic_one.neg)
  have := h1.trans h0
  norm_num at this

theorem independent_inputs {x y : ℝ} (h : IsGudermannPair x y)
    (hx : IsAlgebraic ℚ x) (hp : Transcendental ℚ π) :
    LinearIndependent ℚ ![I * (x : ℂ), (y : ℂ), I * (π : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hs : (g 0 : ℂ) * (I * (x : ℂ)) + (g 1 : ℂ) * (y : ℂ) +
      (g 2 : ℂ) * (I * (π : ℂ)) = 0 := by
    simpa [Fin.sum_univ_three, Algebra.smul_def, add_assoc] using hg
  have hre := congrArg Complex.re hs
  have him := congrArg Complex.im hs
  simp at hre him
  have hg1 : g 1 = 0 := by simpa [h.1.ne'] using hre
  have hxp : x ≠ 0 := by rw [h.2]; exact (gd_pos_of_pos h.1).ne'
  have hg2 : g 2 = 0 := by
    by_contra h2
    have h2R : (g 2 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h2
    have heq : π = ((-(g 0 / g 2) : ℚ) : ℝ) * x := by
      push_cast
      field_simp [h2R]
      linarith
    apply hp
    rw [heq]
    exact (isAlgebraic_ratCast ℚ _).mul hx
  have hg0 : g 0 = 0 := by simpa [hg2, hxp] using him
  fin_cases i <;> assumption

theorem gudermann_rank (hS : SchanuelBound) {x y : ℝ}
    (h : IsGudermannPair x y) (hx : IsAlgebraic ℚ x)
    (K : IntermediateField ℚ ℂ)
    (hp : (π : ℂ) ∈ K) (hy : IsAlgebraic K (y : ℂ))
    (he : Complex.exp (y : ℂ) ∈ K) :
    (3 : Cardinal) ≤ Algebra.trdeg ℚ K := by
  have hi := I_alg.tower_top K
  have hex : IsAlgebraic K (Complex.exp (I * (x : ℂ))) := by
    apply mem_algebraicClosure_iff.mp
    exact exp_ix_mem h ((algebraicClosure K ℂ).restrictScalars ℚ)
      (mem_algebraicClosure_iff.mpr hi) (mem_algebraicClosure_iff.mpr (alg_mem he))
  have hlt := transfer_rank hS (n := 3) _ (independent_inputs h hx (pi_trans hS)) K
  rw [Nat.cast_ofNat] at hlt
  apply hlt
  · intro i
    fin_cases i
    · exact hi.mul ((hx.algHom realEmbedding).tower_top K)
    · exact hy
    · exact hi.mul (alg_mem hp)
  · intro i
    fin_cases i
    · exact hex
    · exact alg_mem he
    · change IsAlgebraic K (Complex.exp (I * (π : ℂ)))
      rw [mul_comm, Complex.exp_pi_mul_I]
      exact isAlgebraic_one.neg

/-- Wei and Wei, Proposition 6.17, with the real triple embedded in ℂ. -/
theorem independent_pi_y_exp (hS : SchanuelBound) {x y : ℝ}
    (h : IsGudermannPair x y) (hx : IsAlgebraic ℚ x) :
    AlgebraicIndependent ℚ ![(π : ℂ), (y : ℂ), Complex.exp (y : ℂ)] := by
  let v : Fin 3 → ℂ := ![(π : ℂ), (y : ℂ), Complex.exp (y : ℂ)]
  apply algebraicIndependent_of_trdeg_ge v
  have hm : ∀ i, v i ∈ adjoin ℚ (Set.range v) :=
    fun i => subset_adjoin ℚ _ ⟨i,rfl⟩
  simpa using gudermann_rank hS h hx _ (hm 0) (alg_mem (hm 1)) (hm 2)

end GudermannPairs
