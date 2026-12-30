import physical.Game
import duality.Phase
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Endpoint Schur Reduction and Spectral Measures

Proves:
1. `Emat_mul_self`: `Emat U V * Emat U V = 1` (exact exchange reflection).
2. `Mmat_bound`: `|(⟪h, Mmat h⟫_ℂ).re| ≤ 2 * ‖h‖ ^ 2`, so every eigenvalue of `Mmat` lies
   in `[-2, 2]`.
3. `spectralLaw_eq_of_eigenbasis`: basis independence of the finite spectral measure
   `spectralLaw M hM h` via Parseval on each eigenspace.
4. `resolvent_eq_lin_inverse`: for `s > 2`, `Re ⟪h, (s•1 - M)⁻¹ h⟫ = lin (Phase.inverse s) μ`.
5. `gameBound_iff_schur`, `gameBound_iff_physPairs`, `omega2_le_iff_physPairs`:
   exact equivalence between the unrestricted two-copy cloning game bound `ω₂ ≤ (4+s)/16`,
   the Schur complement `E + Bᴴ (s•1 - M)⁻¹ B ≤ s•1`, and the spectral-pair inequality
   `∀ z ∈ PhysPairs s, lin (Phase.inverse s) z.1 ≤ z.2`.
-/

noncomputable section
namespace Clone2.Physical

open Matrix Set Clone2.Duality
open scoped ComplexOrder MatrixOrder BigOperators InnerProductSpace

abbrev Pt := Clone2.Duality.Phase.Point

/-! ### Helper lemmas for orthogonal projections, unitaries, and `respOp` -/

lemma re_inner_self_eq_norm_sq {K : Type*} [Fintype K] (u : EuclideanSpace ℂ K) :
    (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, sq, sq]; simp [Complex.mul_re]

private lemma toEuclideanLin_smul {K L : Type*} [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
    (c : ℂ) (M : Matrix K L ℂ) (u : EuclideanSpace ℂ L) :
    (c • M).toEuclideanLin u = c • M.toEuclideanLin u := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.smul_mulVec]

private theorem proj_quad_le {K : Type*} [Fintype K] [DecidableEq K]
    (Q : Matrix K K ℂ) (hQh : Qᴴ = Q) (hQ2 : Q * Q = Q) (u : EuclideanSpace ℂ K) :
    ‖Q.toEuclideanLin u‖ ≤ ‖u‖ := by
  have h1Q : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
    simp [conjTranspose_sub, conjTranspose_one, hQh, Matrix.sub_mul, Matrix.mul_sub, hQ2]
  have hps : (1 - Q).PosSemidef := by
    rw [← h1Q]; exact posSemidef_conjTranspose_mul_self (1 - Q)
  have hnn : 0 ≤ (⟪u, (1 - Q).toEuclideanLin u⟫_ℂ).re := by
    have h1 := Complex.re_le_re (hps.dotProduct_mulVec_nonneg u.ofLp)
    rw [dotProduct_comm] at h1
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
    simpa [Complex.zero_re] using h1
  have hnormQ : ‖Q.toEuclideanLin u‖ ^ 2 = (⟪u, Q.toEuclideanLin u⟫_ℂ).re := by
    have heq : ⟪Q.toEuclideanLin u, Q.toEuclideanLin u⟫_ℂ = ⟪u, Q.toEuclideanLin u⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          hQh, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, hQ2]
    have hre := congrArg Complex.re heq
    rwa [re_inner_self_eq_norm_sq] at hre
  have hsub : (⟪u, (1 - Q).toEuclideanLin u⟫_ℂ).re = ‖u‖ ^ 2 - ‖Q.toEuclideanLin u‖ ^ 2 := by
    rw [map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right,
        Complex.sub_re, re_inner_self_eq_norm_sq, hnormQ]
  nlinarith [norm_nonneg (Q.toEuclideanLin u), norm_nonneg u]

private theorem respOp_split {dA dB : ℕ}
    (U : Matrix (Reg dA) (Reg dA) ℂ) (V : Matrix (Reg dB) (Reg dB) ℂ) :
    respOp U V = respOp U 1 * respOp 1 V := by
  rw [respOp_mul, Matrix.mul_one, Matrix.one_mul]

private theorem respOp_comm_AB {dA dB : ℕ}
    (U : Matrix (Reg dA) (Reg dA) ℂ) (V : Matrix (Reg dB) (Reg dB) ℂ) :
    respOp U 1 * respOp 1 V = respOp 1 V * respOp U 1 := by
  rw [respOp_mul, respOp_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

private theorem respOp_A_unitary {dA dB : ℕ} {U : Matrix (Reg dA) (Reg dA) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Reg dA) ℂ) :
    respOp U (1 : Matrix (Reg dB) (Reg dB) ℂ) ∈ Matrix.unitaryGroup (Idx dA dB) ℂ :=
  respOp_mem_unitary hU (one_mem _)

private theorem respOp_B_unitary {dA dB : ℕ} {V : Matrix (Reg dB) (Reg dB) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Reg dB) ℂ) :
    respOp (1 : Matrix (Reg dA) (Reg dA) ℂ) V ∈ Matrix.unitaryGroup (Idx dA dB) ℂ :=
  respOp_mem_unitary (one_mem _) hV

private theorem unitary_preserves_norm {K : Type*} [Fintype K] [DecidableEq K]
    {W : Matrix K K ℂ} (hW : W ∈ Matrix.unitaryGroup K ℂ) (u : EuclideanSpace ℂ K) :
    ‖W.toEuclideanLin u‖ = ‖u‖ := by
  have hWm : Wᴴ * W = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hW; rwa [star_eq_conjTranspose] at this
  have hsq : ‖W.toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
    have heq : ⟪W.toEuclideanLin u, W.toEuclideanLin u⟫_ℂ = ⟪u, u⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, hWm, Matrix.toLpLin_one,
          LinearMap.id_apply]
    have hre := congrArg Complex.re heq
    rwa [re_inner_self_eq_norm_sq, re_inner_self_eq_norm_sq] at hre
  nlinarith [norm_nonneg (W.toEuclideanLin u), norm_nonneg u]

private theorem insK_left_proj {dA dB : ℕ} (x : Challenge) :
    projP (dA := dA) (dB := dB) x * insK x = insK x := by
  have h := congrArg (fun X => X * insK x) (insK_mul_conjTranspose (dA := dA) (dB := dB) x)
  rw [Matrix.mul_assoc, insK_conjTranspose_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul] at h
  exact (smul_right_injective _ (by norm_num : (4 : ℂ) ≠ 0) h).symm

private theorem insK_right_proj {dA dB : ℕ} (x : Challenge) :
    (insK (dA := dA) (dB := dB) x)ᴴ * projP x = (insK x)ᴴ := by
  have h := congrArg conjTranspose (insK_left_proj (dA := dA) (dB := dB) x)
  simpa [conjTranspose_mul, (projP_isHermitian x).eq] using h

private theorem Cmat_left_Q {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ) (x : Challenge) :
    ((respOp (U x) (V x))ᴴ * projP x * respOp (U x) (V x)) * Cmat U V x = Cmat U V x := by
  have hW : respOp (U x) (V x) * (respOp (U x) (V x))ᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp (respOp_mem_unitary (hU x) (hV x))
    rwa [star_eq_conjTranspose] at this
  unfold Cmat
  have h1 : (respOp (U x) (V x))ᴴ * projP x * respOp (U x) (V x) *
        ((respOp (U x) (V x))ᴴ * insK (dA := dA) (dB := dB) x) =
      (respOp (U x) (V x))ᴴ * projP x *
        (respOp (U x) (V x) * (respOp (U x) (V x))ᴴ) * insK (dA := dA) (dB := dB) x := by
    simp only [Matrix.mul_assoc]
  rw [h1, hW, Matrix.mul_one, Matrix.mul_assoc, insK_left_proj]

/-! ### Generic single-Bell projection combinators (dimension-free, fast) -/

private def bellAt {I Rest : Type*} [DecidableEq Rest] (e : I ≃ (Fin 2 × Fin 2) × Rest) :
    Matrix I I ℂ :=
  fun i k => phiPlus (e i).1.1 (e i).1.2 (e k).1.1 (e k).1.2 * if (e i).2 = (e k).2 then 1 else 0

private theorem bellAt_isHermitian {I Rest : Type*} [Fintype I] [DecidableEq Rest]
    (e : I ≃ (Fin 2 × Fin 2) × Rest) : (bellAt e).IsHermitian := by
  ext i k
  dsimp only [bellAt, conjTranspose_apply, phiPlus]
  rw [star_mul']
  by_cases h1 : (e k).1.1 = (e k).1.2 ∧ (e i).1.1 = (e i).1.2 <;>
    by_cases h2 : (e k).2 = (e i).2
  · simp [h1.1, h1.2, h2]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2, show ¬((e i).1.1 = (e i).1.2 ∧ (e k).1.1 = (e k).1.2) from fun ⟨a, b⟩ => h1 ⟨b, a⟩]
  · simp [h1, h2, Ne.symm h2]

private theorem bellAt_mul_self {I Rest : Type*} [Fintype I] [Fintype Rest] [DecidableEq Rest]
    (e : I ≃ (Fin 2 × Fin 2) × Rest) : bellAt e * bellAt e = bellAt e := by
  ext i k
  rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm]
  simp only [bellAt, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type_right]
  rw [Fintype.sum_eq_single (e i).2]
  · simp only [↓reduceIte, mul_one]
    have hsum : (∑ p : Fin 2 × Fin 2,
        phiPlus (e i).1.1 (e i).1.2 p.1 p.2 * phiPlus p.1 p.2 (e k).1.1 (e k).1.2) =
        phiPlus (e i).1.1 (e i).1.2 (e k).1.1 (e k).1.2 := by
      simp only [phiPlus, Fintype.sum_prod_type, Fin.sum_univ_two]
      by_cases h1 : (e i).1.1 = (e i).1.2 <;> by_cases h2 : (e k).1.1 = (e k).1.2 <;>
        simp [h1, h2] <;> norm_num
    have hrest : ∀ p : Fin 2 × Fin 2,
        phiPlus (e i).1.1 (e i).1.2 p.1 p.2 *
          (phiPlus p.1 p.2 (e k).1.1 (e k).1.2 * if (e i).2 = (e k).2 then (1 : ℂ) else 0) =
        (phiPlus (e i).1.1 (e i).1.2 p.1 p.2 * phiPlus p.1 p.2 (e k).1.1 (e k).1.2) *
          if (e i).2 = (e k).2 then 1 else 0 := fun p => by ring
    simp_rw [hrest, ← Finset.sum_mul, hsum]
  · intro r hr
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [Ne.symm hr]

private theorem bellAt_overlap {I Rest : Type*} [Fintype I] [Fintype Rest] [DecidableEq Rest]
    (e : I ≃ (Fin 2 × Fin 2 × Fin 2) × Rest) :
    let P_RA : Matrix I I ℂ := fun i k =>
      phiPlus (e i).1.1 (e i).1.2.1 (e k).1.1 (e k).1.2.1 *
        if (e i).1.2.2 = (e k).1.2.2 ∧ (e i).2 = (e k).2 then 1 else 0
    let P_RB : Matrix I I ℂ := fun i k =>
      phiPlus (e i).1.1 (e i).1.2.2 (e k).1.1 (e k).1.2.2 *
        if (e i).1.2.1 = (e k).1.2.1 ∧ (e i).2 = (e k).2 then 1 else 0
    P_RA * P_RB * P_RA = (1 / 4 : ℂ) • P_RA := by
  intro P_RA P_RB
  have hAB : ∀ i k : I, (P_RA * P_RB) i k =
      if (e i).1.1 = (e i).1.2.1 ∧ (e k).1.1 = (e k).1.2.2 ∧ (e i).1.2.2 = (e k).1.2.1 ∧
         (e i).2 = (e k).2 then (1 / 4 : ℂ) else 0 := by
    intro i k
    rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm]
    simp only [P_RA, P_RB, Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single ((e i).1.2.2, (e k).1.2.1, (e i).1.2.2)]
    · rw [Fintype.sum_eq_single (e i).2]
      · by_cases h1 : (e i).1.1 = (e i).1.2.1 <;> by_cases h2 : (e k).1.1 = (e k).1.2.2 <;>
          by_cases h3 : (e i).1.2.2 = (e k).1.2.1 <;> by_cases h4 : (e i).2 = (e k).2 <;>
          simp [phiPlus, h1, h2, h3, h4] <;> norm_num
      · intro r hr; simp [Ne.symm hr]
    · intro p hp
      rw [Finset.sum_eq_zero]
      intro r _
      by_cases h1 : (e i).1.2.2 = p.2.2
      · by_cases h2 : p.1 = p.2.2
        · by_cases h3 : p.2.1 = (e k).1.2.1
          · exact absurd (show p = ((e i).1.2.2, (e k).1.2.1, (e i).1.2.2) from
              Prod.ext (h2.trans h1.symm) (Prod.ext h3 h1.symm)) hp
          · simp [phiPlus, h3]
        · simp [phiPlus, h2]
      · simp [h1]
  ext i k
  rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm, Matrix.smul_apply, smul_eq_mul]
  simp only [hAB, P_RA, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type_right]
  rw [Fintype.sum_eq_single (e i).2]
  · simp only [↓reduceIte, and_true]
    have hsum : (∑ p : Fin 2 × Fin 2 × Fin 2,
        (if (e i).1.1 = (e i).1.2.1 ∧ p.1 = p.2.2 ∧ (e i).1.2.2 = p.2.1
          then (1 / 4 : ℂ) else 0) *
        (phiPlus p.1 p.2.1 (e k).1.1 (e k).1.2.1 *
          if p.2.2 = (e k).1.2.2 ∧ (e i).2 = (e k).2 then 1 else 0)) =
        (1 / 4 : ℂ) * (phiPlus (e i).1.1 (e i).1.2.1 (e k).1.1 (e k).1.2.1 *
          if (e i).1.2.2 = (e k).1.2.2 ∧ (e i).2 = (e k).2 then 1 else 0) := by
      simp only [phiPlus, Fintype.sum_prod_type, Fin.sum_univ_two]
      generalize (e i).1.2.2 = x; generalize (e k).1.2.2 = y
      fin_cases x <;> fin_cases y <;>
        by_cases h1 : (e i).1.1 = (e i).1.2.1 <;>
        by_cases h2 : (e k).1.1 = (e k).1.2.1 <;>
        by_cases h4 : (e i).2 = (e k).2 <;>
        simp [h1, h2, h4] <;> norm_num
    exact hsum
  · intro r hr
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [Ne.symm hr]

/-- Equivalences isolating each of the four single-qubit Bell pairs. -/
private def equivRA1 (dA dB : ℕ) :
    Idx dA dB ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin dA × Reg dB) where
  toFun | ((r₁, r₂), (a₁, a₂, eA), b) => ((r₁, a₁), (r₂, a₂, eA, b))
  invFun | ((r₁, a₁), (r₂, a₂, eA, b)) => ((r₁, r₂), (a₁, a₂, eA), b)
  left_inv _ := rfl
  right_inv _ := rfl

private def equivRB2 (dA dB : ℕ) :
    Idx dA dB ≃ (Fin 2 × Fin 2) × (Fin 2 × Reg dA × Fin 2 × Fin dB) where
  toFun | ((r₁, r₂), a, (b₁, b₂, eB)) => ((r₂, b₂), (r₁, a, b₁, eB))
  invFun | ((r₂, b₂), (r₁, a, b₁, eB)) => ((r₁, r₂), a, (b₁, b₂, eB))
  left_inv _ := rfl
  right_inv _ := rfl

private def equivRB1 (dA dB : ℕ) :
    Idx dA dB ≃ (Fin 2 × Fin 2) × (Fin 2 × Reg dA × Fin 2 × Fin dB) where
  toFun | ((r₁, r₂), a, (b₁, b₂, eB)) => ((r₁, b₁), (r₂, a, b₂, eB))
  invFun | ((r₁, b₁), (r₂, a, b₂, eB)) => ((r₁, r₂), a, (b₁, b₂, eB))
  left_inv _ := rfl
  right_inv _ := rfl

private def equivRA2 (dA dB : ℕ) :
    Idx dA dB ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin dA × Reg dB) where
  toFun | ((r₁, r₂), (a₁, a₂, eA), b) => ((r₂, a₂), (r₁, a₁, eA, b))
  invFun | ((r₂, a₂), (r₁, a₁, eA, b)) => ((r₁, r₂), (a₁, a₂, eA), b)
  left_inv _ := rfl
  right_inv _ := rfl

private def equivTriple1 (dA dB : ℕ) :
    Idx dA dB ≃ (Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin dA × Fin 2 × Fin dB) where
  toFun | ((r₁, r₂), (a₁, a₂, eA), (b₁, b₂, eB)) => ((r₁, a₁, b₁), (r₂, a₂, eA, b₂, eB))
  invFun | ((r₁, a₁, b₁), (r₂, a₂, eA, b₂, eB)) => ((r₁, r₂), (a₁, a₂, eA), (b₁, b₂, eB))
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev bellRA1 {dA dB : ℕ} := bellAt (equivRA1 dA dB)
private abbrev bellRB2 {dA dB : ℕ} := bellAt (equivRB2 dA dB)
private abbrev bellRB1 {dA dB : ℕ} := bellAt (equivRB1 dA dB)
private abbrev bellRA2 {dA dB : ℕ} := bellAt (equivRA2 dA dB)

private theorem bellRA1_bellRB1_bellRA1 {dA dB : ℕ} :
    bellRA1 (dA := dA) (dB := dB) * bellRB1 * bellRA1 = (1 / 4 : ℂ) • bellRA1 := by
  have h := bellAt_overlap (equivTriple1 dA dB)
  dsimp only at h
  have hA : bellRA1 (dA := dA) (dB := dB) =
      (fun i k : Idx dA dB =>
        phiPlus ((equivTriple1 dA dB) i).1.1 ((equivTriple1 dA dB) i).1.2.1
          ((equivTriple1 dA dB) k).1.1 ((equivTriple1 dA dB) k).1.2.1 *
        if ((equivTriple1 dA dB) i).1.2.2 = ((equivTriple1 dA dB) k).1.2.2 ∧
           ((equivTriple1 dA dB) i).2 = ((equivTriple1 dA dB) k).2 then 1 else 0) := by
    ext ⟨⟨r₁, r₂⟩, ⟨a₁, a₂, eA⟩, ⟨b₁, b₂, eB⟩⟩ ⟨⟨r₁', r₂'⟩, ⟨a₁', a₂', eA'⟩, ⟨b₁', b₂', eB'⟩⟩
    simp only [bellRA1, bellAt, equivRA1, equivTriple1, Equiv.coe_fn_mk, Prod.mk.injEq]
    congr 1; exact if_congr (by tauto) rfl rfl
  have hB : bellRB1 (dA := dA) (dB := dB) =
      (fun i k : Idx dA dB =>
        phiPlus ((equivTriple1 dA dB) i).1.1 ((equivTriple1 dA dB) i).1.2.2
          ((equivTriple1 dA dB) k).1.1 ((equivTriple1 dA dB) k).1.2.2 *
        if ((equivTriple1 dA dB) i).1.2.1 = ((equivTriple1 dA dB) k).1.2.1 ∧
           ((equivTriple1 dA dB) i).2 = ((equivTriple1 dA dB) k).2 then 1 else 0) := by
    ext ⟨⟨r₁, r₂⟩, ⟨a₁, a₂, eA⟩, ⟨b₁, b₂, eB⟩⟩ ⟨⟨r₁', r₂'⟩, ⟨a₁', a₂', eA'⟩, ⟨b₁', b₂', eB'⟩⟩
    simp only [bellRB1, bellAt, equivRB1, equivTriple1, Equiv.coe_fn_mk, Prod.mk.injEq]
    congr 1; exact if_congr (by tauto) rfl rfl
  rw [hA, hB]; exact h

private theorem projP01_factor {dA dB : ℕ} :
    projP (dA := dA) (dB := dB) (0, 1) = bellRB2 * bellRA1 := by
  ext ⟨⟨r₁, r₂⟩, ⟨a₁, a₂, eA⟩, ⟨b₁, b₂, eB⟩⟩ ⟨⟨r₁', r₂'⟩, ⟨a₁', a₂', eA'⟩, ⟨b₁', b₂', eB'⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (r₁, r₂')]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (a₁, a₂, eA)]
    · rw [Finset.sum_eq_single (b₁, b₂', eB)]
      · simp only [bellRB2, bellRA1, bellAt, equivRB2, equivRA1, Equiv.coe_fn_mk, projP,
          Fin.prod_univ_two, refBit, playedBit, idleBit, challengeBit, aliceBit, bobBit,
          Fin.forall_fin_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero,
          Prod.mk.injEq, true_and, and_true]
        by_cases h : b₁ = b₁' ∧ a₂ = a₂' ∧ eA = eA' ∧ eB = eB'
        · rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp [mul_comm]
        · have h' : ¬(a₂ = a₂' ∧ eA = eA' ∧ b₁ = b₁' ∧ eB = eB') := fun ⟨x, y, z, w⟩ => h ⟨z, x, y, w⟩
          have h'' : ¬((b₁ = b₁' ∧ a₂ = a₂') ∧ eA = eA' ∧ eB = eB') := fun ⟨⟨z, x⟩, y, w⟩ => h ⟨z, x, y, w⟩
          simp [h', h'']
      · rintro ⟨d1, d2, ed⟩ _ hd
        by_cases h1 : b₁ = d1 ∧ eB = ed
        · rcases h1 with ⟨rfl, rfl⟩
          have hd2 : d2 ≠ b₂' := fun h => hd (by rw [h])
          simp [bellRA1, bellAt, equivRA1, hd2]
        · simp only [bellRB2, bellAt, equivRB2, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
          rw [if_neg h1, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      refine Finset.sum_eq_zero fun d _ => ?_
      simp only [bellRB2, bellAt, equivRB2, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
      have hne : ¬((a₁, a₂, eA) = c ∧ b₁ = d.1 ∧ eB = d.2.2) := fun h => hc h.1.symm
      rw [if_neg hne, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s _ hs
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases s with ⟨s₁, s₂⟩; rcases p with ⟨c, d⟩
    by_cases h1 : r₁ = s₁
    · have h2 : s₂ ≠ r₂' := fun h => hs (Prod.ext h1.symm h)
      simp [bellRA1, bellAt, equivRA1, h2]
    · simp [bellRB2, bellAt, equivRB2, h1]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem projP10_factor {dA dB : ℕ} :
    projP (dA := dA) (dB := dB) (1, 0) = bellRB1 * bellRA2 := by
  ext ⟨⟨r₁, r₂⟩, ⟨a₁, a₂, eA⟩, ⟨b₁, b₂, eB⟩⟩ ⟨⟨r₁', r₂'⟩, ⟨a₁', a₂', eA'⟩, ⟨b₁', b₂', eB'⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (r₁', r₂)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (a₁, a₂, eA)]
    · rw [Finset.sum_eq_single (b₁', b₂, eB)]
      · simp only [bellRB1, bellRA2, bellAt, equivRB1, equivRA2, Equiv.coe_fn_mk, projP,
          Fin.prod_univ_two, refBit, playedBit, idleBit, challengeBit, aliceBit, bobBit,
          Fin.forall_fin_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero,
          Prod.mk.injEq, true_and, and_true]
        by_cases h : a₁ = a₁' ∧ b₂ = b₂' ∧ eA = eA' ∧ eB = eB'
        · rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp [mul_comm]
        · have h' : ¬(a₁ = a₁' ∧ eA = eA' ∧ b₂ = b₂' ∧ eB = eB') := fun ⟨x, y, z, w⟩ => h ⟨x, z, y, w⟩
          have h'' : ¬((a₁ = a₁' ∧ b₂ = b₂') ∧ eA = eA' ∧ eB = eB') := fun ⟨⟨x, z⟩, y, w⟩ => h ⟨x, z, y, w⟩
          simp [h', h'']
      · rintro ⟨d1, d2, ed⟩ _ hd
        by_cases h1 : b₂ = d2 ∧ eB = ed
        · rcases h1 with ⟨rfl, rfl⟩
          have hd1 : d1 ≠ b₁' := fun h => hd (by rw [h])
          simp [bellRA2, bellAt, equivRA2, hd1]
        · simp only [bellRB1, bellAt, equivRB1, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
          rw [if_neg h1, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      refine Finset.sum_eq_zero fun d _ => ?_
      simp only [bellRB1, bellAt, equivRB1, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
      have hne : ¬((a₁, a₂, eA) = c ∧ b₂ = d.2.1 ∧ eB = d.2.2) := fun h => hc h.1.symm
      rw [if_neg hne, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s _ hs
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases s with ⟨s₁, s₂⟩; rcases p with ⟨c, d⟩
    by_cases h1 : r₂ = s₂
    · have h2 : s₁ ≠ r₁' := fun h => hs (Prod.ext h h1.symm)
      simp [bellRA2, bellAt, equivRA2, h2]
    · simp [bellRB1, bellAt, equivRB1, h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Commutation of local operators with opposite-player Bell projectors -/

private theorem comm_respB_of {dA dB : ℕ} (M : Matrix (Idx dA dB) (Idx dA dB) ℂ)
    (h : ∀ r a b r' a' b', M (r, a, b) (r', a', b') = if b = b' then M (r, a, b) (r', a', b) else 0)
    (hinv : ∀ r a r' a' b₁ b₂, M (r, a, b₁) (r', a', b₁) = M (r, a, b₂) (r', a', b₂))
    (V : Matrix (Reg dB) (Reg dB) ℂ) :
    M * respOp 1 V = respOp 1 V * M := by
  ext ⟨r, a, b⟩ ⟨r', a', b'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hl : (∑ k : Idx dA dB, M (r, a, b) k * respOp 1 V k (r', a', b')) =
      M (r, a, b) (r', a', b) * V b b' := by
    rw [Finset.sum_eq_single (r', a', b)]
    · simp [respOp]
    · rintro ⟨s, c, d⟩ _ hne
      by_cases h1 : d = b
      · subst h1
        have h2 : ¬(s = r' ∧ c = a') := fun ⟨hs, hc⟩ => hne (by subst hs; subst hc; rfl)
        by_cases hs : s = r'
        · have hc : c ≠ a' := fun h => h2 ⟨hs, h⟩
          simp [respOp, Matrix.one_apply, hc]
        · simp [respOp, hs]
      · rw [h r a b s c d, if_neg (Ne.symm h1), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hr : (∑ k : Idx dA dB, respOp 1 V (r, a, b) k * M k (r', a', b')) =
      V b b' * M (r, a, b') (r', a', b') := by
    rw [Finset.sum_eq_single (r, a, b')]
    · simp [respOp]
    · rintro ⟨s, c, d⟩ _ hne
      by_cases h1 : d = b'
      · subst h1
        have h2 : ¬(s = r ∧ c = a) := fun ⟨hs, hc⟩ => hne (by subst hs; subst hc; rfl)
        by_cases hs : s = r
        · have hc : c ≠ a := fun h => h2 ⟨hs, h⟩
          simp [respOp, Matrix.one_apply, hc.symm]
        · simp [respOp, Ne.symm hs]
      · rw [h s c d r' a' b', if_neg h1, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hl, hr, hinv r a r' a' b b', mul_comm]

private theorem comm_respA_of {dA dB : ℕ} (M : Matrix (Idx dA dB) (Idx dA dB) ℂ)
    (h : ∀ r a b r' a' b', M (r, a, b) (r', a', b') = if a = a' then M (r, a, b) (r', a, b') else 0)
    (hinv : ∀ r b r' b' a₁ a₂, M (r, a₁, b) (r', a₁, b') = M (r, a₂, b) (r', a₂, b'))
    (U : Matrix (Reg dA) (Reg dA) ℂ) :
    M * respOp U 1 = respOp U 1 * M := by
  ext ⟨r, a, b⟩ ⟨r', a', b'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hl : (∑ k : Idx dA dB, M (r, a, b) k * respOp U 1 k (r', a', b')) =
      M (r, a, b) (r', a, b') * U a a' := by
    rw [Finset.sum_eq_single (r', a, b')]
    · simp [respOp]
    · rintro ⟨s, c, d⟩ _ hne
      by_cases h1 : c = a
      · subst h1
        have h2 : ¬(s = r' ∧ d = b') := fun ⟨hs, hd⟩ => hne (by subst hs; subst hd; rfl)
        by_cases hs : s = r'
        · have hd : d ≠ b' := fun h => h2 ⟨hs, h⟩
          simp [respOp, Matrix.one_apply, hd]
        · simp [respOp, hs]
      · rw [h r a b s c d, if_neg (Ne.symm h1), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hr : (∑ k : Idx dA dB, respOp U 1 (r, a, b) k * M k (r', a', b')) =
      U a a' * M (r, a', b) (r', a', b') := by
    rw [Finset.sum_eq_single (r, a', b)]
    · simp [respOp]
    · rintro ⟨s, c, d⟩ _ hne
      by_cases h1 : c = a'
      · subst h1
        have h2 : ¬(s = r ∧ d = b) := fun ⟨hs, hd⟩ => hne (by subst hs; subst hd; rfl)
        by_cases hs : s = r
        · have hd : d ≠ b := fun h => h2 ⟨hs, h⟩
          simp [respOp, Matrix.one_apply, hd.symm]
        · simp [respOp, Ne.symm hs]
      · rw [h s c d r' a' b', if_neg h1, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hl, hr, hinv r b r' b' a a', mul_comm]

private theorem bellRA1_comm_respB {dA dB : ℕ} (V : Matrix (Reg dB) (Reg dB) ℂ) :
    bellRA1 (dA := dA) (dB := dB) * respOp (dA := dA) 1 V =
      respOp (dA := dA) 1 V * bellRA1 (dA := dA) (dB := dB) :=
  comm_respB_of (bellRA1 (dA := dA) (dB := dB))
    (fun r a b r' a' b' => by by_cases h : b = b' <;> simp [bellRA1, bellAt, equivRA1, h])
    (fun _ _ _ _ _ _ => by simp [bellRA1, bellAt, equivRA1]) V

private theorem bellRA2_comm_respB {dA dB : ℕ} (V : Matrix (Reg dB) (Reg dB) ℂ) :
    bellRA2 (dA := dA) (dB := dB) * respOp (dA := dA) 1 V =
      respOp (dA := dA) 1 V * bellRA2 (dA := dA) (dB := dB) :=
  comm_respB_of (bellRA2 (dA := dA) (dB := dB))
    (fun r a b r' a' b' => by by_cases h : b = b' <;> simp [bellRA2, bellAt, equivRA2, h])
    (fun _ _ _ _ _ _ => by simp [bellRA2, bellAt, equivRA2]) V

private theorem bellRB2_comm_respA {dA dB : ℕ} (U : Matrix (Reg dA) (Reg dA) ℂ) :
    bellRB2 (dA := dA) (dB := dB) * respOp (dB := dB) U 1 =
      respOp (dB := dB) U 1 * bellRB2 (dA := dA) (dB := dB) :=
  comm_respA_of (bellRB2 (dA := dA) (dB := dB))
    (fun r a b r' a' b' => by by_cases h : a = a' <;> simp [bellRB2, bellAt, equivRB2, h])
    (fun _ _ _ _ _ _ => by simp [bellRB2, bellAt, equivRB2]) U

private theorem bellRB1_comm_respA {dA dB : ℕ} (U : Matrix (Reg dA) (Reg dA) ℂ) :
    bellRB1 (dA := dA) (dB := dB) * respOp (dB := dB) U 1 =
      respOp (dB := dB) U 1 * bellRB1 (dA := dA) (dB := dB) :=
  comm_respA_of (bellRB1 (dA := dA) (dB := dB))
    (fun r a b r' a' b' => by by_cases h : a = a' <;> simp [bellRB1, bellAt, equivRB1, h])
    (fun _ _ _ _ _ _ => by simp [bellRB1, bellAt, equivRB1]) U

private theorem projP00_comm_respB {dA dB : ℕ} (V : Matrix (Reg dB) (Reg dB) ℂ) :
    projP (dA := dA) (dB := dB) (0, 0) * respOp 1 V = respOp 1 V * projP (dA := dA) (dB := dB) (0, 0) :=
  comm_respB_of (projP (0, 0))
    (fun r a ⟨b1, b2, eB⟩ r' a' ⟨b1', b2', eB'⟩ => by
      by_cases h : (b1, b2, eB) = (b1', b2', eB')
      · simp [h]
      · simp only [h, ↓reduceIte, projP, idleBit, challengeBit, aliceBit, bobBit,
          Fin.forall_fin_two, Prod.mk.injEq, Fin.isValue, one_ne_zero]
        by_cases h1 : b1 = b1' ∧ b2 = b2' ∧ eB = eB'
        · exact absurd (by rcases h1 with ⟨rfl, rfl, rfl⟩; rfl) h
        · simp [h1]; tauto)
    (fun r a r' a' ⟨b1, b2, eB⟩ ⟨b1', b2', eB'⟩ => by
      simp [projP, refBit, playedBit, idleBit, challengeBit, aliceBit, bobBit, Fin.forall_fin_two]) V

private theorem projP11_comm_respA {dA dB : ℕ} (U : Matrix (Reg dA) (Reg dA) ℂ) :
    projP (dA := dA) (dB := dB) (1, 1) * respOp U 1 = respOp U 1 * projP (dA := dA) (dB := dB) (1, 1) :=
  comm_respA_of (projP (1, 1))
    (fun r ⟨a1, a2, eA⟩ b r' ⟨a1', a2', eA'⟩ b' => by
      by_cases h : (a1, a2, eA) = (a1', a2', eA')
      · simp [h]
      · simp only [h, ↓reduceIte, projP, idleBit, challengeBit, aliceBit, bobBit,
          Fin.forall_fin_two, Prod.mk.injEq, Fin.isValue, one_ne_zero]
        by_cases h1 : a1 = a1' ∧ a2 = a2' ∧ eA = eA'
        · exact absurd (by rcases h1 with ⟨rfl, rfl, rfl⟩; rfl) h
        · simp [h1]; tauto)
    (fun r b r' b' ⟨a1, a2, eA⟩ ⟨a1', a2', eA'⟩ => by
      simp [projP, refBit, playedBit, idleBit, challengeBit, aliceBit, bobBit, Fin.forall_fin_two]) U

/-! ### Exact exchange reflection `E² = I` -/

private theorem projP00_conjV_projP11_projP00 {dA dB : ℕ}
    {V : Matrix (Reg dB) (Reg dB) ℂ} (hV : V ∈ Matrix.unitaryGroup (Reg dB) ℂ) :
    projP (dA := dA) (dB := dB) (0, 0) * (respOp 1 V)ᴴ * projP (1, 1) * respOp 1 V * projP (0, 0) =
      (1 / 16 : ℂ) • projP (0, 0) := by
  have hVv : Vᴴ * V = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hV; rwa [star_eq_conjTranspose] at this
  have hP00 : ∀ i k : Idx dA dB, projP (0, 0) i k =
      if i.1 = (i.2.1.1, i.2.1.2.1) ∧ k.1 = (k.2.1.1, k.2.1.2.1) ∧
         i.2.1.2.2 = k.2.1.2.2 ∧ i.2.2 = k.2.2 then (1 / 4 : ℂ) else 0 := by
    rintro ⟨⟨r₁, r₂⟩, ⟨a₁, a₂, eA⟩, ⟨b₁, b₂, eB⟩⟩ ⟨⟨r₁', r₂'⟩, ⟨a₁', a₂', eA'⟩, ⟨b₁', b₂', eB'⟩⟩
    simp only [projP, Fin.prod_univ_two, phiPlus, refBit, playedBit, idleBit, challengeBit,
      aliceBit, bobBit, Fin.isValue, Fin.mk_one, ↓reduceIte, one_ne_zero,
      Fin.forall_fin_two, Prod.mk.injEq]
    by_cases h1 : r₁ = a₁ ∧ r₁' = a₁'
    · by_cases h2 : r₂ = a₂ ∧ r₂' = a₂'
      · by_cases h3 : (b₁ = b₁' ∧ b₂ = b₂') ∧ eA = eA' ∧ eB = eB'
        · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
          rcases h3 with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; simp; norm_num
        · have h3' : ¬((r₁ = a₁ ∧ r₂ = a₂) ∧ (r₁' = a₁' ∧ r₂' = a₂') ∧ eA = eA' ∧
              b₁ = b₁' ∧ b₂ = b₂' ∧ eB = eB') := fun h => h3 ⟨⟨h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.1, h.2.2.2.2.2⟩
          simp [h1, h2, h3, h3']; tauto
      · have h2' : ¬((r₁ = a₁ ∧ r₂ = a₂) ∧ (r₁' = a₁' ∧ r₂' = a₂') ∧ eA = eA' ∧
            b₁ = b₁' ∧ b₂ = b₂' ∧ eB = eB') := fun h => h2 ⟨h.1.2, h.2.1.2⟩
        simp [h1, h2, h2']; tauto
    · have h1' : ¬((r₁ = a₁ ∧ r₂ = a₂) ∧ (r₁' = a₁' ∧ r₂' = a₂') ∧ eA = eA' ∧
          b₁ = b₁' ∧ b₂ = b₂' ∧ eB = eB') := fun h => h1 ⟨h.1.1, h.2.1.1⟩
      simp [h1, h1']
  have hP11 : ∀ i k : Idx dA dB, projP (1, 1) i k =
      if i.1 = (i.2.2.1, i.2.2.2.1) ∧ k.1 = (k.2.2.1, k.2.2.2.1) ∧
         i.2.1 = k.2.1 ∧ i.2.2.2.2 = k.2.2.2.2 then (1 / 4 : ℂ) else 0 := by
    rintro ⟨⟨r₁, r₂⟩, ⟨a₁, a₂, eA⟩, ⟨b₁, b₂, eB⟩⟩ ⟨⟨r₁', r₂'⟩, ⟨a₁', a₂', eA'⟩, ⟨b₁', b₂', eB'⟩⟩
    simp only [projP, Fin.prod_univ_two, phiPlus, refBit, playedBit, idleBit, challengeBit,
      aliceBit, bobBit, Fin.isValue, Fin.mk_one, ↓reduceIte, one_ne_zero,
      Fin.forall_fin_two, Prod.mk.injEq]
    by_cases h1 : r₁ = b₁ ∧ r₁' = b₁'
    · by_cases h2 : r₂ = b₂ ∧ r₂' = b₂'
      · by_cases h3 : (a₁ = a₁' ∧ a₂ = a₂') ∧ eA = eA' ∧ eB = eB'
        · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
          rcases h3 with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; simp; norm_num
        · have h3' : ¬((r₁ = b₁ ∧ r₂ = b₂) ∧ (r₁' = b₁' ∧ r₂' = b₂') ∧
              (a₁ = a₁' ∧ a₂ = a₂' ∧ eA = eA') ∧ eB = eB') :=
            fun h => h3 ⟨⟨h.2.2.1.1, h.2.2.1.2.1⟩, h.2.2.1.2.2, h.2.2.2⟩
          simp [h1, h2, h3, h3']; tauto
      · have h2' : ¬((r₁ = b₁ ∧ r₂ = b₂) ∧ (r₁' = b₁' ∧ r₂' = b₂') ∧
            (a₁ = a₁' ∧ a₂ = a₂' ∧ eA = eA') ∧ eB = eB') := fun h => h2 ⟨h.1.2, h.2.1.2⟩
        simp [h1, h2, h2']; tauto
    · have h1' : ¬((r₁ = b₁ ∧ r₂ = b₂) ∧ (r₁' = b₁' ∧ r₂' = b₂') ∧
          (a₁ = a₁' ∧ a₂ = a₂' ∧ eA = eA') ∧ eB = eB') := fun h => h1 ⟨h.1.1, h.2.1.1⟩
      simp [h1, h1']
  let P0 : Matrix (Idx dA dB) (Idx dA dB) ℂ := projP (dA := dA) (dB := dB) (0, 0)
  let P1 : Matrix (Idx dA dB) (Idx dA dB) ℂ := projP (dA := dA) (dB := dB) (1, 1)
  let RV : Matrix (Idx dA dB) (Idx dA dB) ℂ := respOp (dA := dA) 1 V
  have hL : ∀ i k : Idx dA dB,
      (P0 * RVᴴ * P1) i k =
        if i.1 = (i.2.1.1, i.2.1.2.1) ∧ k.1 = (k.2.2.1, k.2.2.2.1) ∧ i.2.1.2.2 = k.2.1.2.2
        then (1 / 16 : ℂ) * Vᴴ i.2.2 (k.2.1.1, k.2.1.2.1, k.2.2.2.2) else 0 := by
    rintro ⟨r, ⟨a1, a2, eA⟩, b⟩ ⟨r', ⟨a1', a2', eA'⟩, ⟨b1', b2', eB'⟩⟩
    have h0V : ∀ j : Idx dA dB,
        (P0 * RVᴴ) (r, (a1, a2, eA), b) j =
          if r = (a1, a2) ∧ j.1 = (j.2.1.1, j.2.1.2.1) ∧ eA = j.2.1.2.2
          then (1 / 4 : ℂ) * Vᴴ b j.2.2 else 0 := by
      rintro ⟨s, ⟨c1, c2, e⟩, d⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single (s, (c1, c2, e), b)]
      · simp only [P0, RV, hP00, respOp_conjTranspose, conjTranspose_one, respOp, Matrix.one_apply,
          ↓reduceIte, one_mul, mul_one, conjTranspose_apply]
        by_cases h : r = (a1, a2) ∧ s = (c1, c2) ∧ eA = e
        · simp [h, conjTranspose_apply]
        · simp [h]
      · rintro ⟨t, ⟨u1, u2, eu⟩, v⟩ _ hne
        by_cases hv : v = b
        · subst hv
          by_cases ht : t = s
          · subst ht
            have hcu : (u1, u2, eu) ≠ (c1, c2, e) := fun h => hne (Prod.ext rfl (Prod.ext h rfl))
            simp [RV, respOp_conjTranspose, conjTranspose_one, respOp, Matrix.one_apply, hcu, hcu.symm]
          · simp [RV, respOp_conjTranspose, conjTranspose_one, respOp, ht, Ne.symm ht]
        · simp [P0, hP00, Ne.symm hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Matrix.mul_apply, Finset.sum_eq_single ((a1', a2'), (a1', a2', eA'), (a1', a2', eB'))]
    · simp only [h0V, P1, hP11]
      by_cases h : r = (a1, a2) ∧ r' = (b1', b2') ∧ eA = eA'
      · simp [h]; ring
      · simp only [h, ↓reduceIte]
        split_ifs with h1 h2
        · exact absurd ⟨h1.1, h2.2.1, h1.2.2⟩ h
        · simp
        · simp
        · simp
    · rintro ⟨s, ⟨c1, c2, e⟩, ⟨d1, d2, ed⟩⟩ _ hne
      by_cases h1 : (c1, c2, e) = (a1', a2', eA') ∧ ed = eB' ∧ s = (d1, d2)
      · rcases h1 with ⟨hc, rfl, rfl⟩
        rcases Prod.mk.inj hc with ⟨rfl, hc2⟩
        rcases Prod.mk.inj hc2 with ⟨rfl, rfl⟩
        have hd1 : (d1, d2) ≠ (c1, c2) := fun he =>
          hne (by rcases Prod.mk.inj he with ⟨rfl, rfl⟩; rfl)
        rw [h0V]; simp [hd1]
      · dsimp only [P1]; rw [hP11]
        have hnot : ¬(s = (d1, d2) ∧ r' = (b1', b2') ∧ (c1, c2, e) = (a1', a2', eA') ∧ ed = eB') :=
          fun hh => h1 ⟨hh.2.2.1, hh.2.2.2, hh.1⟩
        rw [if_neg hnot, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∀ j k : Idx dA dB,
      (P1 * RV * P0) j k =
        if j.1 = (j.2.2.1, j.2.2.2.1) ∧ k.1 = (k.2.1.1, k.2.1.2.1) ∧ j.2.1.2.2 = k.2.1.2.2
        then (1 / 16 : ℂ) * V (j.2.1.1, j.2.1.2.1, j.2.2.2.2) k.2.2 else 0 := by
    intro j k
    have h := congrArg star (hL k j)
    have hlhs : star ((P0 * RVᴴ * P1) k j) = (P1 * RV * P0) j k := by
      change ((P0 * RVᴴ * P1)ᴴ) j k = _
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          (projP_isHermitian _).eq, (projP_isHermitian _).eq, Matrix.mul_assoc]
    rw [hlhs] at h; rw [h]
    by_cases hc : j.1 = (j.2.2.1, j.2.2.2.1) ∧ k.1 = (k.2.1.1, k.2.1.2.1) ∧ j.2.1.2.2 = k.2.1.2.2
    · have hc' : k.1 = (k.2.1.1, k.2.1.2.1) ∧ j.1 = (j.2.2.1, j.2.2.2.1) ∧ k.2.1.2.2 = j.2.1.2.2 :=
        ⟨hc.2.1, hc.1, hc.2.2.symm⟩
      rw [if_pos hc', if_pos hc, star_mul', conjTranspose_apply, star_star]
      norm_num
    · have hc' : ¬(k.1 = (k.2.1.1, k.2.1.2.1) ∧ j.1 = (j.2.2.1, j.2.2.2.1) ∧ k.2.1.2.2 = j.2.1.2.2) :=
        fun ⟨h1, h2, h3⟩ => hc ⟨h2, h1, h3.symm⟩
      rw [if_neg hc, if_neg hc', star_zero]
  ext ⟨r, ⟨a1, a2, eA⟩, b⟩ ⟨r', ⟨a1', a2', eA'⟩, b'⟩
  have hmul : P0 * RVᴴ * P1 * RV * P0 = (P0 * RVᴴ * P1) * (P1 * RV * P0) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P1 P1, projP_mul_self]
  change (P0 * RVᴴ * P1 * RV * P0) _ _ = _
  rw [hmul, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hP00]
  simp_rw [hL, hR]
  by_cases h : r = (a1, a2) ∧ r' = (a1', a2') ∧ eA = eA'
  · rcases h with ⟨hr, hr', heA⟩
    rw [Fintype.sum_prod_type]
    have hsum :
        (∑ s : Fin 2 × Fin 2, ∑ p : Reg dA × Reg dB,
          (if r = (a1, a2) ∧ s = (p.2.1, p.2.2.1) ∧ eA = p.1.2.2
            then (1 / 16 : ℂ) * Vᴴ b (p.1.1, p.1.2.1, p.2.2.2) else 0) *
          (if s = (p.2.1, p.2.2.1) ∧ r' = (a1', a2') ∧ p.1.2.2 = eA'
            then (1 / 16 : ℂ) * V (p.1.1, p.1.2.1, p.2.2.2) b' else 0)) =
        (4 : ℂ) * ((1 / 16 : ℂ) * (1 / 16 : ℂ)) * (Vᴴ * V) b b' := by
      have hinner : ∀ s : Fin 2 × Fin 2,
          (∑ p : Reg dA × Reg dB,
            (if r = (a1, a2) ∧ s = (p.2.1, p.2.2.1) ∧ eA = p.1.2.2
              then (1 / 16 : ℂ) * Vᴴ b (p.1.1, p.1.2.1, p.2.2.2) else 0) *
            (if s = (p.2.1, p.2.2.1) ∧ r' = (a1', a2') ∧ p.1.2.2 = eA'
              then (1 / 16 : ℂ) * V (p.1.1, p.1.2.1, p.2.2.2) b' else 0)) =
          ((1 / 16 : ℂ) * (1 / 16 : ℂ)) * (Vᴴ * V) b b' := by
        intro s
        rw [Matrix.mul_apply, Finset.mul_sum]
        let e : Reg dB → Reg dA × Reg dB := fun q => ((q.1, q.2.1, eA), (s.1, s.2, q.2.2))
        have he_inj : Function.Injective e := by
          rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
          simp only [e, Prod.mk.injEq, true_and, and_true] at h
          rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
        · rw [Finset.sum_image (fun a _ b _ h => he_inj h)]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp [e, hr, hr', heA]; ring
        · intro ⟨⟨c1, c2, ec⟩, ⟨d1, d2, fd⟩⟩ _ hnot
          by_cases hs1 : s = (d1, d2)
          · by_cases hec : eA = ec
            · exfalso; apply hnot
              refine Finset.mem_image.mpr ⟨(c1, c2, fd), Finset.mem_univ _, ?_⟩
              simp [e, hec, hs1]
            · simp [hec]
          · simp [hs1]
      simp_rw [hinner]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    rw [hsum, hVv, Matrix.one_apply]
    by_cases hb : b = b' <;> simp [hr, hr', heA, hb] <;> norm_num
  · have hzero : (1 / 16 : ℂ) * (if r = (a1, a2) ∧ r' = (a1', a2') ∧ eA = eA' ∧ b = b'
        then (1 / 4 : ℂ) else 0) = 0 := by
      split_ifs with h1
      · exact absurd ⟨h1.1, h1.2.1, h1.2.2.1⟩ h
      · simp
    rw [hzero]
    refine Finset.sum_eq_zero fun ⟨s, ⟨c1, c2, ec⟩, d⟩ _ => ?_
    by_cases hr : r = (a1, a2)
    · by_cases hr' : r' = (a1', a2')
      · have he : eA ≠ eA' := fun hh => h ⟨hr, hr', hh⟩
        by_cases hec : eA = ec
        · subst hec; simp [he]
        · simp [hec]
      · simp [hr']
    · simp [hr]

private theorem projP11_conjU_projP00_projP11 {dA dB : ℕ}
    {U : Matrix (Reg dA) (Reg dA) ℂ} (hU : U ∈ Matrix.unitaryGroup (Reg dA) ℂ) :
    projP (dA := dA) (dB := dB) (1, 1) * (respOp U 1)ᴴ * projP (0, 0) * respOp U 1 * projP (1, 1) =
      (1 / 16 : ℂ) • projP (1, 1) := by
  -- Reduce to `projP00_conjV_projP11_projP00` by swapping Alice and Bob!
  let sw : Idx dB dA ≃ Idx dA dB :=
    { toFun := fun (r, b, a) => (r, a, b)
      invFun := fun (r, a, b) => (r, b, a)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP00 : (projP (dA := dA) (dB := dB) (1, 1)).submatrix sw sw = projP (dA := dB) (dB := dA) (0, 0) := by
    ext ⟨⟨r1, r2⟩, ⟨b1, b2, eB⟩, ⟨a1, a2, eA⟩⟩ ⟨⟨r1', r2'⟩, ⟨b1', b2', eB'⟩, ⟨a1', a2', eA'⟩⟩
    simp only [Matrix.submatrix_apply, sw, Equiv.coe_fn_mk, projP, refBit, playedBit, idleBit,
      challengeBit, aliceBit, bobBit, Fin.prod_univ_two, Fin.forall_fin_two,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
    congr 1; congr 1; exact propext (by tauto)
  have hP11 : (projP (dA := dA) (dB := dB) (0, 0)).submatrix sw sw = projP (dA := dB) (dB := dA) (1, 1) := by
    ext ⟨⟨r1, r2⟩, ⟨b1, b2, eB⟩, ⟨a1, a2, eA⟩⟩ ⟨⟨r1', r2'⟩, ⟨b1', b2', eB'⟩, ⟨a1', a2', eA'⟩⟩
    simp only [Matrix.submatrix_apply, sw, Equiv.coe_fn_mk, projP, refBit, playedBit, idleBit,
      challengeBit, aliceBit, bobBit, Fin.prod_univ_two, Fin.forall_fin_two,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
    congr 1; congr 1; exact propext (by tauto)
  have hUsw : (respOp (dA := dA) (dB := dB) U 1).submatrix sw sw = respOp (dA := dB) (dB := dA) 1 U := by
    ext ⟨r, b, a⟩ ⟨r', b', a'⟩; simp [sw, respOp, mul_comm, mul_left_comm]
  have hUhsw : ((respOp (dA := dA) (dB := dB) U 1)ᴴ).submatrix sw sw = (respOp (dA := dB) (dB := dA) 1 U)ᴴ := by
    rw [← Matrix.conjTranspose_submatrix, hUsw]
  have h := projP00_conjV_projP11_projP00 (dA := dB) (dB := dA) hU
  rw [← hP00, ← hP11, ← hUhsw, ← hUsw] at h
  have hsmul : ∀ (A B : Matrix (Idx dA dB) (Idx dA dB) ℂ),
      A.submatrix sw sw * B.submatrix sw sw = (A * B).submatrix sw sw := fun A B =>
    Matrix.submatrix_mul_equiv A B sw sw sw
  rw [hsmul, hsmul, hsmul, hsmul] at h
  ext i j
  have hij := congrArg (fun M => M (sw.symm i) (sw.symm j)) h
  simpa [Matrix.submatrix_apply] using hij

/-- Exact exchange reflection property: `E² = I`. -/
theorem Emat_mul_self {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ) :
    Emat U V * Emat U V = 1 := by
  have hQ00 : Cmat U V (0, 0) * (Cmat U V (0, 0))ᴴ =
      (4 : ℂ) • ((respOp (dB := dB) (U (0, 0)) 1)ᴴ * projP (0, 0) * respOp (dB := dB) (U (0, 0)) 1) := by
    rw [Cmat_mul_conjTranspose_self]
    congr 1
    rw [respOp_split (U (0, 0)) (V (0, 0)), conjTranspose_mul]
    let UA := respOp (dB := dB) (U (0, 0)) 1
    let VB := respOp (dA := dA) 1 (V (0, 0))
    let P0 := projP (dA := dA) (dB := dB) (0, 0)
    have hVc : VBᴴ * VB = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp (respOp_B_unitary (dA := dA) (hV (0, 0)))
      rwa [star_eq_conjTranspose] at this
    have hc1 : VBᴴ * UAᴴ = UAᴴ * VBᴴ := by
      simp only [UA, VB, respOp_conjTranspose, conjTranspose_one, respOp_comm_AB]
    change VBᴴ * UAᴴ * P0 * (UA * VB) = UAᴴ * P0 * UA
    have hcommUV : UA * VB = VB * UA := respOp_comm_AB (U (0, 0)) (V (0, 0))
    have hcommPV : P0 * VB = VB * P0 := projP00_comm_respB (V (0, 0))
    calc VBᴴ * UAᴴ * P0 * (UA * VB)
        = (VBᴴ * UAᴴ) * (P0 * (VB * UA)) := by rw [hcommUV]; simp only [Matrix.mul_assoc]
      _ = UAᴴ * VBᴴ * ((P0 * VB) * UA) := by rw [hc1]; simp only [Matrix.mul_assoc]
      _ = UAᴴ * ((VBᴴ * VB) * P0) * UA := by rw [hcommPV]; simp only [Matrix.mul_assoc]
      _ = UAᴴ * P0 * UA := by rw [hVc, Matrix.one_mul]
  have hQ11 : Cmat U V (1, 1) * (Cmat U V (1, 1))ᴴ =
      (4 : ℂ) • ((respOp (dA := dA) 1 (V (1, 1)))ᴴ * projP (1, 1) * respOp (dA := dA) 1 (V (1, 1))) := by
    rw [Cmat_mul_conjTranspose_self]
    congr 1
    rw [respOp_split (U (1, 1)) (V (1, 1)), conjTranspose_mul]
    have hUc : (respOp (dB := dB) (U (1, 1)) 1)ᴴ * respOp (dB := dB) (U (1, 1)) 1 = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp (respOp_A_unitary (dB := dB) (hU (1, 1)))
      rwa [star_eq_conjTranspose] at this
    let UA := respOp (dB := dB) (U (1, 1)) 1
    let VB := respOp (dA := dA) 1 (V (1, 1))
    let P1 := projP (dA := dA) (dB := dB) (1, 1)
    change VBᴴ * UAᴴ * P1 * (UA * VB) = VBᴴ * P1 * VB
    have hcommPU : P1 * UA = UA * P1 := projP11_comm_respA (U (1, 1))
    calc VBᴴ * UAᴴ * P1 * (UA * VB)
        = VBᴴ * (UAᴴ * ((P1 * UA) * VB)) := by simp only [Matrix.mul_assoc]
      _ = VBᴴ * ((UAᴴ * UA) * (P1 * VB)) := by rw [hcommPU]; simp only [Matrix.mul_assoc]
      _ = VBᴴ * P1 * VB := by rw [hUc, Matrix.one_mul, Matrix.mul_assoc]
  have hb1 : (Cmat U V (0, 0))ᴴ * Cmat U V (1, 1) * ((Cmat U V (1, 1))ᴴ * Cmat U V (0, 0)) = 1 := by
    have hZ : V (1, 1) * (V (0, 0))ᴴ ∈ Matrix.unitaryGroup (Reg dB) ℂ := by
      refine mul_mem (hV (1, 1)) ?_
      have h' := Matrix.mem_unitaryGroup_iff'.mp (hV (0, 0))
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      rwa [star_eq_conjTranspose] at h'
    have hU0 : respOp (dB := dB) (U (0, 0)) 1 * (respOp (dB := dB) (U (0, 0)) 1)ᴴ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.mp (respOp_A_unitary (dB := dB) (hU (0, 0)))
      rwa [star_eq_conjTranspose] at this
    have hPU : respOp (dB := dB) (U (0, 0)) 1 * projP (1, 1) * (respOp (dB := dB) (U (0, 0)) 1)ᴴ = projP (1, 1) := by
      rw [← projP11_comm_respA, Matrix.mul_assoc, hU0, Matrix.mul_one]
    have hinner :
        respOp (U (0, 0)) (V (0, 0)) * ((respOp (dA := dA) 1 (V (1, 1)))ᴴ * projP (1, 1) * respOp (dA := dA) 1 (V (1, 1))) *
          (respOp (U (0, 0)) (V (0, 0)))ᴴ =
        (respOp (dA := dA) 1 (V (1, 1) * (V (0, 0))ᴴ))ᴴ * projP (1, 1) * respOp (dA := dA) 1 (V (1, 1) * (V (0, 0))ᴴ) := by
      rw [respOp_split, conjTranspose_mul]
      have hcomm1 : respOp (dA := dA) 1 (V (0, 0)) * (respOp (dA := dA) 1 (V (1, 1)))ᴴ =
          (respOp (dA := dA) 1 (V (1, 1) * (V (0, 0))ᴴ))ᴴ := by
        rw [respOp_conjTranspose, respOp_conjTranspose, conjTranspose_one, conjTranspose_mul,
            conjTranspose_conjTranspose, respOp_mul, Matrix.one_mul]
      have hcomm2 : respOp (dA := dA) 1 (V (1, 1)) * (respOp (dA := dA) 1 (V (0, 0)))ᴴ =
          respOp (dA := dA) 1 (V (1, 1) * (V (0, 0))ᴴ) := by
        rw [respOp_conjTranspose, conjTranspose_one, respOp_mul, Matrix.one_mul]
      have hcA1 : respOp (dB := dB) (U (0, 0)) 1 * (respOp (dA := dA) 1 (V (1, 1) * (V (0, 0))ᴴ))ᴴ =
          (respOp (dA := dA) 1 (V (1, 1) * (V (0, 0))ᴴ))ᴴ * respOp (dB := dB) (U (0, 0)) 1 := by
        rw [respOp_conjTranspose, conjTranspose_one, respOp_comm_AB]
      have hcA2 : respOp (dA := dA) 1 (V (1, 1) * (V (0, 0))ᴴ) * (respOp (dB := dB) (U (0, 0)) 1)ᴴ =
          (respOp (dB := dB) (U (0, 0)) 1)ᴴ * respOp (dA := dA) 1 (V (1, 1) * (V (0, 0))ᴴ) := by
        rw [respOp_conjTranspose, conjTranspose_one, respOp_comm_AB]
      calc respOp (dB := dB) (U (0, 0)) 1 * respOp (dA := dA) 1 (V (0, 0)) *
            ((respOp (dA := dA) 1 (V (1, 1)))ᴴ * projP (1, 1) * respOp (dA := dA) 1 (V (1, 1))) *
            ((respOp (dA := dA) 1 (V (0, 0)))ᴴ * (respOp (dB := dB) (U (0, 0)) 1)ᴴ)
          = respOp (dB := dB) (U (0, 0)) 1 * (respOp (dA := dA) 1 (V (0, 0)) * (respOp (dA := dA) 1 (V (1, 1)))ᴴ) * projP (1, 1) *
              (respOp (dA := dA) 1 (V (1, 1)) * (respOp (dA := dA) 1 (V (0, 0)))ᴴ) * (respOp (dB := dB) (U (0, 0)) 1)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = (respOp (dA := dA) 1 (V (1, 1) * (V (0, 0))ᴴ))ᴴ *
              (respOp (dB := dB) (U (0, 0)) 1 * projP (1, 1) * (respOp (dB := dB) (U (0, 0)) 1)ᴴ) *
              respOp (dA := dA) 1 (V (1, 1) * (V (0, 0))ᴴ) := by
            rw [hcomm1, hcomm2, hcA1, Matrix.mul_assoc _ _ (respOp (dB := dB) (U (0, 0)) 1)ᴴ, hcA2]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPU]
    calc (Cmat U V (0, 0))ᴴ * Cmat U V (1, 1) * ((Cmat U V (1, 1))ᴴ * Cmat U V (0, 0))
        = (Cmat U V (0, 0))ᴴ * (Cmat U V (1, 1) * (Cmat U V (1, 1))ᴴ) * Cmat U V (0, 0) := by
          simp only [Matrix.mul_assoc]
      _ = (4 : ℂ) • ((insK (0, 0))ᴴ *
            (respOp (U (0, 0)) (V (0, 0)) *
              ((respOp 1 (V (1, 1)))ᴴ * projP (1, 1) * respOp 1 (V (1, 1))) *
              (respOp (U (0, 0)) (V (0, 0)))ᴴ) * insK (0, 0)) := by
          rw [hQ11]; simp only [Cmat, conjTranspose_mul, conjTranspose_conjTranspose,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (4 : ℂ) • ((insK (0, 0))ᴴ *
            (projP (0, 0) * (respOp 1 (V (1, 1) * (V (0, 0))ᴴ))ᴴ * projP (1, 1) *
              respOp 1 (V (1, 1) * (V (0, 0))ᴴ) * projP (0, 0)) * insK (0, 0)) := by
          rw [hinner]; simp only [Matrix.mul_assoc, insK_left_proj]
          rw [← Matrix.mul_assoc (insK (0, 0))ᴴ (projP (0, 0)), insK_right_proj]
      _ = (4 : ℂ) • ((insK (0, 0))ᴴ * ((1 / 16 : ℂ) • projP (0, 0)) * insK (0, 0)) := by
          rw [projP00_conjV_projP11_projP00 hZ]
      _ = (1 / 4 : ℂ) • ((insK (0, 0))ᴴ * (projP (0, 0) * insK (0, 0))) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]; norm_num
      _ = 1 := by rw [insK_left_proj, insK_conjTranspose_mul, smul_smul]; norm_num
  have hb2 : (Cmat U V (1, 1))ᴴ * Cmat U V (0, 0) * ((Cmat U V (0, 0))ᴴ * Cmat U V (1, 1)) = 1 := by
    have hZ : U (0, 0) * (U (1, 1))ᴴ ∈ Matrix.unitaryGroup (Reg dA) ℂ := by
      refine mul_mem (hU (0, 0)) ?_
      have h' := Matrix.mem_unitaryGroup_iff'.mp (hU (1, 1))
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      rwa [star_eq_conjTranspose] at h'
    have hV1 : respOp (dA := dA) 1 (V (1, 1)) * (respOp (dA := dA) 1 (V (1, 1)))ᴴ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.mp (respOp_B_unitary (dA := dA) (hV (1, 1)))
      rwa [star_eq_conjTranspose] at this
    have hPV : respOp (dA := dA) 1 (V (1, 1)) * projP (0, 0) * (respOp (dA := dA) 1 (V (1, 1)))ᴴ = projP (0, 0) := by
      rw [← projP00_comm_respB, Matrix.mul_assoc, hV1, Matrix.mul_one]
    have hinner :
        respOp (U (1, 1)) (V (1, 1)) * ((respOp (dB := dB) (U (0, 0)) 1)ᴴ * projP (0, 0) * respOp (dB := dB) (U (0, 0)) 1) *
          (respOp (U (1, 1)) (V (1, 1)))ᴴ =
        (respOp (dB := dB) (U (0, 0) * (U (1, 1))ᴴ) 1)ᴴ * projP (0, 0) * respOp (dB := dB) (U (0, 0) * (U (1, 1))ᴴ) 1 := by
      rw [respOp_split, conjTranspose_mul]
      have hcomm1 : respOp (dB := dB) (U (1, 1)) 1 * (respOp (dB := dB) (U (0, 0)) 1)ᴴ =
          (respOp (dB := dB) (U (0, 0) * (U (1, 1))ᴴ) 1)ᴴ := by
        rw [respOp_conjTranspose, respOp_conjTranspose, conjTranspose_one, conjTranspose_mul,
            conjTranspose_conjTranspose, respOp_mul, Matrix.mul_one]
      have hcomm2 : respOp (dB := dB) (U (0, 0)) 1 * (respOp (dB := dB) (U (1, 1)) 1)ᴴ =
          respOp (dB := dB) (U (0, 0) * (U (1, 1))ᴴ) 1 := by
        rw [respOp_conjTranspose, conjTranspose_one, respOp_mul, Matrix.mul_one]
      have hcB1 : respOp (dA := dA) 1 (V (1, 1)) * (respOp (dB := dB) (U (0, 0) * (U (1, 1))ᴴ) 1)ᴴ =
          (respOp (dB := dB) (U (0, 0) * (U (1, 1))ᴴ) 1)ᴴ * respOp (dA := dA) 1 (V (1, 1)) := by
        rw [respOp_conjTranspose, conjTranspose_one, respOp_comm_AB]
      have hcB2 : respOp (dB := dB) (U (0, 0) * (U (1, 1))ᴴ) 1 * (respOp (dA := dA) 1 (V (1, 1)))ᴴ =
          (respOp (dA := dA) 1 (V (1, 1)))ᴴ * respOp (dB := dB) (U (0, 0) * (U (1, 1))ᴴ) 1 := by
        rw [respOp_conjTranspose, conjTranspose_one, respOp_comm_AB]
      calc respOp (dB := dB) (U (1, 1)) 1 * respOp (dA := dA) 1 (V (1, 1)) *
            ((respOp (dB := dB) (U (0, 0)) 1)ᴴ * projP (0, 0) * respOp (dB := dB) (U (0, 0)) 1) *
            ((respOp (dA := dA) 1 (V (1, 1)))ᴴ * (respOp (dB := dB) (U (1, 1)) 1)ᴴ)
          = respOp (dA := dA) 1 (V (1, 1)) * (respOp (dB := dB) (U (1, 1)) 1 * (respOp (dB := dB) (U (0, 0)) 1)ᴴ) * projP (0, 0) *
              (respOp (dB := dB) (U (0, 0)) 1 * (respOp (dB := dB) (U (1, 1)) 1)ᴴ) * (respOp (dA := dA) 1 (V (1, 1)))ᴴ := by
            rw [respOp_comm_AB (U (1, 1)) (V (1, 1)),
                show (respOp (dA := dA) 1 (V (1, 1)))ᴴ * (respOp (dB := dB) (U (1, 1)) 1)ᴴ =
                  (respOp (dB := dB) (U (1, 1)) 1)ᴴ * (respOp (dA := dA) 1 (V (1, 1)))ᴴ by
                  simp only [respOp_conjTranspose, conjTranspose_one, respOp_comm_AB]]
            simp only [Matrix.mul_assoc]
        _ = (respOp (dB := dB) (U (0, 0) * (U (1, 1))ᴴ) 1)ᴴ *
              (respOp (dA := dA) 1 (V (1, 1)) * projP (0, 0) * (respOp (dA := dA) 1 (V (1, 1)))ᴴ) *
              respOp (dB := dB) (U (0, 0) * (U (1, 1))ᴴ) 1 := by
            rw [hcomm1, hcomm2, hcB1, Matrix.mul_assoc _ _ (respOp (dA := dA) 1 (V (1, 1)))ᴴ, hcB2]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPV]
    calc (Cmat U V (1, 1))ᴴ * Cmat U V (0, 0) * ((Cmat U V (0, 0))ᴴ * Cmat U V (1, 1))
        = (Cmat U V (1, 1))ᴴ * (Cmat U V (0, 0) * (Cmat U V (0, 0))ᴴ) * Cmat U V (1, 1) := by
          simp only [Matrix.mul_assoc]
      _ = (4 : ℂ) • ((insK (1, 1))ᴴ *
            (respOp (U (1, 1)) (V (1, 1)) *
              ((respOp (U (0, 0)) 1)ᴴ * projP (0, 0) * respOp (U (0, 0)) 1) *
              (respOp (U (1, 1)) (V (1, 1)))ᴴ) * insK (1, 1)) := by
          rw [hQ00]; simp only [Cmat, conjTranspose_mul, conjTranspose_conjTranspose,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (4 : ℂ) • ((insK (1, 1))ᴴ *
            (projP (1, 1) * (respOp (U (0, 0) * (U (1, 1))ᴴ) 1)ᴴ * projP (0, 0) *
              respOp (U (0, 0) * (U (1, 1))ᴴ) 1 * projP (1, 1)) * insK (1, 1)) := by
          rw [hinner]; simp only [Matrix.mul_assoc, insK_left_proj]
          rw [← Matrix.mul_assoc (insK (1, 1))ᴴ (projP (1, 1)), insK_right_proj]
      _ = (4 : ℂ) • ((insK (1, 1))ᴴ * ((1 / 16 : ℂ) • projP (1, 1)) * insK (1, 1)) := by
          rw [projP11_conjU_projP00_projP11 hZ]
      _ = (1 / 4 : ℂ) • ((insK (1, 1))ᴴ * (projP (1, 1) * insK (1, 1))) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]; norm_num
      _ = 1 := by rw [insK_left_proj, insK_conjTranspose_mul, smul_smul]; norm_num
  unfold Emat
  rw [fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, hb1, hb2]
  exact fromBlocks_one

/-! ### Operator norm bound `‖M‖ ≤ 2` -/

theorem Mmat_bound {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (h : MixSpace dA dB) :
    |(⟪h, (Mmat U V).toEuclideanLin h⟫_ℂ).re| ≤ 2 * ‖h‖ ^ 2 := by
  let Q01 := (respOp (U (0, 1)) (V (0, 1)))ᴴ * projP (0, 1) * respOp (U (0, 1)) (V (0, 1))
  let Q10 := (respOp (U (1, 0)) (V (1, 0)))ᴴ * projP (1, 0) * respOp (U (1, 0)) (V (1, 0))
  let A := (respOp (dB := dB) (U (0, 1)) 1)ᴴ * bellRA1 * respOp (dB := dB) (U (0, 1)) 1
  let B := (respOp (dA := dA) 1 (V (0, 1)))ᴴ * bellRB2 * respOp (dA := dA) 1 (V (0, 1))
  let C := (respOp (dA := dA) 1 (V (1, 0)))ᴴ * bellRB1 * respOp (dA := dA) 1 (V (1, 0))
  let D := (respOp (dB := dB) (U (1, 0)) 1)ᴴ * bellRA2 * respOp (dB := dB) (U (1, 0)) 1
  have hQ01 : Q01 = B * A := by
    simp only [Q01, B, A, projP01_factor]
    rw [respOp_split (U (0, 1)) (V (0, 1)), conjTranspose_mul]
    have hc1 : bellRB2 * (respOp (dB := dB) (U (0, 1)) 1)ᴴ =
        (respOp (dB := dB) (U (0, 1)) 1)ᴴ * bellRB2 := by
      rw [respOp_conjTranspose, conjTranspose_one, bellRB2_comm_respA]
    have hc2 : respOp (dA := dA) 1 (V (0, 1)) * (respOp (dB := dB) (U (0, 1)) 1)ᴴ =
        (respOp (dB := dB) (U (0, 1)) 1)ᴴ * respOp (dA := dA) 1 (V (0, 1)) := by
      rw [respOp_conjTranspose, conjTranspose_one, respOp_comm_AB]
    have hc3 : respOp (dA := dA) 1 (V (0, 1)) * bellRA1 = bellRA1 * respOp (dA := dA) 1 (V (0, 1)) :=
      (bellRA1_comm_respB _).symm
    symm
    calc (respOp (dA := dA) 1 (V (0, 1)))ᴴ * bellRB2 * respOp (dA := dA) 1 (V (0, 1)) *
          ((respOp (dB := dB) (U (0, 1)) 1)ᴴ * bellRA1 * respOp (dB := dB) (U (0, 1)) 1)
        = (respOp (dA := dA) 1 (V (0, 1)))ᴴ * (bellRB2 *
            (respOp (dA := dA) 1 (V (0, 1)) * (respOp (dB := dB) (U (0, 1)) 1)ᴴ)) *
            (bellRA1 * respOp (dB := dB) (U (0, 1)) 1) := by simp only [Matrix.mul_assoc]
      _ = (respOp (dA := dA) 1 (V (0, 1)))ᴴ * (bellRB2 * (respOp (dB := dB) (U (0, 1)) 1)ᴴ) *
            (respOp (dA := dA) 1 (V (0, 1)) * bellRA1) * respOp (dB := dB) (U (0, 1)) 1 := by
          rw [hc2]; simp only [Matrix.mul_assoc]
      _ = (respOp (dA := dA) 1 (V (0, 1)))ᴴ * (respOp (dB := dB) (U (0, 1)) 1)ᴴ * (bellRB2 * bellRA1) *
            (respOp (dA := dA) 1 (V (0, 1)) * respOp (dB := dB) (U (0, 1)) 1) := by
          rw [hc1, hc3]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← respOp_comm_AB (U (0, 1)) (V (0, 1))]
  have hQ10 : Q10 = C * D := by
    simp only [Q10, C, D, projP10_factor]
    rw [respOp_split (U (1, 0)) (V (1, 0)), conjTranspose_mul]
    have hc1 : bellRB1 * (respOp (dB := dB) (U (1, 0)) 1)ᴴ =
        (respOp (dB := dB) (U (1, 0)) 1)ᴴ * bellRB1 := by
      rw [respOp_conjTranspose, conjTranspose_one, bellRB1_comm_respA]
    have hc2 : respOp (dA := dA) 1 (V (1, 0)) * (respOp (dB := dB) (U (1, 0)) 1)ᴴ =
        (respOp (dB := dB) (U (1, 0)) 1)ᴴ * respOp (dA := dA) 1 (V (1, 0)) := by
      rw [respOp_conjTranspose, conjTranspose_one, respOp_comm_AB]
    have hc3 : respOp (dA := dA) 1 (V (1, 0)) * bellRA2 = bellRA2 * respOp (dA := dA) 1 (V (1, 0)) :=
      (bellRA2_comm_respB _).symm
    symm
    calc (respOp (dA := dA) 1 (V (1, 0)))ᴴ * bellRB1 * respOp (dA := dA) 1 (V (1, 0)) *
          ((respOp (dB := dB) (U (1, 0)) 1)ᴴ * bellRA2 * respOp (dB := dB) (U (1, 0)) 1)
        = (respOp (dA := dA) 1 (V (1, 0)))ᴴ * (bellRB1 *
            (respOp (dA := dA) 1 (V (1, 0)) * (respOp (dB := dB) (U (1, 0)) 1)ᴴ)) *
            (bellRA2 * respOp (dB := dB) (U (1, 0)) 1) := by simp only [Matrix.mul_assoc]
      _ = (respOp (dA := dA) 1 (V (1, 0)))ᴴ * (bellRB1 * (respOp (dB := dB) (U (1, 0)) 1)ᴴ) *
            (respOp (dA := dA) 1 (V (1, 0)) * bellRA2) * respOp (dB := dB) (U (1, 0)) 1 := by
          rw [hc2]; simp only [Matrix.mul_assoc]
      _ = (respOp (dA := dA) 1 (V (1, 0)))ᴴ * (respOp (dB := dB) (U (1, 0)) 1)ᴴ * (bellRB1 * bellRA2) *
            (respOp (dA := dA) 1 (V (1, 0)) * respOp (dB := dB) (U (1, 0)) 1) := by
          rw [hc1, hc3]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← respOp_comm_AB (U (1, 0)) (V (1, 0))]
  have hAC_norm : ∀ u : EuclideanSpace ℂ (Idx dA dB),
      ‖(A * C).toEuclideanLin u‖ ≤ (1 / 2) * ‖u‖ := by
    let W := respOp (U (0, 1)) (V (1, 0))
    have hW : W ∈ Matrix.unitaryGroup (Idx dA dB) ℂ := respOp_mem_unitary (hU (0, 1)) (hV (1, 0))
    have hAC : A * C = Wᴴ * (bellRA1 * bellRB1) * W := by
      simp only [A, C, W]
      rw [respOp_split (U (0, 1)) (V (1, 0)), conjTranspose_mul]
      have h1 : respOp (dB := dB) (U (0, 1)) 1 * (respOp (dA := dA) 1 (V (1, 0)))ᴴ =
          (respOp (dA := dA) 1 (V (1, 0)))ᴴ * respOp (dB := dB) (U (0, 1)) 1 := by
        rw [respOp_conjTranspose, conjTranspose_one, respOp_comm_AB]
      have h2 : bellRA1 * (respOp (dA := dA) 1 (V (1, 0)))ᴴ =
          (respOp (dA := dA) 1 (V (1, 0)))ᴴ * bellRA1 := by
        rw [respOp_conjTranspose, conjTranspose_one, bellRA1_comm_respB]
      have hc2 : respOp (dB := dB) (U (0, 1)) 1 * bellRB1 =
          bellRB1 * respOp (dB := dB) (U (0, 1)) 1 :=
        (bellRB1_comm_respA _).symm
      have h3 : (respOp (dB := dB) (U (0, 1)) 1)ᴴ * (respOp (dA := dA) 1 (V (1, 0)))ᴴ =
          (respOp (dA := dA) 1 (V (1, 0)))ᴴ * (respOp (dB := dB) (U (0, 1)) 1)ᴴ := by
        simp only [respOp_conjTranspose, conjTranspose_one, respOp_comm_AB]
      calc (respOp (dB := dB) (U (0, 1)) 1)ᴴ * bellRA1 * respOp (dB := dB) (U (0, 1)) 1 *
            ((respOp (dA := dA) 1 (V (1, 0)))ᴴ * bellRB1 * respOp (dA := dA) 1 (V (1, 0)))
          = (respOp (dB := dB) (U (0, 1)) 1)ᴴ * (bellRA1 *
              (respOp (dB := dB) (U (0, 1)) 1 * (respOp (dA := dA) 1 (V (1, 0)))ᴴ)) *
              (bellRB1 * respOp (dA := dA) 1 (V (1, 0))) := by simp only [Matrix.mul_assoc]
        _ = (respOp (dB := dB) (U (0, 1)) 1)ᴴ * (bellRA1 * (respOp (dA := dA) 1 (V (1, 0)))ᴴ) *
              (respOp (dB := dB) (U (0, 1)) 1 * bellRB1) * respOp (dA := dA) 1 (V (1, 0)) := by
            rw [h1]; simp only [Matrix.mul_assoc]
        _ = ((respOp (dB := dB) (U (0, 1)) 1)ᴴ * (respOp (dA := dA) 1 (V (1, 0)))ᴴ) *
              (bellRA1 * bellRB1) *
              (respOp (dB := dB) (U (0, 1)) 1 * respOp (dA := dA) 1 (V (1, 0))) := by
            rw [h2, hc2]; simp only [Matrix.mul_assoc]
        _ = (respOp (dA := dA) 1 (V (1, 0)))ᴴ * (respOp (dB := dB) (U (0, 1)) 1)ᴴ *
              (bellRA1 * bellRB1) * (respOp (dB := dB) (U (0, 1)) 1 * respOp (dA := dA) 1 (V (1, 0))) := by
            rw [h3]
    have hPnorm : ∀ w : EuclideanSpace ℂ (Idx dA dB),
        ‖(bellRA1 * bellRB1).toEuclideanLin w‖ ≤ (1 / 2) * ‖w‖ := by
      intro w
      have hRA1h : (bellRA1 (dA := dA) (dB := dB))ᴴ = bellRA1 :=
        (bellAt_isHermitian (equivRA1 dA dB)).eq
      have hRB1h : (bellRB1 (dA := dA) (dB := dB))ᴴ = bellRB1 :=
        (bellAt_isHermitian (equivRB1 dA dB)).eq
      have hRA1sq : bellRA1 (dA := dA) (dB := dB) * bellRA1 = bellRA1 :=
        bellAt_mul_self (equivRA1 dA dB)
      have hRB1sq : bellRB1 (dA := dA) (dB := dB) * bellRB1 = bellRB1 :=
        bellAt_mul_self (equivRB1 dA dB)
      have hadj : ∀ z : EuclideanSpace ℂ (Idx dA dB),
          ‖(bellRA1 * bellRB1)ᴴ.toEuclideanLin z‖ ≤ (1 / 2) * ‖z‖ := by
        intro z
        have hmat : (bellRA1 (dA := dA) (dB := dB) * bellRB1) * (bellRA1 * bellRB1)ᴴ =
            bellRA1 * bellRB1 * bellRA1 := by
          rw [conjTranspose_mul, hRA1h, hRB1h, Matrix.mul_assoc bellRA1,
              ← Matrix.mul_assoc bellRB1 bellRB1, hRB1sq, ← Matrix.mul_assoc]
        have heq : ⟪(bellRA1 * bellRB1)ᴴ.toEuclideanLin z, (bellRA1 * bellRB1)ᴴ.toEuclideanLin z⟫_ℂ =
            ⟪z, (bellRA1 * bellRB1 * bellRA1).toEuclideanLin z⟫_ℂ := by
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              conjTranspose_conjTranspose, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, hmat]
        have hre : ‖(bellRA1 * bellRB1)ᴴ.toEuclideanLin z‖ ^ 2 =
            (1 / 4 : ℝ) * ‖bellRA1.toEuclideanLin z‖ ^ 2 := by
          rw [bellRA1_bellRB1_bellRA1, toEuclideanLin_smul, inner_smul_right] at heq
          have h1 : (⟪z, bellRA1.toEuclideanLin z⟫_ℂ).re = ‖bellRA1.toEuclideanLin z‖ ^ 2 := by
            have h0 := congrArg Complex.re (show ⟪bellRA1.toEuclideanLin z, bellRA1.toEuclideanLin z⟫_ℂ =
                ⟪z, bellRA1.toEuclideanLin z⟫_ℂ by
              rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
                  hRA1h, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, hRA1sq])
            rw [re_inner_self_eq_norm_sq] at h0
            exact h0.symm
          have h2 := congrArg Complex.re heq
          rw [re_inner_self_eq_norm_sq, Complex.mul_re] at h2
          rw [show (1 / 4 : ℂ).re = 1 / 4 by norm_num, show (1 / 4 : ℂ).im = 0 by norm_num, h1] at h2
          linarith
        have hA1 := proj_quad_le bellRA1 hRA1h hRA1sq z
        nlinarith [norm_nonneg ((bellRA1 * bellRB1)ᴴ.toEuclideanLin z),
                   norm_nonneg (bellRA1.toEuclideanLin z), norm_nonneg z]
      let y := (bellRA1 * bellRB1).toEuclideanLin w
      have hcs : ‖y‖ ^ 2 ≤ ‖w‖ * ‖(bellRA1 * bellRB1)ᴴ.toEuclideanLin y‖ := by
        have h1 : ‖y‖ ^ 2 = (⟪y, (bellRA1 * bellRB1).toEuclideanLin w⟫_ℂ).re :=
          (re_inner_self_eq_norm_sq y).symm
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h1
        rw [h1]; exact ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans (by rw [mul_comm])
      have h3 := hcs.trans (mul_le_mul_of_nonneg_left (hadj y) (norm_nonneg w))
      nlinarith [norm_nonneg y, norm_nonneg w]
    intro u
    rw [hAC, Matrix.toLpLin_mul 2 2 2, Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply,
        LinearMap.comp_apply]
    have hWh : Wᴴ ∈ Matrix.unitaryGroup (Idx dA dB) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      have := Matrix.mem_unitaryGroup_iff'.mp hW; rwa [star_eq_conjTranspose] at this
    rw [unitary_preserves_norm hWh]
    exact (hPnorm _).trans (by rw [unitary_preserves_norm hW])
  have hBh : Bᴴ = B := by
    simp [B, conjTranspose_mul, conjTranspose_conjTranspose,
      (bellAt_isHermitian (equivRB2 dA dB)).eq, Matrix.mul_assoc]
  have hB_le : ∀ u, ‖B.toEuclideanLin u‖ ≤ ‖u‖ := fun u => by
    have hV1 : respOp (dA := dA) 1 (V (0, 1)) * (respOp (dA := dA) 1 (V (0, 1)))ᴴ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.mp (respOp_B_unitary (dA := dA) (hV (0, 1)))
      rwa [star_eq_conjTranspose] at this
    have hB2 : B * B = B := by
      simp only [B]
      calc (respOp (dA := dA) 1 (V (0, 1)))ᴴ * bellRB2 * respOp (dA := dA) 1 (V (0, 1)) *
            ((respOp (dA := dA) 1 (V (0, 1)))ᴴ * bellRB2 * respOp (dA := dA) 1 (V (0, 1)))
          = (respOp (dA := dA) 1 (V (0, 1)))ᴴ * bellRB2 *
              (respOp (dA := dA) 1 (V (0, 1)) * (respOp (dA := dA) 1 (V (0, 1)))ᴴ) *
              bellRB2 * respOp (dA := dA) 1 (V (0, 1)) := by simp only [Matrix.mul_assoc]
        _ = (respOp (dA := dA) 1 (V (0, 1)))ᴴ * (bellRB2 * bellRB2) *
              respOp (dA := dA) 1 (V (0, 1)) := by
            rw [hV1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = B := by rw [bellAt_mul_self (equivRB2 dA dB)]
    exact proj_quad_le B hBh hB2 u
  have hD_le : ∀ u, ‖D.toEuclideanLin u‖ ≤ ‖u‖ := fun u => by
    have hDh : Dᴴ = D := by
      simp [D, conjTranspose_mul, conjTranspose_conjTranspose,
        (bellAt_isHermitian (equivRA2 dA dB)).eq, Matrix.mul_assoc]
    have hU1 : respOp (dB := dB) (U (1, 0)) 1 * (respOp (dB := dB) (U (1, 0)) 1)ᴴ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.mp (respOp_A_unitary (dB := dB) (hU (1, 0)))
      rwa [star_eq_conjTranspose] at this
    have hD2 : D * D = D := by
      simp only [D]
      calc (respOp (dB := dB) (U (1, 0)) 1)ᴴ * bellRA2 * respOp (dB := dB) (U (1, 0)) 1 *
            ((respOp (dB := dB) (U (1, 0)) 1)ᴴ * bellRA2 * respOp (dB := dB) (U (1, 0)) 1)
          = (respOp (dB := dB) (U (1, 0)) 1)ᴴ * bellRA2 *
              (respOp (dB := dB) (U (1, 0)) 1 * (respOp (dB := dB) (U (1, 0)) 1)ᴴ) *
              bellRA2 * respOp (dB := dB) (U (1, 0)) 1 := by simp only [Matrix.mul_assoc]
        _ = (respOp (dB := dB) (U (1, 0)) 1)ᴴ * (bellRA2 * bellRA2) *
              respOp (dB := dB) (U (1, 0)) 1 := by
            rw [hU1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = D := by rw [bellAt_mul_self (equivRA2 dA dB)]
    exact proj_quad_le D hDh hD2 u
  let h₁ : EuclideanSpace ℂ (FreeIdx dA dB) := WithLp.toLp 2 (fun i => h (.inl i))
  let h₂ : EuclideanSpace ℂ (FreeIdx dA dB) := WithLp.toLp 2 (fun i => h (.inr i))
  let y₁ := (Cmat U V (0, 1)).toEuclideanLin h₁
  let y₂ := (Cmat U V (1, 0)).toEuclideanLin h₂
  have hy_norm : ∀ (x : Challenge) (hx : EuclideanSpace ℂ (FreeIdx dA dB)),
      ‖(Cmat U V x).toEuclideanLin hx‖ = 2 * ‖hx‖ := by
    intro x hx
    have hsq : ‖(Cmat U V x).toEuclideanLin hx‖ ^ 2 = 4 * ‖hx‖ ^ 2 := by
      have heq : ⟪(Cmat U V x).toEuclideanLin hx, (Cmat U V x).toEuclideanLin hx⟫_ℂ =
          ⟪hx, ((4 : ℂ) • (1 : Matrix _ _ ℂ)).toEuclideanLin hx⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, Cmat_conjTranspose_mul_self hU hV]
      have hre := congrArg Complex.re heq
      rw [re_inner_self_eq_norm_sq, toEuclideanLin_smul, Matrix.toLpLin_one,
        LinearMap.id_apply, inner_smul_right, Complex.mul_re,
        re_inner_self_eq_norm_sq] at hre
      rw [show (4 : ℂ).re = 4 by norm_num, show (4 : ℂ).im = 0 by norm_num] at hre
      linarith
    nlinarith [norm_nonneg ((Cmat U V x).toEuclideanLin hx), norm_nonneg hx]
  have hQ01_y₁ : Q01.toEuclideanLin y₁ = y₁ := by
    dsimp [y₁]; rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, Cmat_left_Q hU hV (0, 1)]
  have hQ10_y₂ : Q10.toEuclideanLin y₂ = y₂ := by
    dsimp [y₂]; rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, Cmat_left_Q hU hV (1, 0)]
  have hQ01h : Q01ᴴ = Q01 := by
    simp [Q01, conjTranspose_mul, conjTranspose_conjTranspose, (projP_isHermitian _).eq, Matrix.mul_assoc]
  have hcross : ‖⟪y₁, y₂⟫_ℂ‖ ≤ 2 * ‖h₁‖ * ‖h₂‖ := by
    have heq : ⟪y₁, y₂⟫_ℂ = ⟪B.toEuclideanLin y₁, (A * C).toEuclideanLin (D.toEuclideanLin y₂)⟫_ℂ := by
      conv_lhs => rw [← hQ01_y₁, ← hQ10_y₂]
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          hQ01h, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, hQ01, hQ10]
      have hassoc : B * A * (C * D) = B * ((A * C) * D) := by simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.toLpLin_mul 2 2 2 B ((A * C) * D), LinearMap.comp_apply,
          ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hBh,
          Matrix.toLpLin_mul 2 2 2 (A * C) D, LinearMap.comp_apply]
    rw [heq]
    calc ‖⟪B.toEuclideanLin y₁, (A * C).toEuclideanLin (D.toEuclideanLin y₂)⟫_ℂ‖
        ≤ ‖B.toEuclideanLin y₁‖ * ‖(A * C).toEuclideanLin (D.toEuclideanLin y₂)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖y₁‖ * ((1 / 2) * ‖D.toEuclideanLin y₂‖) :=
          mul_le_mul (hB_le y₁) (hAC_norm _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖y₁‖ * ((1 / 2) * ‖y₂‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD_le y₂) (by norm_num)) (norm_nonneg _)
      _ = 2 * ‖h₁‖ * ‖h₂‖ := by rw [hy_norm (0, 1) h₁, hy_norm (1, 0) h₂]; ring
  have hMform : (⟪h, (Mmat U V).toEuclideanLin h⟫_ℂ).re = 2 * (⟪y₁, y₂⟫_ℂ).re := by
    have he : ⟪h, (Mmat U V).toEuclideanLin h⟫_ℂ = ⟪y₁, y₂⟫_ℂ + ⟪y₂, y₁⟫_ℂ := by
      have h12 : ⟪h₁, ((Cmat U V (0, 1))ᴴ * Cmat U V (1, 0)).toEuclideanLin h₂⟫_ℂ = ⟪y₁, y₂⟫_ℂ := by
        dsimp [y₁, y₂]
        rw [Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      have h21 : ⟪h₂, ((Cmat U V (1, 0))ᴴ * Cmat U V (0, 1)).toEuclideanLin h₁⟫_ℂ = ⟪y₂, y₁⟫_ℂ := by
        dsimp [y₁, y₂]
        rw [Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      rw [← h12, ← h21]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toEuclideanLin_apply,
        Matrix.mulVec, Mmat, Fintype.sum_sum_type, h₁, h₂]
    rw [he, Complex.add_re, ← inner_conj_symm y₂ y₁, Complex.conj_re]; ring
  have hnorm_h : ‖h‖ ^ 2 = ‖h₁‖ ^ 2 + ‖h₂‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, h₁, h₂]
  rw [hMform, hnorm_h]
  have hre : |(⟪y₁, y₂⟫_ℂ).re| ≤ 2 * ‖h₁‖ * ‖h₂‖ := (Complex.abs_re_le_norm _).trans hcross
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [sq_nonneg (‖h₁‖ - ‖h₂‖)]

theorem Mmat_eigenvalue_mem_Icc {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (i : MixIdx dA dB) :
    (Mmat_isHermitian U V).eigenvalues i ∈ Icc (-2 : ℝ) 2 := by
  let hM := Mmat_isHermitian U V
  let u := hM.eigenvectorBasis i
  have hu : ‖u‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
  have hbd := Mmat_bound hU hV u
  have heig : (Mmat U V).toEuclideanLin u = (hM.eigenvalues i : ℂ) • u := by
    ext k; exact congrArg (fun v => v k) (hM.mulVec_eigenvectorBasis i)
  rw [heig, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, re_inner_self_eq_norm_sq, hu] at hbd
  simp only [one_pow, mul_one, abs_le] at hbd
  exact hbd

/-! ### Finite spectral measure and basis independence -/

def spectralLaw {K : Type*} [Fintype K] [DecidableEq K]
    (M : Matrix K K ℂ) (hM : M.IsHermitian) (h : EuclideanSpace ℂ K) : ℝ →₀ ℝ :=
  ∑ i : K, Finsupp.single (hM.eigenvalues i) (‖⟪hM.eigenvectorBasis i, h⟫_ℂ‖ ^ 2)

theorem spectralLaw_eq_of_eigenbasis {K ι : Type*} [Fintype K] [DecidableEq K] [Fintype ι]
    (M : Matrix K K ℂ) (hM : M.IsHermitian) (h : EuclideanSpace ℂ K)
    (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ K)) (μ : ι → ℝ)
    (heig : ∀ j, M.toEuclideanLin (v j) = (μ j : ℂ) • v j) :
    spectralLaw M hM h = ∑ j : ι, Finsupp.single (μ j) (‖⟪v j, h⟫_ℂ‖ ^ 2) := by
  ext x
  simp only [spectralLaw, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hM_eig : ∀ i, M.toEuclideanLin (hM.eigenvectorBasis i) =
      (hM.eigenvalues i : ℂ) • hM.eigenvectorBasis i := fun i => by
    ext k; exact congrArg (fun w => w k) (hM.mulVec_eigenvectorBasis i)
  have horth : ∀ i j, hM.eigenvalues i ≠ μ j → ⟪v j, hM.eigenvectorBasis i⟫_ℂ = 0 := by
    intro i j hne
    have h1 : (hM.eigenvalues i : ℂ) * ⟪v j, hM.eigenvectorBasis i⟫_ℂ =
        (μ j : ℂ) * ⟪v j, hM.eigenvectorBasis i⟫_ℂ := by
      have ha : ⟪v j, M.toEuclideanLin (hM.eigenvectorBasis i)⟫_ℂ =
          ⟪M.toEuclideanLin (v j), hM.eigenvectorBasis i⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]
      rw [hM_eig i, heig j, inner_smul_right, inner_smul_left] at ha
      simpa using ha
    have h2 : ((hM.eigenvalues i - μ j : ℝ) : ℂ) * ⟪v j, hM.eigenvectorBasis i⟫_ℂ = 0 := by
      push_cast; linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
  let hx : EuclideanSpace ℂ K :=
    ∑ i ∈ Finset.univ.filter (fun i => hM.eigenvalues i = x),
      ⟪hM.eigenvectorBasis i, h⟫_ℂ • hM.eigenvectorBasis i
  have hnorm_lhs : ‖hx‖ ^ 2 = ∑ i : K, if hM.eigenvalues i = x then ‖⟪hM.eigenvectorBasis i, h⟫_ℂ‖ ^ 2 else 0 := by
    rw [← hM.eigenvectorBasis.sum_sq_norm_inner_right hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hx, inner_sum, inner_smul_right, OrthonormalBasis.inner_eq_ite]
    by_cases hi : hM.eigenvalues i = x
    · rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hn; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hn
    · have : ∑ k ∈ Finset.univ.filter (fun k => hM.eigenvalues k = x),
          ⟪hM.eigenvectorBasis k, h⟫_ℂ * (if i = k then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : i ≠ k := fun heq => hi (heq ▸ (Finset.mem_filter.mp hk).2)
        simp [hne]
      simp [this, hi]
  have hnorm_rhs : ‖hx‖ ^ 2 = ∑ j : ι, if μ j = x then ‖⟪v j, h⟫_ℂ‖ ^ 2 else 0 := by
    rw [← v.sum_sq_norm_inner_right hx, ← Finset.sum_filter]
    rw [show (∑ j : ι, ‖⟪v j, hx⟫_ℂ‖ ^ 2) =
        ∑ j ∈ Finset.univ.filter (fun j => μ j = x), ‖⟪v j, hx⟫_ℂ‖ ^ 2 by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      have hne : μ j ≠ x := fun heq => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
      have hz : ⟪v j, hx⟫_ℂ = 0 := by
        simp only [hx, inner_sum, inner_smul_right]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_eq := (Finset.mem_filter.mp hi).2
        rw [horth i j (hi_eq.symm ▸ hne.symm), mul_zero]
      simp [hz]]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_eq := (Finset.mem_filter.mp hj).2
    have hinner : ⟪v j, hx⟫_ℂ = ⟪v j, h⟫_ℂ := by
      have hdec := hM.eigenvectorBasis.sum_repr' h
      have hdiff : h - hx = ∑ i ∈ Finset.univ.filter (fun i => hM.eigenvalues i ≠ x),
          ⟪hM.eigenvectorBasis i, h⟫_ℂ • hM.eigenvectorBasis i := by
        rw [sub_eq_iff_eq_add]
        conv_lhs => rw [← hdec]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i => hM.eigenvalues i = x) _).symm.trans (add_comm _ _)
      have hz : ⟪v j, h - hx⟫_ℂ = 0 := by
        rw [hdiff, inner_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [inner_smul_right, horth i j (hj_eq.symm ▸ (Finset.mem_filter.mp hi).2), mul_zero]
      rw [inner_sub_right] at hz
      exact (sub_eq_zero.mp hz).symm
    rw [hinner]
  rw [← hnorm_lhs, hnorm_rhs]

def spectralLawPt {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (h : MixSpace dA dB) : Clone2.Duality.Law Pt :=
  let hM := Mmat_isHermitian U V
  ∑ i : MixIdx dA dB,
    Finsupp.single ⟨hM.eigenvalues i, Mmat_eigenvalue_mem_Icc hU hV i⟩
      (‖⟪hM.eigenvectorBasis i, h⟫_ℂ‖ ^ 2)

theorem spectralLawPt_positive {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (h : MixSpace dA dB) : positive (spectralLawPt hU hV h) := by
  intro x
  simp only [spectralLawPt, Finsupp.finset_sum_apply, Finsupp.single_apply]
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

theorem spectralLawPt_eq_of_eigenbasis {dA dB : ℕ} {ι : Type*} [Fintype ι]
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (h : MixSpace dA dB)
    (v : OrthonormalBasis ι ℂ (MixSpace dA dB)) (μ : ι → Pt)
    (heig : ∀ j, (Mmat U V).toEuclideanLin (v j) = ((μ j).val : ℂ) • v j) :
    spectralLawPt hU hV h = ∑ j : ι, Finsupp.single (μ j) (‖⟪v j, h⟫_ℂ‖ ^ 2) := by
  have h1 := spectralLaw_eq_of_eigenbasis (Mmat U V) (Mmat_isHermitian U V) h v
    (fun j => (μ j).val) heig
  ext x
  have h2 := congrArg (fun f : ℝ →₀ ℝ => f x.val) h1
  simp only [spectralLaw, spectralLawPt, Finsupp.finset_sum_apply, Finsupp.single_apply] at h2 ⊢
  convert h2 using 2
  · simp only [Subtype.ext_iff]
  · simp only [Subtype.ext_iff]

theorem lin_spectralLawPt {dA dB : ℕ}
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (h : MixSpace dA dB) (f : Pt → ℝ) :
    lin f (spectralLawPt hU hV h) =
      ∑ i : MixIdx dA dB, ‖⟪(Mmat_isHermitian U V).eigenvectorBasis i, h⟫_ℂ‖ ^ 2 *
        f ⟨(Mmat_isHermitian U V).eigenvalues i, Mmat_eigenvalue_mem_Icc hU hV i⟩ := by
  simp only [spectralLawPt, lin, map_sum, Finsupp.linearCombination_single, smul_eq_mul]

/-! ### Exact resolvent identity and Schur complement equivalence -/

theorem s_sub_Mmat_isUnit {dA dB : ℕ} {s : ℝ} (hs : 2 < s)
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ) :
    IsUnit ((s : ℂ) • (1 : Matrix (MixIdx dA dB) (MixIdx dA dB) ℂ) - Mmat U V) := by
  let A := (s : ℂ) • (1 : Matrix (MixIdx dA dB) (MixIdx dA dB) ℂ) - Mmat U V
  have hpos : ∀ h : MixSpace dA dB, (s - 2) * ‖h‖ ^ 2 ≤ (⟪h, A.toEuclideanLin h⟫_ℂ).re := by
    intro h
    have hb := (abs_le.mp (Mmat_bound hU hV h)).2
    have heq : (⟪h, A.toEuclideanLin h⟫_ℂ).re = s * ‖h‖ ^ 2 - (⟪h, (Mmat U V).toEuclideanLin h⟫_ℂ).re := by
      simp only [A, map_sub, LinearMap.sub_apply, toEuclideanLin_smul, Matrix.toLpLin_one,
        LinearMap.id_apply, inner_sub_right, inner_smul_right,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, re_inner_self_eq_norm_sq]
    linarith
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have hz : A.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    let u : MixSpace dA dB := WithLp.toLp 2 (x - y)
    have h0 := hpos u
    have hAu : A.toEuclideanLin u = 0 := by ext k; exact congrArg (fun v => v k) hz
    rw [hAu, inner_zero_right, Complex.zero_re] at h0
    have hnu : ‖u‖ = 0 := by
      by_contra hne
      have hpu : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hne)
      linarith [mul_pos (sub_pos.mpr hs) (sq_pos_of_pos hpu)]
    have : x - y = 0 := by
      have := norm_eq_zero.mp hnu
      ext k; exact congrArg (fun v => v k) this
    exact sub_eq_zero.mp this
  exact Matrix.mulVec_injective_iff_isUnit.mp hinj

theorem resolvent_eq_lin_inverse {dA dB : ℕ} {s : ℝ} (hs : 2 < s)
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ)
    (h : MixSpace dA dB) :
    (⟪h, ((s : ℂ) • 1 - Mmat U V)⁻¹.toEuclideanLin h⟫_ℂ).re =
      lin (Clone2.Duality.Phase.inverse s) (spectralLawPt hU hV h) := by
  let hM := Mmat_isHermitian U V
  let b := hM.eigenvectorBasis
  let lam := hM.eigenvalues
  let A := (s : ℂ) • (1 : Matrix (MixIdx dA dB) (MixIdx dA dB) ℂ) - Mmat U V
  have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (s_sub_Mmat_isUnit hs hU hV)
  have hmul' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  let w : MixSpace dA dB :=
    ∑ i : MixIdx dA dB, (((s - lam i)⁻¹ : ℂ) * ⟪b i, h⟫_ℂ) • b i
  have hAw : A.toEuclideanLin w = h := by
    have heig : ∀ i, A.toEuclideanLin (b i) = ((s - lam i : ℝ) : ℂ) • b i := by
      intro i
      have hm : (Mmat U V).toEuclideanLin (b i) = (lam i : ℂ) • b i := by
        ext k; exact congrArg (fun v => v k) (hM.mulVec_eigenvectorBasis i)
      simp only [A, map_sub, LinearMap.sub_apply, toEuclideanLin_smul, Matrix.toLpLin_one,
        LinearMap.id_apply, hm]
      rw [← sub_smul]; push_cast; rfl
    dsimp [w]
    rw [map_sum]
    conv_rhs => rw [← b.sum_repr' h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, heig i, smul_smul]
    have hne : (s - lam i : ℝ) ≠ 0 :=
      (sub_pos.mpr (lt_of_le_of_lt (Mmat_eigenvalue_mem_Icc hU hV i).2 hs)).ne'
    have hneC : ((s - lam i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    rw [show (s - (lam i : ℂ))⁻¹ * ⟪b i, h⟫_ℂ * ((s - lam i : ℝ) : ℂ) = ⟪b i, h⟫_ℂ by
      have hcast : (s - (lam i : ℂ)) = ((s - lam i : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]; field_simp [hneC]]
  have hinv_h : A⁻¹.toEuclideanLin h = w := by
    rw [← hAw, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, hmul', Matrix.toLpLin_one,
        LinearMap.id_apply]
  rw [hinv_h, lin_spectralLawPt]
  conv_lhs => rw [← b.sum_repr' h]
  simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right, OrthonormalBasis.inner_eq_ite]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, mul_one, Clone2.Duality.Phase.inverse]
    have hcast : (s - (lam i : ℂ))⁻¹ = (((s - lam i)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [one_div, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm]; rfl
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Set of physical spectral pairs `(μ, s - ⟨v, E v⟩)` over all finite positive private
    dimensions `(dA, dB)`, all local unitaries `(U, V)`, and all unit endpoint vectors `v`. -/
def PhysPairs (s : ℝ) : Set (Datum Pt) :=
  { z | ∃ (dA dB : ℕ) (_ : 0 < dA) (_ : 0 < dB)
          (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
          (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ)
          (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
          (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ)
          (v : EndSpace dA dB) (_ : ‖v‖ = 1),
          z.1 = spectralLawPt hU hV ((Bmat U V).toEuclideanLin v) ∧
          z.2 = s - (⟪v, (Emat U V).toEuclideanLin v⟫_ℂ).re }

theorem PhysPairs_positive (s : ℝ) : ∀ z ∈ PhysPairs s, positive z.1 := by
  rintro _ ⟨_, _, _, _, _, _, hU, hV, v, _, h1, _⟩
  rw [h1]; exact spectralLawPt_positive hU hV _

private theorem quad_le_iff_gram {dA dB : ℕ} (s : ℝ) (hs : 0 ≤ 4 + s)
    (U : Challenge → Matrix (Reg dA) (Reg dA) ℂ)
    (V : Challenge → Matrix (Reg dB) (Reg dB) ℂ) :
    (∀ ψ : EuclideanSpace ℂ (Idx dA dB),
      (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re ≤ ((4 + s) / 16) * ‖ψ‖ ^ 2) ↔
    (∀ w : EuclideanSpace ℂ (TotIdx dA dB),
      (⟪w, (Gmat U V).toEuclideanLin w⟫_ℂ).re ≤ (4 + s) * ‖w‖ ^ 2) := by
  have h1 : ∀ ψ, (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re ≤ ((4 + s) / 16) * ‖ψ‖ ^ 2 ↔
      ‖(Tmat U V)ᴴ.toEuclideanLin ψ‖ ^ 2 ≤ (4 + s) * ‖ψ‖ ^ 2 := by
    intro ψ
    have heq : ‖(Tmat U V)ᴴ.toEuclideanLin ψ‖ ^ 2 =
        16 * (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re := by
      have h := congrArg Complex.re
        (show ⟪(Tmat U V)ᴴ.toEuclideanLin ψ, (Tmat U V)ᴴ.toEuclideanLin ψ⟫_ℂ =
            ⟪ψ, (Tmat U V * (Tmat U V)ᴴ).toEuclideanLin ψ⟫_ℂ by
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              conjTranspose_conjTranspose, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2])
      rw [Tmat_mul_conjTranspose, toEuclideanLin_smul,
          inner_smul_right, re_inner_self_eq_norm_sq, Complex.mul_re] at h
      rw [show (16 : ℂ).re = 16 by norm_num, show (16 : ℂ).im = 0 by norm_num] at h
      linarith
    rw [heq]; constructor <;> intro h <;> linarith
  have h2 : ∀ w, (⟪w, (Gmat U V).toEuclideanLin w⟫_ℂ).re ≤ (4 + s) * ‖w‖ ^ 2 ↔
      ‖(Tmat U V).toEuclideanLin w‖ ^ 2 ≤ (4 + s) * ‖w‖ ^ 2 := by
    intro w
    have heq : ‖(Tmat U V).toEuclideanLin w‖ ^ 2 =
        (⟪w, (Gmat U V).toEuclideanLin w⟫_ℂ).re := by
      have h := congrArg Complex.re
        (show ⟪(Tmat U V).toEuclideanLin w, (Tmat U V).toEuclideanLin w⟫_ℂ =
            ⟪w, (Gmat U V).toEuclideanLin w⟫_ℂ by
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              ← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2]; rfl)
      rwa [re_inner_self_eq_norm_sq] at h
    rw [heq]
  simp_rw [h1, h2]
  constructor
  · intro h w
    let y := (Tmat U V).toEuclideanLin w
    have hcs : ‖y‖ ^ 2 ≤ ‖w‖ * ‖(Tmat U V)ᴴ.toEuclideanLin y‖ := by
      have hre : ‖y‖ ^ 2 = (⟪y, (Tmat U V).toEuclideanLin w⟫_ℂ).re :=
        (re_inner_self_eq_norm_sq y).symm
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hre
      rw [hre]; exact ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans (by rw [mul_comm])
    have hsq : ‖y‖ ^ 4 ≤ (4 + s) * ‖w‖ ^ 2 * ‖y‖ ^ 2 := by
      have h3 := pow_le_pow_left₀ (sq_nonneg ‖y‖) hcs 2
      have h4 := h y
      nlinarith [sq_nonneg ‖w‖]
    by_cases hy : ‖y‖ = 0
    · rw [hy, zero_pow two_ne_zero]; exact mul_nonneg hs (sq_nonneg _)
    · have hp : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy))
      nlinarith
  · intro h ψ
    let w := (Tmat U V)ᴴ.toEuclideanLin ψ
    have hcs : ‖w‖ ^ 2 ≤ ‖ψ‖ * ‖(Tmat U V).toEuclideanLin w‖ := by
      have hre : ‖w‖ ^ 2 = (⟪w, (Tmat U V)ᴴ.toEuclideanLin ψ⟫_ℂ).re :=
        (re_inner_self_eq_norm_sq w).symm
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          conjTranspose_conjTranspose] at hre
      rw [hre]; exact ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans (by rw [mul_comm])
    have hsq : ‖w‖ ^ 4 ≤ (4 + s) * ‖ψ‖ ^ 2 * ‖w‖ ^ 2 := by
      have h3 := pow_le_pow_left₀ (sq_nonneg ‖w‖) hcs 2
      have h4 := h w
      nlinarith [sq_nonneg ‖ψ‖]
    by_cases hw : ‖w‖ = 0
    · rw [hw, zero_pow two_ne_zero]; exact mul_nonneg hs (sq_nonneg _)
    · have hp : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw))
      nlinarith

/-- Exact Schur complement equivalence for fixed `(U, V)` and any `s > 2`. -/
theorem gram_le_iff_schur {dA dB : ℕ} {s : ℝ} (hs : 2 < s)
    {U : Challenge → Matrix (Reg dA) (Reg dA) ℂ}
    {V : Challenge → Matrix (Reg dB) (Reg dB) ℂ}
    (hU : ∀ x, U x ∈ Matrix.unitaryGroup (Reg dA) ℂ)
    (hV : ∀ x, V x ∈ Matrix.unitaryGroup (Reg dB) ℂ) :
    (∀ w : EuclideanSpace ℂ (TotIdx dA dB),
      (⟪w, (Gmat U V).toEuclideanLin w⟫_ℂ).re ≤ (4 + s) * ‖w‖ ^ 2) ↔
    (∀ v : EndSpace dA dB, ‖v‖ = 1 →
      lin (Clone2.Duality.Phase.inverse s) (spectralLawPt hU hV ((Bmat U V).toEuclideanLin v)) ≤
        s - (⟪v, (Emat U V).toEuclideanLin v⟫_ℂ).re) := by
  let A := (s : ℂ) • (1 : Matrix (MixIdx dA dB) (MixIdx dA dB) ℂ) - Mmat U V
  have hAh : Aᴴ = A := by
    simp [A, conjTranspose_sub, conjTranspose_smul, (Mmat_isHermitian U V).eq]
  have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (s_sub_Mmat_isUnit hs hU hV)
  have hAinv_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hApos : ∀ u : MixSpace dA dB, 0 ≤ (⟪u, A.toEuclideanLin u⟫_ℂ).re := fun u => by
    have hb := (abs_le.mp (Mmat_bound hU hV u)).2
    have heq : (⟪u, A.toEuclideanLin u⟫_ℂ).re = s * ‖u‖ ^ 2 - (⟪u, (Mmat U V).toEuclideanLin u⟫_ℂ).re := by
      simp only [A, map_sub, LinearMap.sub_apply, toEuclideanLin_smul, Matrix.toLpLin_one,
        LinearMap.id_apply, inner_sub_right, inner_smul_right,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, re_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖u‖]
  have hsplit : ∀ (v : EndSpace dA dB) (h : MixSpace dA dB),
      let w : EuclideanSpace ℂ (TotIdx dA dB) := WithLp.toLp 2 (Sum.elim v.ofLp h.ofLp)
      (4 + s) * ‖w‖ ^ 2 - (⟪w, (Gmat U V).toEuclideanLin w⟫_ℂ).re =
        (⟪h - A⁻¹.toEuclideanLin ((Bmat U V).toEuclideanLin v),
          A.toEuclideanLin (h - A⁻¹.toEuclideanLin ((Bmat U V).toEuclideanLin v))⟫_ℂ).re +
        (s * ‖v‖ ^ 2 - (⟪v, (Emat U V).toEuclideanLin v⟫_ℂ).re -
          (⟪(Bmat U V).toEuclideanLin v, A⁻¹.toEuclideanLin ((Bmat U V).toEuclideanLin v)⟫_ℂ).re) := by
    intro v h w
    have hG : (⟪w, (Gmat U V).toEuclideanLin w⟫_ℂ).re - 4 * ‖w‖ ^ 2 =
        (⟪v, (Emat U V).toEuclideanLin v⟫_ℂ).re +
        2 * (⟪(Bmat U V).toEuclideanLin v, h⟫_ℂ).re +
        (⟪h, (Mmat U V).toEuclideanLin h⟫_ℂ).re := by
      have hsub := Gmat_sub_four hU hV
      have heq : ⟪w, (Gmat U V - (4 : ℂ) • 1).toEuclideanLin w⟫_ℂ =
          ⟪v, (Emat U V).toEuclideanLin v⟫_ℂ +
          ⟪v, (Bmat U V)ᴴ.toEuclideanLin h⟫_ℂ +
          ⟪h, (Bmat U V).toEuclideanLin v⟫_ℂ +
          ⟪h, (Mmat U V).toEuclideanLin h⟫_ℂ := by
        rw [hsub]
        simp only [w, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
          Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.star_apply, Pi.add_apply, add_mul,
          Finset.sum_add_distrib, add_assoc]
      have hre := congrArg Complex.re heq
      simp only [Complex.add_re] at hre
      have hsym : (⟪v, (Bmat U V)ᴴ.toEuclideanLin h⟫_ℂ).re =
          (⟪(Bmat U V).toEuclideanLin v, h⟫_ℂ).re := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      have hsym2 : (⟪h, (Bmat U V).toEuclideanLin v⟫_ℂ).re =
          (⟪(Bmat U V).toEuclideanLin v, h⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      have hlhs : (⟪w, (Gmat U V - (4 : ℂ) • 1).toEuclideanLin w⟫_ℂ).re =
          (⟪w, (Gmat U V).toEuclideanLin w⟫_ℂ).re - 4 * ‖w‖ ^ 2 := by
        simp only [map_sub, LinearMap.sub_apply, toEuclideanLin_smul, Matrix.toLpLin_one,
          LinearMap.id_apply, inner_sub_right, inner_smul_right,
          Complex.sub_re, Complex.mul_re, re_inner_self_eq_norm_sq]
        norm_num
      rw [hlhs] at hre; linarith
    have hnorm : ‖w‖ ^ 2 = ‖v‖ ^ 2 + ‖h‖ ^ 2 := by
      simp [w, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    let u := A⁻¹.toEuclideanLin ((Bmat U V).toEuclideanLin v)
    have hAu : A.toEuclideanLin u = (Bmat U V).toEuclideanLin v := by
      dsimp [u]; rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul 2 2 2, hAinv_mul,
        Matrix.toLpLin_one, LinearMap.id_apply]
    have hcomp : (⟪h - u, A.toEuclideanLin (h - u)⟫_ℂ).re =
        (⟪h, A.toEuclideanLin h⟫_ℂ).re - 2 * (⟪(Bmat U V).toEuclideanLin v, h⟫_ℂ).re +
        (⟪(Bmat U V).toEuclideanLin v, u⟫_ℂ).re := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hAu]
      have hsym1 : (⟪u, A.toEuclideanLin h⟫_ℂ).re = (⟪(Bmat U V).toEuclideanLin v, h⟫_ℂ).re := by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hAh, hAu]
      have hsym2 : (⟪h, (Bmat U V).toEuclideanLin v⟫_ℂ).re =
          (⟪(Bmat U V).toEuclideanLin v, h⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      have hsym3 : (⟪u, (Bmat U V).toEuclideanLin v⟫_ℂ).re =
          (⟪(Bmat U V).toEuclideanLin v, u⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      simp only [Complex.sub_re]; linarith
    have hAh_re : (⟪h, A.toEuclideanLin h⟫_ℂ).re =
        s * ‖h‖ ^ 2 - (⟪h, (Mmat U V).toEuclideanLin h⟫_ℂ).re := by
      simp only [A, map_sub, LinearMap.sub_apply, toEuclideanLin_smul, Matrix.toLpLin_one,
        LinearMap.id_apply, inner_sub_right, inner_smul_right,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, re_inner_self_eq_norm_sq]
    linear_combination s * hnorm - hG - hcomp - hAh_re
  constructor
  · intro hG v hv
    let u := A⁻¹.toEuclideanLin ((Bmat U V).toEuclideanLin v)
    let w : EuclideanSpace ℂ (TotIdx dA dB) := WithLp.toLp 2 (Sum.elim v.ofLp u.ofLp)
    have h1 := hG w
    have h2 := hsplit v u
    dsimp only at h2
    rw [sub_self, map_zero, inner_zero_right, Complex.zero_re, zero_add, hv] at h2
    rw [← resolvent_eq_lin_inverse hs hU hV]; linarith
  · intro hS w
    let v : EndSpace dA dB := WithLp.toLp 2 (fun i => w (.inl i))
    let h : MixSpace dA dB := WithLp.toLp 2 (fun i => w (.inr i))
    have hw : w = WithLp.toLp 2 (Sum.elim v.ofLp h.ofLp) := by ext (i | i) <;> rfl
    have h2 := hsplit v h
    rw [← hw] at h2
    have hpos_v : 0 ≤ s * ‖v‖ ^ 2 - (⟪v, (Emat U V).toEuclideanLin v⟫_ℂ).re -
        (⟪(Bmat U V).toEuclideanLin v, A⁻¹.toEuclideanLin ((Bmat U V).toEuclideanLin v)⟫_ℂ).re := by
      by_cases hv : ‖v‖ = 0
      · simp [norm_eq_zero.mp hv]
      · have hnp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
        let c : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ)
        let v₀ : EndSpace dA dB := c • v
        have hv₀ : ‖v₀‖ = 1 := by
          simp only [v₀, c, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnp.le)]
          exact inv_mul_cancel₀ hnp.ne'
        have hs0 := hS v₀ hv₀
        rw [← resolvent_eq_lin_inverse hs hU hV] at hs0
        have hc2 : c * (starRingEnd ℂ) c = (((‖v‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
          simp only [c, Complex.conj_ofReal]; push_cast; ring
        have hscaleE : (⟪v₀, (Emat U V).toEuclideanLin v₀⟫_ℂ).re =
            (‖v‖ ^ 2)⁻¹ * (⟪v, (Emat U V).toEuclideanLin v⟫_ℂ).re := by
          simp only [v₀, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hc2,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hscaleB : (⟪(Bmat U V).toEuclideanLin v₀,
            A⁻¹.toEuclideanLin ((Bmat U V).toEuclideanLin v₀)⟫_ℂ).re =
            (‖v‖ ^ 2)⁻¹ * (⟪(Bmat U V).toEuclideanLin v,
              A⁻¹.toEuclideanLin ((Bmat U V).toEuclideanLin v)⟫_ℂ).re := by
          simp only [v₀, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hc2,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hscaleE, hscaleB] at hs0
        have hmul := mul_le_mul_of_nonneg_left hs0 (sq_nonneg ‖v‖)
        have hne2 : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos hnp).ne'
        field_simp [hne2] at hmul; linarith
    linarith [hApos (h - A⁻¹.toEuclideanLin ((Bmat U V).toEuclideanLin v))]

set_option maxHeartbeats 400000 in
/-- Exact equivalence between the unrestricted two-copy cloning game bound and the Schur
    complement / spectral-measure inequality over all finite positive `(dA, dB)`. -/
theorem gameBound_iff_physPairs {s : ℝ} (hs : 2 < s) :
    gameBound s ↔ ∀ z ∈ PhysPairs s, lin (Clone2.Duality.Phase.inverse s) z.1 ≤ z.2 := by
  rw [gameBound_iff_pure]
  constructor
  · rintro h _ ⟨dA, dB, hdA, hdB, U, V, hU, hV, v, hv, h1, h2⟩
    rw [h1, h2]
    have hq : ∀ ψ : EuclideanSpace ℂ (Idx dA dB),
        (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re ≤ ((4 + s) / 16) * ‖ψ‖ ^ 2 := by
      intro ψ
      by_cases hψ : ‖ψ‖ = 0
      · simp [norm_eq_zero.mp hψ]
      · have hnp : 0 < ‖ψ‖ := lt_of_le_of_ne (norm_nonneg ψ) (Ne.symm hψ)
        let c : ℂ := ((‖ψ‖⁻¹ : ℝ) : ℂ)
        let ψ₀ : EuclideanSpace ℂ (Idx dA dB) := c • ψ
        have hψ₀ : ‖ψ₀‖ = 1 := by
          simp only [ψ₀, c, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnp.le)]
          exact inv_mul_cancel₀ hnp.ne'
        have h0 := h dA dB hdA hdB U V hU hV ψ₀ hψ₀
        have hc2 : c * (starRingEnd ℂ) c = (((‖ψ‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
          simp only [c, Complex.conj_ofReal]; push_cast; ring
        have hsc : (⟪ψ₀, (payoffOp U V).toEuclideanLin ψ₀⟫_ℂ).re =
            (‖ψ‖ ^ 2)⁻¹ * (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re := by
          simp only [ψ₀, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, hc2,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hsc] at h0
        have hne2 : ‖ψ‖ ^ 2 ≠ 0 := (sq_pos_of_pos hnp).ne'
        have hm := mul_le_mul_of_nonneg_left h0 (sq_nonneg ‖ψ‖)
        have hmul_id : (‖ψ‖ ^ 2) * ((‖ψ‖ ^ 2)⁻¹ * (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re) =
            (⟪ψ, (payoffOp U V).toEuclideanLin ψ⟫_ℂ).re := by field_simp [hne2]
        nlinarith
    have hG := (quad_le_iff_gram s (by linarith only [hs]) U V).mp hq
    exact (gram_le_iff_schur hs hU hV).mp hG v hv
  · intro h dA dB hdA hdB U V hU hV ψ hψ
    have hS : ∀ v : EndSpace dA dB, ‖v‖ = 1 →
        lin (Clone2.Duality.Phase.inverse s) (spectralLawPt hU hV ((Bmat U V).toEuclideanLin v)) ≤
          s - (⟪v, (Emat U V).toEuclideanLin v⟫_ℂ).re := by
      intro v hv
      exact h (spectralLawPt hU hV ((Bmat U V).toEuclideanLin v),
        s - (⟪v, (Emat U V).toEuclideanLin v⟫_ℂ).re)
        ⟨dA, dB, hdA, hdB, U, V, hU, hV, v, hv, rfl, rfl⟩
    have hG : ∀ w : EuclideanSpace ℂ (TotIdx dA dB),
        (⟪w, (Gmat U V).toEuclideanLin w⟫_ℂ).re ≤ (4 + s) * ‖w‖ ^ 2 :=
      (gram_le_iff_schur (dA := dA) (dB := dB) hs hU hV).mpr hS
    have hq := (quad_le_iff_gram (dA := dA) (dB := dB) s (by linarith only [hs]) U V).mpr hG ψ
    rw [hψ, one_pow, mul_one] at hq
    exact hq

theorem omega2_le_iff_physPairs {s : ℝ} (hs : 2 < s) :
    omega2 ≤ (4 + s) / 16 ↔ ∀ z ∈ PhysPairs s, lin (Clone2.Duality.Phase.inverse s) z.1 ≤ z.2 := by
  rw [omega2_le_iff_gameBound, gameBound_iff_physPairs hs]

end Clone2.Physical
