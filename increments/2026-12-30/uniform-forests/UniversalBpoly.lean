import CentenoMatrix
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Universal Rooted-Forest Decomposition and Nonnegativity of `Bpoly`, `Vx`, and `Vy`

Proves three universal theorems valid for **EVERY** finite weighted graph `(V, E)` with
nonnegative edge weights and arbitrary 4-terminal attachment vectors `a, b, c, d : V → ℝ≥0`
(total mass `μ = a + b + c + d`):

1. **`rAv_cauchy_schwarz`**: for all `u, v : V → ℝ` (no sign restrictions),
   ```
     0 ≤ A(u u | v v) - A(u v | u v).
   ```
   Proved via Sylvester's determinant identity (`fromBlocks`) + `forestMatPoly_ne_zero_of_imPosDef`
   + shear invariance of `⟨u u | v v⟩ - ⟨u v | u v⟩`.

2. **`Bpoly_rooted_eq_sum_four` & `Bpoly_rooted_nonneg`**: for all `s, t : ℝ` (not merely `[0,1]`),
   with `P₁ = (1-s)² a + s² b`, `Q₁ = (1-s) a - s b`, `P₂ = (1-t)² c + t² d`, `Q₂ = (1-t) c - t d`,
   ```
     Bpoly(s, t) = ∑_{i,j} (P₁)_i (P₂)_j A(ii|jj)
                 + K_{P₁}(Q₂, Q₂)
                 + K_{P₂}(Q₁, Q₁)
                 + [A(Q₁ Q₁ | Q₂ Q₂) - A(Q₁ Q₂ | Q₁ Q₂)]   ≥ 0.
   ```
   Every one of the four summands is unconditionally nonnegative.

3. **`Vx_rooted_nonneg` & `Vy_rooted_nonneg`**: specializing `d = 0, t = 0` in
   `Bpoly_rooted_nonneg` immediately gives Titov's `Vx ≥ 0` and `Vy ≥ 0` for all graphs.

Prepared by Liuning Peng (@Magicalliuning) with Antigravity.
-/

namespace ForestStability

open SimpleGraph Matrix BigOperators

section TwoRank1Determinant

/-- Sylvester determinant identity `(1 + A B).det = (1 + B A).det` for `β × Fin 2` matrices,
    proved in 12 lines purely via unit-determinant block triangular matrices. -/
private lemma det_one_add_mul_comm_fin2 {β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix β (Fin 2) ℂ) (B : Matrix (Fin 2) β ℂ) :
    (1 + A * B).det = (1 + B * A).det := by
  let M := Matrix.fromBlocks (1 : Matrix β β ℂ) (-A) B (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let L := Matrix.fromBlocks (1 : Matrix β β ℂ) 0 (-B) (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let L' := Matrix.fromBlocks (1 : Matrix β β ℂ) A 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hL : L.det = 1 := by
    dsimp [L]; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hL' : L'.det = 1 := by
    dsimp [L']; rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hLM : L * M = Matrix.fromBlocks (1 : Matrix β β ℂ) (-A) 0 (1 + B * A) := by
    dsimp [L, M]; rw [Matrix.fromBlocks_multiply]
    congr 1 <;> simp [add_comm]
  have hL'M : L' * M = Matrix.fromBlocks (1 + A * B) 0 B (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp [L', M]; rw [Matrix.fromBlocks_multiply]
    congr 1 <;> simp
  have h1 : (1 + B * A).det = M.det := by
    have h := congrArg Matrix.det hLM
    rw [Matrix.det_mul, hL, one_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at h
    exact h.symm
  have h2 : (1 + A * B).det = M.det := by
    have h := congrArg Matrix.det hL'M
    rw [Matrix.det_mul, hL', one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at h
    exact h.symm
  exact h2.trans h1.symm

/-- Exact 2-rank-1 perturbation determinant `det(diag d + s u uᵀ + t v vᵀ)` when `∀ i, d i ≠ 0`. -/
private lemma det_diag_add_two_rank1 {β : Type*} [Fintype β] [DecidableEq β]
    (d u v : β → ℂ) (hd : ∀ i : β, d i ≠ 0) (s t : ℂ) :
    (Matrix.diagonal d + s • Matrix.vecMulVec u u + t • Matrix.vecMulVec v v).det =
      (∏ i : β, d i) +
      s * (∑ i : β, u i ^ 2 * ∏ k ∈ Finset.univ.erase i, d k) +
      t * (∑ i : β, v i ^ 2 * ∏ k ∈ Finset.univ.erase i, d k) +
      s * t * (∑ i : β, ∑ j ∈ Finset.univ.erase i,
        (u i ^ 2 * v j ^ 2 - u i * v i * (u j * v j)) *
          ∏ k ∈ (Finset.univ.erase i).erase j, d k) := by
  let A : Matrix β (Fin 2) ℂ := Matrix.of fun i k => if k = 0 then s * u i / d i else t * v i / d i
  let B : Matrix (Fin 2) β ℂ := Matrix.of fun k j => if k = 0 then u j else v j
  have hfac : Matrix.diagonal d + s • Matrix.vecMulVec u u + t • Matrix.vecMulVec v v =
      Matrix.diagonal d * (1 + A * B) := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec, Matrix.of_apply, smul_eq_mul,
      Matrix.diagonal_apply, Matrix.one_apply, Matrix.mul_apply, A, B, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    have hdi := hd i
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; field_simp [hdi]; ring
    · simp only [hij, ↓reduceIte]; field_simp [hdi]; ring
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, det_one_add_mul_comm_fin2, Matrix.det_fin_two]
  set P : ℂ := ∏ k : β, d k
  have hBA00 : (1 + B * A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 + s * ∑ i : β, u i ^ 2 / d i := by
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, A, B, Matrix.of_apply,
      Fin.isValue, ↓reduceIte]
    rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hBA11 : (1 + B * A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 + t * ∑ i : β, v i ^ 2 / d i := by
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, A, B, Matrix.of_apply,
      Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hBA01 : (1 + B * A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = t * ∑ i : β, u i * v i / d i := by
    simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), zero_add,
      Matrix.mul_apply, A, B, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hBA10 : (1 + B * A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = s * ∑ i : β, u i * v i / d i := by
    simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add,
      Matrix.mul_apply, A, B, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [hBA00, hBA11, hBA01, hBA10]
  have hP1 (i : β) : P / d i = ∏ k ∈ Finset.univ.erase i, d k := by
    dsimp [P]; rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]
    exact mul_div_cancel_left₀ _ (hd i)
  have hP2 (i j : β) (hij : j ≠ i) : P / (d i * d j) = ∏ k ∈ (Finset.univ.erase i).erase j, d k := by
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
    dsimp [P]
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) d hj, ← mul_assoc]
    exact mul_div_cancel_left₀ _ (mul_ne_zero (hd i) (hd j))
  have hSu : P * (∑ i : β, u i ^ 2 / d i) = ∑ i : β, u i ^ 2 * ∏ k ∈ Finset.univ.erase i, d k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hP1 i]; ring
  have hSv : P * (∑ i : β, v i ^ 2 / d i) = ∑ i : β, v i ^ 2 * ∏ k ∈ Finset.univ.erase i, d k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hP1 i]; ring
  have hSt : P * ((∑ i : β, u i ^ 2 / d i) * (∑ j : β, v j ^ 2 / d j) -
        (∑ i : β, u i * v i / d i) * (∑ j : β, u j * v j / d j)) =
      ∑ i : β, ∑ j ∈ Finset.univ.erase i,
        (u i ^ 2 * v j ^ 2 - u i * v i * (u j * v j)) *
          ∏ k ∈ (Finset.univ.erase i).erase j, d k := by
    have hexp : (∑ i : β, u i ^ 2 / d i) * (∑ j : β, v j ^ 2 / d j) -
        (∑ i : β, u i * v i / d i) * (∑ j : β, u j * v j / d j) =
      ∑ i : β, ∑ j : β, (u i ^ 2 * v j ^ 2 - u i * v i * (u j * v j)) / (d i * d j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hdi := hd i; have hdj := hd j; field_simp [hdi, hdj]
    rw [hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag0 : P * ((u i ^ 2 * v i ^ 2 - u i * v i * (u i * v i)) / (d i * d i)) = 0 := by ring
    rw [hdiag0, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← hP2 i j (Finset.ne_of_mem_erase hj)]; ring
  calc P * ((1 + s * ∑ i : β, u i ^ 2 / d i) * (1 + t * ∑ i : β, v i ^ 2 / d i) -
        t * (∑ i : β, u i * v i / d i) * (s * ∑ i : β, u i * v i / d i))
      = P + s * (P * ∑ i : β, u i ^ 2 / d i) + t * (P * ∑ i : β, v i ^ 2 / d i) +
        s * t * (P * ((∑ i : β, u i ^ 2 / d i) * (∑ j : β, v j ^ 2 / d j) -
          (∑ i : β, u i * v i / d i) * (∑ j : β, u j * v j / d j))) := by ring
    _ = _ := by rw [hSu, hSv, hSt]

end TwoRank1Determinant

section ACauchySchwarz

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma partMat_diag_two_rank1 (cs : Finset (Finset V))
    (hdisj : (cs : Set (Finset V)).PairwiseDisjoint id)
    (m : V → ℂ) (p q : V → ℝ) (s t : ℂ) :
    let M : Matrix V V ℂ :=
      Matrix.diagonal m +
      s • Matrix.vecMulVec (fun v => (p v : ℂ)) (fun v => (p v : ℂ)) +
      t • Matrix.vecMulVec (fun v => (q v : ℂ)) (fun v => (q v : ℂ))
    let w : {C : Finset V // C ∈ cs} → ℂ := fun C => 1 + ∑ v ∈ C.val, m v
    let pC : {C : Finset V // C ∈ cs} → ℂ := fun C => ∑ v ∈ C.val, (p v : ℂ)
    let qC : {C : Finset V // C ∈ cs} → ℂ := fun C => ∑ v ∈ C.val, (q v : ℂ)
    partMat cs M = Matrix.diagonal w + s • Matrix.vecMulVec pC pC + t • Matrix.vecMulVec qC qC := by
  intro M w pC qC
  ext A B
  simp only [partMat, M, w, pC, qC, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec, smul_eq_mul, Finset.sum_add_distrib]
  have hdiag : (if A = B then (1 : ℂ) else 0) + ∑ u ∈ A.val, ∑ v ∈ B.val, Matrix.diagonal m u v =
      Matrix.diagonal w A B := by
    by_cases hAB : A = B
    · subst hAB; dsimp [w]; rw [if_pos rfl, Matrix.diagonal_apply_eq]; congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [Matrix.diagonal_apply_ne _ hvu.symm]
      · intro h; exact (h hu).elim
    · rw [if_neg hAB, Matrix.diagonal_apply_ne _ hAB, zero_add]
      have hdis : Disjoint A.val B.val := hdisj A.2 B.2 (fun h => hAB (Subtype.ext h))
      exact Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv =>
        Matrix.diagonal_apply_ne _ (fun huv => Finset.disjoint_left.mp hdis hu (huv ▸ hv))
  have hfac (f : V → ℝ) (c : ℂ) :
      (∑ u ∈ A.val, ∑ v ∈ B.val, c * ((f u : ℂ) * (f v : ℂ))) =
        c * ((∑ u ∈ A.val, (f u : ℂ)) * (∑ v ∈ B.val, (f v : ℂ))) := by
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hfac p s, hfac q t]; linear_combination hdiag

/-- Component-sum formula for `rMv E μ p q`. -/
lemma rMv_eq_compSum (E : List (WEdge V)) (μ : V → ℝ) (p q : V → ℝ) :
    rMv E μ p q =
    (∑ F : Finset (Fin E.length),
      @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
        (edgeWeight E F *
          ∑ C ∈ compSets (edgeSub E F),
            (∑ u ∈ C, p u) * (∑ v ∈ C, q v) *
              ∏ C' ∈ (compSets (edgeSub E F)).erase C, compWeight μ C') 0) /
    forestR E μ := by
  unfold rMv rM forestN forestNNum
  have hdiv : (∑ i : V, ∑ j : V, p i * ((∑ F : Finset (Fin E.length),
      @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable i j)
        (Classical.propDecidable _)
        (edgeWeight E F * ∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) i), compWeight μ C) 0) / forestR E μ) * q j) =
      (∑ i : V, ∑ j : V, p i * (∑ F : Finset (Fin E.length),
      @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable i j)
        (Classical.propDecidable _)
        (edgeWeight E F * ∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) i), compWeight μ C) 0) * q j) / forestR E μ := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun F _ => by ring
  rw [hdiv]
  congr 1
  have hsw : ∑ i : V, ∑ j : V, p i * (∑ F : Finset (Fin E.length),
      @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable i j)
        (Classical.propDecidable _)
        (edgeWeight E F * ∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) i), compWeight μ C) 0) * q j =
      ∑ F : Finset (Fin E.length), ∑ i : V, ∑ j : V,
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable i j)
          (Classical.propDecidable _)
          (edgeWeight E F * (p i * q j) *
            ∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) i), compWeight μ C) 0 := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc ∑ i : V, ∑ j : V, ∑ F : Finset (Fin E.length), _
        = ∑ i : V, ∑ F : Finset (Fin E.length), ∑ j : V, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ F : Finset (Fin E.length), ∑ i : V, ∑ j : V, _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [hsw]; refine Finset.sum_congr rfl fun F _ => ?_
  by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
  · rw [if_pos hF, Finset.mul_sum]
    let cs := compSets (edgeSub E F)
    have hdisj := compSets_pairwise_disjoint (edgeSub E F)
    have hbi : (Finset.univ : Finset V) = cs.biUnion id := by
      ext u; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
      exact compSets_cover (edgeSub E F) u
    have houter (f : V → ℝ) : ∑ i : V, f i = ∑ C ∈ cs, ∑ i ∈ C, f i := by
      have h1 := Finset.sum_biUnion (s := cs) (t := id) (f := f) (fun a ha b hb hab => hdisj ha hb hab)
      simpa only [← hbi, id_eq] using h1
    rw [houter]
    refine Finset.sum_congr rfl fun C hC => ?_
    have hterm : ∑ i ∈ C, ∑ j : V,
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable i j) (Classical.propDecidable _)
          (edgeWeight E F * (p i * q j) * ∏ C' ∈ cs.erase (compOf (edgeSub E F) i), compWeight μ C') 0 =
        ∑ i ∈ C, ∑ j ∈ C, edgeWeight E F * (p i * q j) * ∏ C' ∈ cs.erase C, compWeight μ C' := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hCi : compOf (edgeSub E F) i = C := compSets_eq_of_mem hC hi
      have hmem (j : V) : (fromEdgeSet (edgeSub E F)).Reachable i j ↔ j ∈ C := by
        rw [← hCi, mem_compOf]
      have hite (j : V) : @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable i j)
          (Classical.propDecidable _)
          (edgeWeight E F * (p i * q j) * ∏ C' ∈ cs.erase (compOf (edgeSub E F) i), compWeight μ C') 0 =
          if j ∈ C then edgeWeight E F * (p i * q j) * ∏ C' ∈ cs.erase C, compWeight μ C' else 0 := by
        by_cases hj : j ∈ C
        · rw [if_pos ⟨hF, (hmem j).mpr hj⟩, if_pos hj, hCi]
        · rw [if_neg (fun h => hj ((hmem j).mp h.2)), if_neg hj]
      rw [Finset.sum_congr rfl fun j _ => hite j, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp) (fun _ _ => rfl)
    rw [hterm]
    have hfac : (∑ i ∈ C, ∑ j ∈ C, p i * q j) = (∑ i ∈ C, p i) * (∑ j ∈ C, q j) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    calc ∑ i ∈ C, ∑ j ∈ C, edgeWeight E F * (p i * q j) * ∏ C' ∈ cs.erase C, compWeight μ C'
        = edgeWeight E F * (∑ i ∈ C, ∑ j ∈ C, p i * q j) * ∏ C' ∈ cs.erase C, compWeight μ C' := by
            rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]
      _ = edgeWeight E F * ((∑ i ∈ C, p i) * (∑ j ∈ C, q j) * ∏ C' ∈ cs.erase C, compWeight μ C') := by
            rw [hfac]; ring
  · simp [hF]

/-- Component-sum formula for `r22v E μ p q r s`. -/
lemma r22v_eq_compSum (E : List (WEdge V)) (μ : V → ℝ) (p q r s : V → ℝ) :
    r22v E μ p q r s =
    (∑ F : Finset (Fin E.length),
      @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
        (edgeWeight E F *
          ∑ C₁ ∈ compSets (edgeSub E F), ∑ C₂ ∈ (compSets (edgeSub E F)).erase C₁,
            (∑ i ∈ C₁, p i) * (∑ j ∈ C₁, q j) * ((∑ k ∈ C₂, r k) * (∑ l ∈ C₂, s l)) *
              ∏ C' ∈ ((compSets (edgeSub E F)).erase C₁).erase C₂, compWeight μ C') 0) /
    forestR E μ := by
  unfold r22v r22 r22Num
  have hdiv : (∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V, p i * q j * r k * s l *
      ((∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
          (fromEdgeSet (edgeSub E F)).Reachable i j ∧ (fromEdgeSet (edgeSub E F)).Reachable k l ∧
          ¬ (fromEdgeSet (edgeSub E F)).Reachable i k) (Classical.propDecidable _)
          (edgeWeight E F * ∏ C ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) i)).erase (compOf (edgeSub E F) k), compWeight μ C) 0) / forestR E μ)) =
      (∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V, p i * q j * r k * s l *
      (∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
          (fromEdgeSet (edgeSub E F)).Reachable i j ∧ (fromEdgeSet (edgeSub E F)).Reachable k l ∧
          ¬ (fromEdgeSet (edgeSub E F)).Reachable i k) (Classical.propDecidable _)
          (edgeWeight E F * ∏ C ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) i)).erase (compOf (edgeSub E F) k), compWeight μ C) 0)) / forestR E μ := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun F _ => by ring
  rw [hdiv]
  congr 1
  have hsw : ∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V, p i * q j * r k * s l *
      (∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
          (fromEdgeSet (edgeSub E F)).Reachable i j ∧ (fromEdgeSet (edgeSub E F)).Reachable k l ∧
          ¬ (fromEdgeSet (edgeSub E F)).Reachable i k) (Classical.propDecidable _)
          (edgeWeight E F * ∏ C ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) i)).erase (compOf (edgeSub E F) k), compWeight μ C) 0) =
      ∑ F : Finset (Fin E.length), ∑ i : V, ∑ k : V, ∑ j : V, ∑ l : V,
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
          (fromEdgeSet (edgeSub E F)).Reachable i j ∧ (fromEdgeSet (edgeSub E F)).Reachable k l ∧
          ¬ (fromEdgeSet (edgeSub E F)).Reachable i k) (Classical.propDecidable _)
          (edgeWeight E F * (p i * q j * (r k * s l)) *
            ∏ C ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) i)).erase (compOf (edgeSub E F) k), compWeight μ C) 0 := by
    simp_rw [Finset.mul_sum]
    calc ∑ i, ∑ j, ∑ k, ∑ l, ∑ F, _
        = ∑ i, ∑ j, ∑ k, ∑ F, ∑ l, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ F, ∑ k, ∑ l, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ F, ∑ j, ∑ k, ∑ l, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ F, ∑ i, ∑ j, ∑ k, ∑ l, _ := Finset.sum_comm
      _ = ∑ F, ∑ i, ∑ k, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
  rw [hsw]; refine Finset.sum_congr rfl fun F _ => ?_
  by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
  · rw [if_pos hF, Finset.mul_sum]
    let cs := compSets (edgeSub E F)
    have hdisj := compSets_pairwise_disjoint (edgeSub E F)
    have hbi : (Finset.univ : Finset V) = cs.biUnion id := by
      ext u; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
      exact compSets_cover (edgeSub E F) u
    have houter (f : V → ℝ) : ∑ i : V, f i = ∑ C ∈ cs, ∑ i ∈ C, f i := by
      have h1 := Finset.sum_biUnion (s := cs) (t := id) (f := f) (fun a ha b hb hab => hdisj ha hb hab)
      simpa only [← hbi, id_eq] using h1
    rw [houter]
    refine Finset.sum_congr rfl fun C₁ hC₁ => ?_
    have hinner : ∑ i ∈ C₁, ∑ k : V, ∑ j : V, ∑ l : V,
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable i j ∧
          (fromEdgeSet (edgeSub E F)).Reachable k l ∧ ¬ (fromEdgeSet (edgeSub E F)).Reachable i k)
          (Classical.propDecidable _)
          (edgeWeight E F * (p i * q j * (r k * s l)) *
            ∏ C' ∈ (cs.erase (compOf (edgeSub E F) i)).erase (compOf (edgeSub E F) k), compWeight μ C') 0 =
        ∑ C₂ ∈ cs.erase C₁,
          edgeWeight E F * ((∑ i ∈ C₁, p i) * (∑ j ∈ C₁, q j) * ((∑ k ∈ C₂, r k) * (∑ l ∈ C₂, s l)) *
            ∏ C' ∈ (cs.erase C₁).erase C₂, compWeight μ C') := by
      have hswap : ∀ i ∈ C₁, ∑ k : V, ∑ j : V, ∑ l : V,
          @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable i j ∧
            (fromEdgeSet (edgeSub E F)).Reachable k l ∧ ¬ (fromEdgeSet (edgeSub E F)).Reachable i k)
            (Classical.propDecidable _)
            (edgeWeight E F * (p i * q j * (r k * s l)) *
              ∏ C' ∈ (cs.erase (compOf (edgeSub E F) i)).erase (compOf (edgeSub E F) k), compWeight μ C') 0 =
          ∑ C₂ ∈ cs.erase C₁, ∑ k ∈ C₂, ∑ j ∈ C₁, ∑ l ∈ C₂,
            edgeWeight E F * (p i * q j * (r k * s l)) *
              ∏ C' ∈ (cs.erase C₁).erase C₂, compWeight μ C' := by
        intro i hi
        have hCi : compOf (edgeSub E F) i = C₁ := compSets_eq_of_mem hC₁ hi
        rw [houter, ← Finset.add_sum_erase cs _ hC₁]
        have hzero : ∑ k ∈ C₁, ∑ j : V, ∑ l : V,
            @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable i j ∧
              (fromEdgeSet (edgeSub E F)).Reachable k l ∧ ¬ (fromEdgeSet (edgeSub E F)).Reachable i k)
              (Classical.propDecidable _)
              (edgeWeight E F * (p i * q j * (r k * s l)) *
                ∏ C' ∈ (cs.erase (compOf (edgeSub E F) i)).erase (compOf (edgeSub E F) k), compWeight μ C') 0 = 0 :=
          Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => by
            have hik : (fromEdgeSet (edgeSub E F)).Reachable i k := mem_compOf.mp (hCi.symm ▸ hk)
            rw [if_neg (fun h => h.2.2.2 hik)]
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun C₂ hC₂ => Finset.sum_congr rfl fun k hk => ?_
        have hC₂_cs : C₂ ∈ cs := Finset.mem_of_mem_erase hC₂
        have hC₂_ne : C₂ ≠ C₁ := (Finset.mem_erase.mp hC₂).1
        have hCk : compOf (edgeSub E F) k = C₂ := compSets_eq_of_mem hC₂_cs hk
        have hnotik : ¬ (fromEdgeSet (edgeSub E F)).Reachable i k := fun h =>
          hC₂_ne (hCk.symm.trans ((compOf_eq_iff.mpr h).symm.trans hCi))
        have hmj (j : V) : (fromEdgeSet (edgeSub E F)).Reachable i j ↔ j ∈ C₁ := by rw [← hCi, mem_compOf]
        have hml (l : V) : (fromEdgeSet (edgeSub E F)).Reachable k l ↔ l ∈ C₂ := by rw [← hCk, mem_compOf]
        have hinner_j : ∀ j : V,
            ∑ l : V, @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable i j ∧
                (fromEdgeSet (edgeSub E F)).Reachable k l ∧ ¬ (fromEdgeSet (edgeSub E F)).Reachable i k)
              (Classical.propDecidable _)
              (edgeWeight E F * (p i * q j * (r k * s l)) *
                ∏ C' ∈ (cs.erase (compOf (edgeSub E F) i)).erase (compOf (edgeSub E F) k), compWeight μ C') 0 =
            if j ∈ C₁ then
              ∑ l ∈ C₂, edgeWeight E F * (p i * q j * (r k * s l)) *
                ∏ C' ∈ (cs.erase C₁).erase C₂, compWeight μ C' else 0 := by
          intro j; by_cases hj : j ∈ C₁
          · rw [if_pos hj]
            have hite_l (l : V) :
                @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable i j ∧
                  (fromEdgeSet (edgeSub E F)).Reachable k l ∧ ¬ (fromEdgeSet (edgeSub E F)).Reachable i k)
                  (Classical.propDecidable _)
                  (edgeWeight E F * (p i * q j * (r k * s l)) *
                    ∏ C' ∈ (cs.erase (compOf (edgeSub E F) i)).erase (compOf (edgeSub E F) k), compWeight μ C') 0 =
                if l ∈ C₂ then edgeWeight E F * (p i * q j * (r k * s l)) *
                  ∏ C' ∈ (cs.erase C₁).erase C₂, compWeight μ C' else 0 := by
              by_cases hl : l ∈ C₂
              · rw [if_pos ⟨hF, (hmj j).mpr hj, (hml l).mpr hl, hnotik⟩, if_pos hl, hCi, hCk]
              · rw [if_neg (fun h => hl ((hml l).mp h.2.2.1)), if_neg hl]
            rw [Finset.sum_congr rfl fun l _ => hite_l l, ← Finset.sum_filter]
            exact Finset.sum_congr (by ext l; simp) (fun _ _ => rfl)
          · rw [if_neg hj]; exact Finset.sum_eq_zero fun l _ => if_neg (fun h => hj ((hmj j).mp h.2.1))
        rw [Finset.sum_congr rfl fun j _ => hinner_j j, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext j; simp) (fun _ _ => rfl)
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun C₂ hC₂ => ?_
      have hfac1 : (∑ i ∈ C₁, ∑ k ∈ C₂, ∑ j ∈ C₁, ∑ l ∈ C₂, p i * q j * (r k * s l)) =
          (∑ i ∈ C₁, p i) * (∑ j ∈ C₁, q j) * ((∑ k ∈ C₂, r k) * (∑ l ∈ C₂, s l)) := by
        calc ∑ i ∈ C₁, ∑ k ∈ C₂, ∑ j ∈ C₁, ∑ l ∈ C₂, p i * q j * (r k * s l)
            = ∑ i ∈ C₁, ∑ j ∈ C₁, ∑ k ∈ C₂, ∑ l ∈ C₂, (p i * q j) * (r k * s l) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = (∑ i ∈ C₁, ∑ j ∈ C₁, p i * q j) * (∑ k ∈ C₂, ∑ l ∈ C₂, r k * s l) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
          _ = _ := by
              congr 1 <;> (rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum])
      calc ∑ i ∈ C₁, ∑ k ∈ C₂, ∑ j ∈ C₁, ∑ l ∈ C₂,
            edgeWeight E F * (p i * q j * (r k * s l)) * ∏ C' ∈ (cs.erase C₁).erase C₂, compWeight μ C'
          = edgeWeight E F * (∑ i ∈ C₁, ∑ k ∈ C₂, ∑ j ∈ C₁, ∑ l ∈ C₂, p i * q j * (r k * s l)) *
              ∏ C' ∈ (cs.erase C₁).erase C₂, compWeight μ C' := by
              rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]
        _ = _ := by rw [hfac1]; ring
    rw [hinner, ← Finset.mul_sum]
  · simp [hF]

/-- Two-direction Rayleigh inequality for rooted forests from matrix real stability! -/
theorem rayleigh_two_rank1 (E : List (WEdge V)) (hc : cleanW E)
    (hw : ∀ e ∈ E, 0 ≤ e.2.2) (μ : V → ℝ) (hμ : ∀ v : V, 0 ≤ μ v) (p q : V → ℝ) :
    r22v E μ p p q q - r22v E μ p q p q ≤ rMv E μ p p * rMv E μ q q := by
  have hZ := forestR_pos E hw μ hμ
  let M_eps (ε : ℝ) (s t : ℂ) : Matrix V V ℂ :=
    Matrix.diagonal (fun v => (μ v : ℂ)) + ((ε : ℂ) * Complex.I) • (1 : Matrix V V ℂ) +
    s • Matrix.vecMulVec (fun v => (p v : ℂ)) (fun v => (p v : ℂ)) +
    t • Matrix.vecMulVec (fun v => (q v : ℂ)) (fun v => (q v : ℂ))
  let A (ε : ℝ) : ℂ := forestMatPoly E (M_eps ε Complex.I 0)
  let B (ε : ℝ) : ℂ := forestMatPoly E (M_eps ε Complex.I 1) - forestMatPoly E (M_eps ε Complex.I 0)
  have hdiag_eq (ε : ℝ) :
      Matrix.diagonal (fun v => (μ v : ℂ)) + ((ε : ℂ) * Complex.I) • (1 : Matrix V V ℂ) =
      Matrix.diagonal (fun v => (μ v : ℂ) + (ε : ℂ) * Complex.I) := by
    ext u v; by_cases huv : u = v <;> simp [huv]
  have hwd_ne (ε : ℝ) (C : Finset V) :
      (1 : ℂ) + ∑ v ∈ C, ((μ v : ℂ) + (ε : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.re_sum, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one,
      sub_zero, add_zero, Complex.zero_re] at hre
    linarith [Finset.sum_nonneg (s := C) fun v _ => hμ v]
  have hlin_eq (ε : ℝ) (t : ℂ) : A ε + B ε * t = forestMatPoly E (M_eps ε Complex.I t) := by
    dsimp [A, B, forestMatPoly]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · simp only [hF, ↓reduceIte]
      let cs := compSets (edgeSub E F)
      have hdisj := compSets_pairwise_disjoint (edgeSub E F)
      have hPM (u : ℂ) : partMat cs (M_eps ε Complex.I u) =
          Matrix.diagonal (fun C : {C : Finset V // C ∈ cs} => 1 + ∑ v ∈ C.val, ((μ v : ℂ) + (ε : ℂ) * Complex.I)) +
          Complex.I • Matrix.vecMulVec (fun C : {C : Finset V // C ∈ cs} => ∑ v ∈ C.val, (p v : ℂ))
            (fun C : {C : Finset V // C ∈ cs} => ∑ v ∈ C.val, (p v : ℂ)) +
          u • Matrix.vecMulVec (fun C : {C : Finset V // C ∈ cs} => ∑ v ∈ C.val, (q v : ℂ))
            (fun C : {C : Finset V // C ∈ cs} => ∑ v ∈ C.val, (q v : ℂ)) := by
        have hMe : M_eps ε Complex.I u =
            Matrix.diagonal (fun v => (μ v : ℂ) + (ε : ℂ) * Complex.I) +
            Complex.I • Matrix.vecMulVec (fun v => (p v : ℂ)) (fun v => (p v : ℂ)) +
            u • Matrix.vecMulVec (fun v => (q v : ℂ)) (fun v => (q v : ℂ)) := by
          dsimp [M_eps]; rw [hdiag_eq]
        rw [hMe]; exact partMat_diag_two_rank1 cs hdisj _ p q Complex.I u
      let dc : {C : Finset V // C ∈ cs} → ℂ := fun C => 1 + ∑ v ∈ C.val, ((μ v : ℂ) + (ε : ℂ) * Complex.I)
      let uc : {C : Finset V // C ∈ cs} → ℂ := fun C => ∑ v ∈ C.val, (p v : ℂ)
      let vc : {C : Finset V // C ∈ cs} → ℂ := fun C => ∑ v ∈ C.val, (q v : ℂ)
      rw [hPM 0, hPM 1, hPM t]
      change ((edgeWeight E F : ℂ) * (Matrix.diagonal dc + Complex.I • Matrix.vecMulVec uc uc + (0 : ℂ) • Matrix.vecMulVec vc vc).det) +
          ((edgeWeight E F : ℂ) * (Matrix.diagonal dc + Complex.I • Matrix.vecMulVec uc uc + (1 : ℂ) • Matrix.vecMulVec vc vc).det -
           (edgeWeight E F : ℂ) * (Matrix.diagonal dc + Complex.I • Matrix.vecMulVec uc uc + (0 : ℂ) • Matrix.vecMulVec vc vc).det) * t =
          (edgeWeight E F : ℂ) * (Matrix.diagonal dc + Complex.I • Matrix.vecMulVec uc uc + t • Matrix.vecMulVec vc vc).det
      rw [det_diag_add_two_rank1 dc uc vc (fun C => hwd_ne ε C.val) Complex.I 0,
          det_diag_add_two_rank1 dc uc vc (fun C => hwd_ne ε C.val) Complex.I 1,
          det_diag_add_two_rank1 dc uc vc (fun C => hwd_ne ε C.val) Complex.I t]
      ring
    · simp [hF]
  -- Evaluate `A 0` and `B 0` at `ε = 0`!
  set a : ℝ := forestR E μ
  set b : ℝ := forestR E μ * rMv E μ p p
  set c : ℝ := forestR E μ * rMv E μ q q
  set d : ℝ := forestR E μ * (r22v E μ p p q q - r22v E μ p q p q)
  have hcomp_eq (cs : Finset (Finset V)) (F_p : {C : Finset V // C ∈ cs} → ℂ) :
      (∏ C : {C : Finset V // C ∈ cs}, (1 + ∑ v ∈ C.val, (μ v : ℂ))) =
      ((∏ C ∈ cs, compWeight μ C : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_bij (fun C _ => C.val) (fun C _ => C.2) (fun _ _ _ _ h => Subtype.ext h)
      (fun C hC => ⟨⟨C, hC⟩, Finset.mem_univ _, rfl⟩)
      (fun C _ => by simp [compWeight, Complex.ofReal_add, Complex.ofReal_sum])
  have hsum1_eq (cs : Finset (Finset V)) (f : V → ℝ) :
      (∑ C : {C : Finset V // C ∈ cs}, (∑ v ∈ C.val, (f v : ℂ)) ^ 2 *
        ∏ C' ∈ Finset.univ.erase C, (1 + ∑ v ∈ C'.val, (μ v : ℂ))) =
      ((∑ C ∈ cs, (∑ v ∈ C, f v) * (∑ v ∈ C, f v) * ∏ C' ∈ cs.erase C, compWeight μ C' : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_bij (fun C _ => C.val) (fun C _ => C.2) (fun _ _ _ _ h => Subtype.ext h)
      (fun C hC => ⟨⟨C, hC⟩, Finset.mem_univ _, rfl⟩) (fun C _ => ?_)
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_prod, sq]
    congr 1
    exact Finset.prod_bij (fun C' _ => C'.val)
      (fun C' hC' => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hC').1 (Subtype.ext h), C'.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun D hD => ⟨⟨D, Finset.mem_of_mem_erase hD⟩,
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hD).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
      (fun C' _ => by simp [compWeight, Complex.ofReal_add, Complex.ofReal_sum])
  have hsum2_eq (cs : Finset (Finset V)) :
      (∑ C₁ : {C : Finset V // C ∈ cs}, ∑ C₂ ∈ Finset.univ.erase C₁,
        ((∑ v ∈ C₁.val, (p v : ℂ)) ^ 2 * (∑ v ∈ C₂.val, (q v : ℂ)) ^ 2 -
          (∑ v ∈ C₁.val, (p v : ℂ)) * (∑ v ∈ C₁.val, (q v : ℂ)) *
          ((∑ v ∈ C₂.val, (p v : ℂ)) * (∑ v ∈ C₂.val, (q v : ℂ)))) *
        ∏ C' ∈ (Finset.univ.erase C₁).erase C₂, (1 + ∑ v ∈ C'.val, (μ v : ℂ))) =
      ((∑ C₁ ∈ cs, ∑ C₂ ∈ cs.erase C₁,
        ((∑ u ∈ C₁, p u) * (∑ v ∈ C₁, p v) * ((∑ x ∈ C₂, q x) * (∑ y ∈ C₂, q y)) -
         (∑ u ∈ C₁, p u) * (∑ v ∈ C₁, q v) * ((∑ x ∈ C₂, p x) * (∑ y ∈ C₂, q y))) *
        ∏ C' ∈ (cs.erase C₁).erase C₂, compWeight μ C' : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_bij (fun C _ => C.val) (fun C _ => C.2) (fun _ _ _ _ h => Subtype.ext h)
      (fun C hC => ⟨⟨C, hC⟩, Finset.mem_univ _, rfl⟩) (fun C₁ _ => ?_)
    rw [Complex.ofReal_sum]
    refine Finset.sum_bij (fun C₂ _ => C₂.val)
      (fun C₂ hC₂ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hC₂).1 (Subtype.ext h), C₂.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun D hD => ⟨⟨D, Finset.mem_of_mem_erase hD⟩,
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hD).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
      (fun C₂ _ => ?_)
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_prod]
    congr 1
    · ring
    · exact Finset.prod_bij (fun C' _ => C'.val)
        (fun C' hC' => Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hC').1 (Subtype.ext h),
           Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hC').2).1 (Subtype.ext h), C'.2⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun D hD => ⟨⟨D, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hD)⟩,
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hD).1 (congrArg Subtype.val h),
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).1
              (congrArg Subtype.val h), Finset.mem_univ _⟩⟩, rfl⟩)
        (fun C' _ => by simp [compWeight, Complex.ofReal_add, Complex.ofReal_sum])
  have hA0 : A 0 = (a : ℂ) + (b : ℂ) * Complex.I := by
    have hb_eq : b = ∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F * ∑ C ∈ compSets (edgeSub E F),
            (∑ u ∈ C, p u) * (∑ v ∈ C, p v) * ∏ C' ∈ (compSets (edgeSub E F)).erase C, compWeight μ C') 0 := by
      dsimp [b]; rw [rMv_eq_compSum, mul_div_cancel₀ _ hZ.ne']
    dsimp [A, a, forestMatPoly, forestR]
    rw [hb_eq, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · simp only [hF, ↓reduceIte]
      have hM0 : M_eps 0 Complex.I 0 =
          Matrix.diagonal (fun v => (μ v : ℂ)) +
          Complex.I • Matrix.vecMulVec (fun v => (p v : ℂ)) (fun v => (p v : ℂ)) +
          (0 : ℂ) • Matrix.vecMulVec (fun v => (q v : ℂ)) (fun v => (q v : ℂ)) := by
        dsimp [M_eps]; simp
      rw [hM0, partMat_diag_two_rank1 _ (compSets_pairwise_disjoint _) _ p q Complex.I 0,
          det_diag_add_two_rank1 _ _ _ (fun C => by simpa using hwd_ne 0 C.val) Complex.I 0]
      simp only [zero_mul, add_zero, hcomp_eq _ (fun _ => 0), hsum1_eq _ p, Complex.ofReal_mul]
      ring
    · simp [hF]
  have hB0 : B 0 = (c : ℂ) + (d : ℂ) * Complex.I := by
    have hc_eq : c = ∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F * ∑ C ∈ compSets (edgeSub E F),
            (∑ u ∈ C, q u) * (∑ v ∈ C, q v) * ∏ C' ∈ (compSets (edgeSub E F)).erase C, compWeight μ C') 0 := by
      dsimp [c]; rw [rMv_eq_compSum, mul_div_cancel₀ _ hZ.ne']
    have hd_eq : d = ∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F * ∑ C₁ ∈ compSets (edgeSub E F), ∑ C₂ ∈ (compSets (edgeSub E F)).erase C₁,
            ((∑ u ∈ C₁, p u) * (∑ v ∈ C₁, p v) * ((∑ x ∈ C₂, q x) * (∑ y ∈ C₂, q y)) -
             (∑ u ∈ C₁, p u) * (∑ v ∈ C₁, q v) * ((∑ x ∈ C₂, p x) * (∑ y ∈ C₂, q y))) *
            ∏ C' ∈ ((compSets (edgeSub E F)).erase C₁).erase C₂, compWeight μ C') 0 := by
      dsimp [d]; rw [r22v_eq_compSum, r22v_eq_compSum, ← sub_div, mul_div_cancel₀ _ hZ.ne',
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun F _ => ?_
      by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
      · simp only [hF, ↓reduceIte, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun C₁ _ => Finset.sum_congr rfl fun C₂ _ => by ring
      · simp [hF]
    dsimp [B, forestMatPoly]
    rw [hc_eq, hd_eq, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · simp only [hF, ↓reduceIte]
      have hM0 (u : ℂ) : M_eps 0 Complex.I u =
          Matrix.diagonal (fun v => (μ v : ℂ)) +
          Complex.I • Matrix.vecMulVec (fun v => (p v : ℂ)) (fun v => (p v : ℂ)) +
          u • Matrix.vecMulVec (fun v => (q v : ℂ)) (fun v => (q v : ℂ)) := by
        dsimp [M_eps]; simp
      rw [hM0 1, hM0 0,
          partMat_diag_two_rank1 _ (compSets_pairwise_disjoint _) _ p q Complex.I 1,
          partMat_diag_two_rank1 _ (compSets_pairwise_disjoint _) _ p q Complex.I 0,
          det_diag_add_two_rank1 _ _ _ (fun C => by simpa using hwd_ne 0 C.val) Complex.I 1,
          det_diag_add_two_rank1 _ _ _ (fun C => by simpa using hwd_ne 0 C.val) Complex.I 0]
      simp only [zero_mul, one_mul, mul_one, add_zero, hsum1_eq _ q, hsum2_eq, Complex.ofReal_mul]
      ring
    · simp [hF]
  have hcont_fmp (s t : ℂ) : Continuous (fun ε : ℝ => forestMatPoly E (M_eps ε s t)) := by
    unfold forestMatPoly
    refine continuous_finset_sum _ fun F _ => ?_
    by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · simp only [hF, ↓reduceIte]
      refine continuous_const.mul ?_
      rw [show (fun x => (partMat (compSets (edgeSub E F)) (M_eps x s t)).det) =
          fun x => ∑ σ : Equiv.Perm {C : Finset V // C ∈ compSets (edgeSub E F)},
            Equiv.Perm.sign σ • ∏ C, partMat (compSets (edgeSub E F)) (M_eps x s t) (σ C) C by
        funext x; exact Matrix.det_apply _]
      refine continuous_finset_sum _ fun σ _ => Continuous.zsmul ?_ _
      refine continuous_finset_prod _ fun C _ => ?_
      dsimp [partMat, M_eps]
      refine continuous_const.add (continuous_finset_sum _ fun u _ => continuous_finset_sum _ fun v _ => ?_)
      continuity
    · simp [hF, continuous_const]
  have hle := rayleigh_of_eps_limit (hcont_fmp Complex.I 0)
    ((hcont_fmp Complex.I 1).sub (hcont_fmp Complex.I 0)) hA0 hB0 (fun ε hε t ht => by
      change A ε + B ε * t ≠ 0
      rw [hlin_eq ε t]
      refine forestMatPoly_ne_zero_of_imPosDef E hc hw (fun x hx => ?_)
      have h1 : (∑ u : V, ∑ v : V, star (x u) * Matrix.diagonal (fun v => (μ v : ℂ)) u v * x v).im = 0 := by
        have : ∑ u : V, ∑ v : V, star (x u) * Matrix.diagonal (fun v => (μ v : ℂ)) u v * x v =
            ∑ u : V, (μ u : ℂ) * (Complex.normSq (x u) : ℂ) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          calc star (x u) * (μ u : ℂ) * x u = (μ u : ℂ) * (x u * (starRingEnd ℂ) (x u)) := by
                change (starRingEnd ℂ) (x u) * _ * _ = _; ring
            _ = _ := by rw [Complex.mul_conj]
        rw [this, Complex.im_sum]; simp [Complex.mul_im]
      have h2 : (∑ u : V, ∑ v : V, star (x u) * ((ε * Complex.I) • (1 : Matrix V V ℂ)) u v * x v).im =
          ε * ∑ u : V, Complex.normSq (x u) := by
        have : ∑ u : V, ∑ v : V, star (x u) * ((ε * Complex.I) • (1 : Matrix V V ℂ)) u v * x v =
            (ε * Complex.I) * ∑ u : V, (Complex.normSq (x u) : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
            ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          calc star (x u) * (ε * Complex.I) * x u = (ε * Complex.I) * (x u * (starRingEnd ℂ) (x u)) := by
                change (starRingEnd ℂ) (x u) * _ * _ = _; ring
            _ = _ := by rw [Complex.mul_conj]
        rw [this, ← Complex.ofReal_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        simp [Complex.mul_re, Complex.mul_im]
      have h3 : 0 ≤ (∑ u : V, ∑ v : V, star (x u) *
          (Complex.I • Matrix.vecMulVec (fun v => (p v : ℂ)) (fun v => (p v : ℂ))) u v * x v).im := by
        rw [im_quad_smul_diag_rank1]; simp [Complex.normSq_nonneg]
      have h4 : 0 ≤ (∑ u : V, ∑ v : V, star (x u) *
          (t • Matrix.vecMulVec (fun v => (q v : ℂ)) (fun v => (q v : ℂ))) u v * x v).im := by
        rw [im_quad_smul_diag_rank1]; exact mul_nonneg ht (Complex.normSq_nonneg _)
      have hpos : 0 < ∑ u : V, Complex.normSq (x u) := by
        obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hx
        exact lt_of_lt_of_le (Complex.normSq_pos.mpr hu₀)
          (Finset.single_le_sum (fun u _ => Complex.normSq_nonneg _) (Finset.mem_univ u₀))
      change 0 < (∑ u : V, ∑ v : V, star (x u) *
        (Matrix.diagonal (fun v => (μ v : ℂ)) + (↑ε * Complex.I) • (1 : Matrix V V ℂ) +
          Complex.I • Matrix.vecMulVec (fun v => (p v : ℂ)) (fun v => (p v : ℂ)) +
          t • Matrix.vecMulVec (fun v => (q v : ℂ)) (fun v => (q v : ℂ))) u v * x v).im
      rw [im_quad_add, im_quad_add, im_quad_add, h1, h2]
      linarith [mul_pos hε hpos])
  dsimp [a, b, c, d] at hle
  have hZ2 : 0 < (forestR E μ) ^ 2 := sq_pos_of_pos hZ
  nlinarith

lemma rMv_nonneg (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (μ : V → ℝ) (hμ : ∀ v : V, 0 ≤ μ v) (v : V → ℝ) : 0 ≤ rMv E μ v v := by
  rw [rMv_eq_compSum]
  refine div_nonneg (Finset.sum_nonneg fun F _ => ?_) (forestR_pos E hw μ hμ).le
  split_ifs
  · refine mul_nonneg (Finset.prod_nonneg fun idx _ => hw _ (List.get_mem E idx))
      (Finset.sum_nonneg fun C _ => mul_nonneg (mul_self_nonneg _)
        (Finset.prod_nonneg fun C' _ => by dsimp [compWeight]; linarith [Finset.sum_nonneg (s := C') fun x _ => hμ x]))
  · exact le_rfl

lemma rMv_symm (E : List (WEdge V)) (μ : V → ℝ) (p q : V → ℝ) :
    rMv E μ p q = rMv E μ q p := by
  unfold rMv; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [rM_symm E μ i j]; ring

lemma rMv_add_left (E : List (WEdge V)) (μ : V → ℝ) (p₁ p₂ q : V → ℝ) :
    rMv E μ (fun v => p₁ v + p₂ v) q = rMv E μ p₁ q + rMv E μ p₂ q := by
  unfold rMv; simp_rw [add_mul, Finset.sum_add_distrib]

lemma rMv_smul_left (E : List (WEdge V)) (μ : V → ℝ) (c : ℝ) (p q : V → ℝ) :
    rMv E μ (fun v => c * p v) q = c * rMv E μ p q := by
  unfold rMv; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

lemma rMv_cauchy_schwarz (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (μ : V → ℝ) (hμ : ∀ v : V, 0 ≤ μ v) (u v : V → ℝ) :
    (rMv E μ u v) ^ 2 ≤ rMv E μ u u * rMv E μ v v := by
  have hq (t : ℝ) : 0 ≤ rMv E μ u u + 2 * t * rMv E μ u v + t ^ 2 * rMv E μ v v := by
    have h := rMv_nonneg E hw μ hμ (fun x => u x + t * v x)
    have hexp : rMv E μ (fun x => u x + t * v x) (fun x => u x + t * v x) =
        rMv E μ u u + 2 * t * rMv E μ u v + t ^ 2 * rMv E μ v v := by
      rw [rMv_add_left, rMv_smul_left, rMv_symm E μ u _, rMv_add_left, rMv_smul_left,
          rMv_symm E μ v (fun x => u x + t * v x), rMv_add_left, rMv_smul_left, rMv_symm E μ v u]
      ring
    linarith
  have hvv := rMv_nonneg E hw μ hμ v
  rcases eq_or_lt_of_le hvv with hv0 | hvpos
  · by_contra hgt; push Not at hgt
    have hne : rMv E μ u v ≠ 0 := by intro h; rw [h, ← hv0] at hgt; norm_num at hgt
    have := hq (-(rMv E μ u u + 1) / (2 * rMv E μ u v))
    rw [← hv0, mul_zero, add_zero] at this
    have hsimp : 2 * (-(rMv E μ u u + 1) / (2 * rMv E μ u v)) * rMv E μ u v = -(rMv E μ u u + 1) := by
      field_simp [hne]
    linarith
  · have := hq (-rMv E μ u v / rMv E μ v v)
    have hsimp : rMv E μ u u + 2 * (-rMv E μ u v / rMv E μ v v) * rMv E μ u v +
        (-rMv E μ u v / rMv E μ v v) ^ 2 * rMv E μ v v =
        (rMv E μ u u * rMv E μ v v - (rMv E μ u v) ^ 2) / rMv E μ v v := by
      field_simp [hvpos.ne']; ring
    rw [hsimp] at this
    have := mul_nonneg this hvpos.le
    rw [div_mul_cancel₀ _ hvpos.ne'] at this; linarith

lemma r22v_shear (E : List (WEdge V)) (μ : V → ℝ) (u v : V → ℝ) (lam : ℝ) :
    r22v E μ (fun x => u x - lam * v x) (fun x => u x - lam * v x) v v -
    r22v E μ (fun x => u x - lam * v x) v (fun x => u x - lam * v x) v =
    r22v E μ u u v v - r22v E μ u v u v := by
  rw [r22v_eq_compSum, r22v_eq_compSum, r22v_eq_compSum, r22v_eq_compSum, ← sub_div, ← sub_div]
  congr 1; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
  · simp only [hF, ↓reduceIte, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    let cs := compSets (edgeSub E F)
    let U (C : Finset V) := ∑ x ∈ C, u x
    let W (C : Finset V) := ∑ x ∈ C, v x
    let P (C₁ C₂ : Finset V) := ∏ C' ∈ (cs.erase C₁).erase C₂, compWeight μ C'
    have hP_symm (C₁ C₂ : Finset V) : P C₁ C₂ = P C₂ C₁ := by
      dsimp [P]; congr 1; ext C; simp [and_comm, and_left_comm]
    have hsub (C : Finset V) : ∑ x ∈ C, (u x - lam * v x) = U C - lam * W C := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiff :
        (∑ C₁ ∈ cs, ∑ C₂ ∈ cs.erase C₁,
          ((U C₁ - lam * W C₁) * (U C₁ - lam * W C₁) * (W C₂ * W C₂) * P C₁ C₂ -
           (U C₁ - lam * W C₁) * W C₁ * ((U C₂ - lam * W C₂) * W C₂) * P C₁ C₂)) -
        (∑ C₁ ∈ cs, ∑ C₂ ∈ cs.erase C₁,
          (U C₁ * U C₁ * (W C₂ * W C₂) * P C₁ C₂ - U C₁ * W C₁ * (U C₂ * W C₂) * P C₁ C₂)) =
        lam * ∑ C₁ ∈ cs, ∑ C₂ ∈ cs.erase C₁,
          (W C₁ ^ 2 * U C₂ * W C₂ - U C₁ * W C₁ * W C₂ ^ 2) * P C₁ C₂ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum (s := cs)]
      refine Finset.sum_congr rfl fun C₁ _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum (s := cs.erase C₁)]
      refine Finset.sum_congr rfl fun C₂ _ => by ring
    have hanti : ∑ C₁ ∈ cs, ∑ C₂ ∈ cs.erase C₁,
        (W C₁ ^ 2 * U C₂ * W C₂ - U C₁ * W C₁ * W C₂ ^ 2) * P C₁ C₂ = 0 := by
      have hswap : ∑ C₁ ∈ cs, ∑ C₂ ∈ cs.erase C₁,
          (W C₁ ^ 2 * U C₂ * W C₂ - U C₁ * W C₁ * W C₂ ^ 2) * P C₁ C₂ =
          ∑ C₁ ∈ cs, ∑ C₂ ∈ cs.erase C₁,
            (W C₂ ^ 2 * U C₁ * W C₁ - U C₂ * W C₂ * W C₁ ^ 2) * P C₂ C₁ := by
        have h1 : ∀ f : Finset V → Finset V → ℝ,
            ∑ C₁ ∈ cs, ∑ C₂ ∈ cs.erase C₁, f C₁ C₂ =
            ∑ C₁ ∈ cs, ∑ C₂ ∈ cs, if C₂ = C₁ then 0 else f C₁ C₂ := by
          intro f; refine Finset.sum_congr rfl fun C₁ hC₁ => ?_
          rw [← Finset.add_sum_erase cs _ hC₁, if_pos rfl, zero_add]
          exact Finset.sum_congr rfl fun C₂ hC₂ => (if_neg (Finset.ne_of_mem_erase hC₂)).symm
        rw [h1, h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun C₁ _ => Finset.sum_congr rfl fun C₂ _ => by
          by_cases h : C₁ = C₂ <;> simp [h, eq_comm]
      have hneg : ∑ C₁ ∈ cs, ∑ C₂ ∈ cs.erase C₁,
          (W C₂ ^ 2 * U C₁ * W C₁ - U C₂ * W C₂ * W C₁ ^ 2) * P C₂ C₁ =
          -(∑ C₁ ∈ cs, ∑ C₂ ∈ cs.erase C₁,
            (W C₁ ^ 2 * U C₂ * W C₂ - U C₁ * W C₁ * W C₂ ^ 2) * P C₁ C₂) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun C₁ _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun C₂ _ => ?_
        rw [hP_symm C₂ C₁]; ring
      linarith
    simp_rw [hsub]
    change ∑ C₁ ∈ cs, ∑ C₂ ∈ cs.erase C₁,
        ((U C₁ - lam * W C₁) * (U C₁ - lam * W C₁) * (W C₂ * W C₂) * P C₁ C₂ -
         (U C₁ - lam * W C₁) * W C₁ * ((U C₂ - lam * W C₂) * W C₂) * P C₁ C₂) =
      ∑ C₁ ∈ cs, ∑ C₂ ∈ cs.erase C₁,
        (U C₁ * U C₁ * (W C₂ * W C₂) * P C₁ C₂ - U C₁ * W C₁ * (U C₂ * W C₂) * P C₁ C₂)
    rw [hanti, mul_zero] at hdiff
    linarith [hdiff]
  · simp [hF]

/-- **Universal Theorem 1 (`rAv_cauchy_schwarz`)**:
    for EVERY clean nonnegative weighted graph `(V, E)`, every `μ ≥ 0`, and ALL real vectors `u, v : V → ℝ`,
    `A(u u | v v) ≥ A(u v | u v)`. -/
theorem rAv_cauchy_schwarz (E : List (WEdge V)) (hc : cleanW E)
    (hw : ∀ e ∈ E, 0 ≤ e.2.2) (μ : V → ℝ) (hμ : ∀ v : V, 0 ≤ μ v) (u v : V → ℝ) :
    0 ≤ rAv E μ u u v v - rAv E μ u v u v := by
  have hvv := rMv_nonneg E hw μ hμ v
  rcases eq_or_lt_of_le hvv with hv0 | hvpos
  · have hcs := rMv_cauchy_schwarz E hw μ hμ u v
    have huv0 : rMv E μ u v = 0 := by rw [← hv0, mul_zero] at hcs; nlinarith [sq_nonneg (rMv E μ u v)]
    have hray := rayleigh_two_rank1 E hc hw μ hμ u v
    unfold rAv; rw [← hv0] at hray ⊢; rw [huv0]; linarith
  · set lam : ℝ := rMv E μ u v / rMv E μ v v
    let p : V → ℝ := fun x => u x - lam * v x
    have hray := rayleigh_two_rank1 E hc hw μ hμ p v
    have hsh := r22v_shear E μ u v lam
    have hMpp : rMv E μ p p = rMv E μ u u - (rMv E μ u v) ^ 2 / rMv E μ v v := by
      have hp_eq : p = fun x => u x + (-lam) * v x := by funext x; dsimp [p]; ring
      rw [hp_eq, rMv_add_left, rMv_smul_left, rMv_symm E μ u _, rMv_add_left, rMv_smul_left,
          rMv_symm E μ v (fun x => u x + (-lam) * v x), rMv_add_left, rMv_smul_left, rMv_symm E μ v u]
      dsimp [lam]; field_simp [hvpos.ne']; ring
    rw [hMpp] at hray
    have hprod : (rMv E μ u u - (rMv E μ u v) ^ 2 / rMv E μ v v) * rMv E μ v v =
        rMv E μ u u * rMv E μ v v - (rMv E μ u v) ^ 2 := by
      field_simp [hvpos.ne']
    unfold rAv; linarith

end ACauchySchwarz

section UniversalBpoly

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Diagonal-pair contraction `∑_{i,j} p_i q_j A(ii|jj)`. -/
noncomputable def rAij (E : List (WEdge V)) (μ : V → ℝ) (p q : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, p i * q j *
    rAv E μ (fun v => if v = i then 1 else 0) (fun v => if v = i then 1 else 0)
            (fun v => if v = j then 1 else 0) (fun v => if v = j then 1 else 0)

lemma rAij_nonneg (E : List (WEdge V)) (hc : cleanW E) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (μ : V → ℝ) (hμ : ∀ v : V, 0 ≤ μ v) (p q : V → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v) :
    0 ≤ rAij E μ p q := by
  unfold rAij
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hp i) (hq j)) ?_
  have hK := rKv_psd E hc hw μ hμ (fun v => if v = i then 1 else 0)
    (fun v => by split_ifs <;> norm_num) (fun v => if v = j then 1 else 0)
  simpa [rKv] using hK

lemma rAv_symm12 (E : List (WEdge V)) (μ : V → ℝ) (p q r s : V → ℝ) :
    rAv E μ p q r s = rAv E μ q p r s := by
  unfold rAv; rw [rMv_symm E μ p q]; congr 1
  rw [r22v_eq_compSum, r22v_eq_compSum]; congr 1
  refine Finset.sum_congr rfl fun F _ => ?_; split_ifs
  · congr 1; refine Finset.sum_congr rfl fun C₁ _ => Finset.sum_congr rfl fun C₂ _ => by ring
  · rfl

lemma rAv_symm34 (E : List (WEdge V)) (μ : V → ℝ) (p q r s : V → ℝ) :
    rAv E μ p q r s = rAv E μ p q s r := by
  unfold rAv; rw [rMv_symm E μ r s]; congr 1
  rw [r22v_eq_compSum, r22v_eq_compSum]; congr 1
  refine Finset.sum_congr rfl fun F _ => ?_; split_ifs
  · congr 1; refine Finset.sum_congr rfl fun C₁ _ => Finset.sum_congr rfl fun C₂ _ => by ring
  · rfl

lemma rAv_swap (E : List (WEdge V)) (μ : V → ℝ) (p q r s : V → ℝ) :
    rAv E μ p q r s = rAv E μ r s p q := by
  unfold rAv; rw [mul_comm (rMv E μ p q)]; congr 1
  rw [r22v_eq_compSum, r22v_eq_compSum]; congr 1
  refine Finset.sum_congr rfl fun F _ => ?_; split_ifs
  · congr 1
    let cs := compSets (edgeSub E F)
    have h1 : ∀ f : Finset V → Finset V → ℝ,
        ∑ C₁ ∈ cs, ∑ C₂ ∈ cs.erase C₁, f C₁ C₂ =
        ∑ C₁ ∈ cs, ∑ C₂ ∈ cs, if C₂ = C₁ then 0 else f C₁ C₂ := by
      intro f; refine Finset.sum_congr rfl fun C₁ hC₁ => ?_
      rw [← Finset.add_sum_erase cs _ hC₁, if_pos rfl, zero_add]
      exact Finset.sum_congr rfl fun C₂ hC₂ => (if_neg (Finset.ne_of_mem_erase hC₂)).symm
    rw [h1, h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun C₁ _ => Finset.sum_congr rfl fun C₂ _ => ?_
    by_cases h : C₁ = C₂
    · simp [h]
    · simp only [h, Ne.symm h, ↓reduceIte]
      have he : (cs.erase C₂).erase C₁ = (cs.erase C₁).erase C₂ := by
        ext C; simp [and_left_comm]
      rw [he]; ring
  · rfl

lemma rAv_add1 (E : List (WEdge V)) (μ : V → ℝ) (p₁ p₂ q r s : V → ℝ) :
    rAv E μ (fun v => p₁ v + p₂ v) q r s = rAv E μ p₁ q r s + rAv E μ p₂ q r s := by
  unfold rAv r22v; rw [rMv_add_left]
  simp_rw [add_mul, Finset.sum_add_distrib]; ring

lemma rAv_add3 (E : List (WEdge V)) (μ : V → ℝ) (p q r₁ r₂ s : V → ℝ) :
    rAv E μ p q (fun v => r₁ v + r₂ v) s = rAv E μ p q r₁ s + rAv E μ p q r₂ s := by
  rw [rAv_swap, rAv_add1, rAv_swap, rAv_swap E μ r₂]

lemma rAv_add4 (E : List (WEdge V)) (μ : V → ℝ) (p q r s₁ s₂ : V → ℝ) :
    rAv E μ p q r (fun v => s₁ v + s₂ v) = rAv E μ p q r s₁ + rAv E μ p q r s₂ := by
  rw [rAv_symm34, rAv_add3, rAv_symm34, rAv_symm34 E μ p q s₂]

lemma rAv_smul1 (E : List (WEdge V)) (μ : V → ℝ) (c : ℝ) (p q r s : V → ℝ) :
    rAv E μ (fun v => c * p v) q r s = c * rAv E μ p q r s := by
  unfold rAv r22v; rw [rMv_smul_left]
  have h22 : (∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V, (c * p i) * q j * r k * s l * r22 E μ i j k l) =
      c * ∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V, p i * q j * r k * s l * r22 E μ i j k l := by
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [h22]; ring

lemma rAv_smul2 (E : List (WEdge V)) (μ : V → ℝ) (c : ℝ) (p q r s : V → ℝ) :
    rAv E μ p (fun v => c * q v) r s = c * rAv E μ p q r s := by
  rw [rAv_symm12, rAv_smul1, rAv_symm12]

lemma rAv_smul3 (E : List (WEdge V)) (μ : V → ℝ) (c : ℝ) (p q r s : V → ℝ) :
    rAv E μ p q (fun v => c * r v) s = c * rAv E μ p q r s := by
  rw [rAv_swap, rAv_smul1, rAv_swap]

lemma rAv_smul4 (E : List (WEdge V)) (μ : V → ℝ) (c : ℝ) (p q r s : V → ℝ) :
    rAv E μ p q r (fun v => c * s v) = c * rAv E μ p q r s := by
  rw [rAv_symm34, rAv_smul3, rAv_symm34]

lemma rAv_add2 (E : List (WEdge V)) (μ : V → ℝ) (p q₁ q₂ r s : V → ℝ) :
    rAv E μ p (fun v => q₁ v + q₂ v) r s = rAv E μ p q₁ r s + rAv E μ p q₂ r s := by
  rw [rAv_symm12, rAv_add1, rAv_symm12, rAv_symm12 E μ q₂]

lemma rAv_sub1 (E : List (WEdge V)) (μ : V → ℝ) (p₁ p₂ q r s : V → ℝ) :
    rAv E μ (fun v => p₁ v - p₂ v) q r s = rAv E μ p₁ q r s - rAv E μ p₂ q r s := by
  have h : (fun v => p₁ v - p₂ v) = (fun v => p₁ v + (-1) * p₂ v) := by funext v; ring
  rw [h, rAv_add1, rAv_smul1]; ring

lemma rAv_sub2 (E : List (WEdge V)) (μ : V → ℝ) (p q₁ q₂ r s : V → ℝ) :
    rAv E μ p (fun v => q₁ v - q₂ v) r s = rAv E μ p q₁ r s - rAv E μ p q₂ r s := by
  rw [rAv_symm12, rAv_sub1, rAv_symm12, rAv_symm12 E μ q₂]

lemma rAv_sub3 (E : List (WEdge V)) (μ : V → ℝ) (p q r₁ r₂ s : V → ℝ) :
    rAv E μ p q (fun v => r₁ v - r₂ v) s = rAv E μ p q r₁ s - rAv E μ p q r₂ s := by
  rw [rAv_swap, rAv_sub1, rAv_swap, rAv_swap E μ r₂]

lemma rAv_sub4 (E : List (WEdge V)) (μ : V → ℝ) (p q r s₁ s₂ : V → ℝ) :
    rAv E μ p q r (fun v => s₁ v - s₂ v) = rAv E μ p q r s₁ - rAv E μ p q r s₂ := by
  rw [rAv_symm34, rAv_sub3, rAv_symm34, rAv_symm34 E μ p q s₂]

lemma rKv_symm (E : List (WEdge V)) (μ : V → ℝ) (s p q : V → ℝ) :
    rKv E μ s p q = rKv E μ s q p :=
  Finset.sum_congr rfl fun k _ => by rw [rAv_symm34]

lemma rKv_add_idx (E : List (WEdge V)) (μ : V → ℝ) (s₁ s₂ p q : V → ℝ) :
    rKv E μ (fun v => s₁ v + s₂ v) p q = rKv E μ s₁ p q + rKv E μ s₂ p q := by
  unfold rKv; simp_rw [add_mul, Finset.sum_add_distrib]

lemma rKv_smul_idx (E : List (WEdge V)) (μ : V → ℝ) (c : ℝ) (s p q : V → ℝ) :
    rKv E μ (fun v => c * s v) p q = c * rKv E μ s p q := by
  unfold rKv; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring

lemma rKv_add_left (E : List (WEdge V)) (μ : V → ℝ) (s p₁ p₂ q : V → ℝ) :
    rKv E μ s (fun v => p₁ v + p₂ v) q = rKv E μ s p₁ q + rKv E μ s p₂ q := by
  unfold rKv; simp_rw [rAv_add3, mul_add, Finset.sum_add_distrib]

lemma rKv_add_right (E : List (WEdge V)) (μ : V → ℝ) (s p q₁ q₂ : V → ℝ) :
    rKv E μ s p (fun v => q₁ v + q₂ v) = rKv E μ s p q₁ + rKv E μ s p q₂ := by
  rw [rKv_symm, rKv_add_left, rKv_symm, rKv_symm E μ s q₂]

lemma rKv_sub_left (E : List (WEdge V)) (μ : V → ℝ) (s p₁ p₂ q : V → ℝ) :
    rKv E μ s (fun v => p₁ v - p₂ v) q = rKv E μ s p₁ q - rKv E μ s p₂ q := by
  unfold rKv; simp_rw [rAv_sub3, mul_sub, Finset.sum_sub_distrib]

lemma rKv_sub_right (E : List (WEdge V)) (μ : V → ℝ) (s p q₁ q₂ : V → ℝ) :
    rKv E μ s p (fun v => q₁ v - q₂ v) = rKv E μ s p q₁ - rKv E μ s p q₂ := by
  rw [rKv_symm, rKv_sub_left, rKv_symm, rKv_symm E μ s q₂]

lemma rKv_smul_left (E : List (WEdge V)) (μ : V → ℝ) (c : ℝ) (s p q : V → ℝ) :
    rKv E μ s (fun v => c * p v) q = c * rKv E μ s p q := by
  unfold rKv; simp_rw [rAv_smul3, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring

lemma rKv_smul_right (E : List (WEdge V)) (μ : V → ℝ) (c : ℝ) (s p q : V → ℝ) :
    rKv E μ s p (fun v => c * q v) = c * rKv E μ s p q := by
  rw [rKv_symm, rKv_smul_left, rKv_symm]

lemma r3v_symm13 (E : List (WEdge V)) (μ : V → ℝ) (p q r : V → ℝ) :
    r3v E μ p q r = r3v E μ r q p := by
  unfold r3v
  calc ∑ i : V, ∑ j : V, ∑ k : V, p i * q j * r k * r3 E μ i j k
      = ∑ i : V, ∑ k : V, ∑ j : V, p i * q j * r k * r3 E μ i j k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : V, ∑ i : V, ∑ j : V, p i * q j * r k * r3 E μ i j k := Finset.sum_comm
    _ = ∑ k : V, ∑ j : V, ∑ i : V, p i * q j * r k * r3 E μ i j k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        have hr3 : r3 E μ i j k = r3 E μ k j i := by
          unfold r3 r3Num; congr 1; refine Finset.sum_congr rfl fun F _ => ?_
          by_cases h : (fromEdgeSet (edgeSub E F)).IsAcyclic ∧
              (fromEdgeSet (edgeSub E F)).Reachable i j ∧ (fromEdgeSet (edgeSub E F)).Reachable i k
          · rw [if_pos h, if_pos ⟨h.1, h.2.2.symm.trans h.2.1, h.2.2.symm⟩, compOf_eq_iff.mpr h.2.2]
          · rw [if_neg h, if_neg (fun ⟨h1, h2, h3⟩ => h ⟨h1, h3.symm.trans h2, h3.symm⟩)]
        rw [hr3]; ring

/-- Fundamental rooted-forest identity `M(p, q) = rAij(p, q) + K_p(q, μ)`. -/
lemma rM_eq_rAij_add_rKv_mu (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (μ : V → ℝ) (hμ : ∀ v : V, 0 ≤ μ v) (p q : V → ℝ) :
    rMv E μ p q = rAij E μ p q + rKv E μ p q μ := by
  have hpt (i j : V) :
      rM E μ i j =
      rAv E μ (fun v => if v = i then 1 else 0) (fun v => if v = i then 1 else 0)
              (fun v => if v = j then 1 else 0) (fun v => if v = j then 1 else 0) +
      rAv E μ (fun v => if v = i then 1 else 0) (fun v => if v = i then 1 else 0)
              (fun v => if v = j then 1 else 0) μ := by
    have h := rA_mu_eq E hw μ hμ (fun v => if v = i then 1 else 0)
      (fun v => if v = i then 1 else 0) (fun v => if v = j then 1 else 0)
    have hr3 : r3v E μ (fun v => if v = i then 1 else 0) (fun v => if v = i then 1 else 0)
        (fun v => if v = j then 1 else 0) = rM E μ i j := by
      unfold r3v
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      unfold r3 r3Num rM forestN forestNNum; congr 1
      refine Finset.sum_congr rfl fun F _ => ?_
      by_cases h : (fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable i j
      · rw [if_pos ⟨h.1, .rfl, h.2⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨h'.1, h'.2.2⟩), if_neg h]
    have hK : rKv E μ (fun v => if v = j then 1 else 0) (fun v => if v = i then 1 else 0)
        (fun v => if v = i then 1 else 0) =
        rAv E μ (fun v => if v = i then 1 else 0) (fun v => if v = i then 1 else 0)
                (fun v => if v = j then 1 else 0) (fun v => if v = j then 1 else 0) := by
      simp [rKv, rAv_swap]
    rw [hr3, hK] at h; linarith
  have hKv_exp : rKv E μ p q μ =
      ∑ i : V, ∑ j : V, p i * q j *
        rAv E μ (fun v => if v = i then 1 else 0) (fun v => if v = i then 1 else 0)
                (fun v => if v = j then 1 else 0) μ := by
    unfold rKv
    refine Finset.sum_congr rfl fun i _ => ?_
    have hq_lin : rAv E μ (fun v => if v = i then 1 else 0) (fun v => if v = i then 1 else 0) q μ =
        ∑ j : V, q j * rAv E μ (fun v => if v = i then 1 else 0) (fun v => if v = i then 1 else 0)
          (fun v => if v = j then 1 else 0) μ := by
      have hM_i : rMv E μ (fun v => if v = i then 1 else 0) (fun v => if v = i then 1 else 0) = rM E μ i i := by
        unfold rMv; simp [ite_mul, one_mul, zero_mul]
      have hM_j (j : V) : rMv E μ (fun v => if v = j then 1 else 0) μ = ∑ l : V, rM E μ j l * μ l := by
        unfold rMv; simp [ite_mul, one_mul, zero_mul]
      have h22_q : r22v E μ (fun v => if v = i then 1 else 0) (fun v => if v = i then 1 else 0) q μ =
          ∑ j : V, ∑ l : V, q j * μ l * r22 E μ i i j l := by
        unfold r22v; simp [ite_mul, one_mul, zero_mul]
      have h22_j (j : V) : r22v E μ (fun v => if v = i then 1 else 0) (fun v => if v = i then 1 else 0)
          (fun v => if v = j then 1 else 0) μ = ∑ l : V, μ l * r22 E μ i i j l := by
        unfold r22v; simp [ite_mul, one_mul, zero_mul]
      unfold rAv; simp_rw [hM_i, hM_j, h22_q, h22_j, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · unfold rMv; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [hq_lin, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  unfold rMv rAij; rw [hKv_exp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [hpt i j]; ring

lemma r3v_symm23 (E : List (WEdge V)) (μ : V → ℝ) (p q r : V → ℝ) :
    r3v E μ p q r = r3v E μ p r q := by
  unfold r3v
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have hr3 : r3 E μ i j k = r3 E μ i k j := by
    unfold r3 r3Num; congr 1; refine Finset.sum_congr rfl fun F _ => ?_
    by_cases h : (fromEdgeSet (edgeSub E F)).IsAcyclic ∧
        (fromEdgeSet (edgeSub E F)).Reachable i j ∧ (fromEdgeSet (edgeSub E F)).Reachable i k
    · rw [if_pos h, if_pos ⟨h.1, h.2.2, h.2.1⟩]
    · rw [if_neg h, if_neg (fun ⟨h1, h2, h3⟩ => h ⟨h1, h3, h2⟩)]
  rw [hr3]; ring

lemma r3v_symm12 (E : List (WEdge V)) (μ : V → ℝ) (p q r : V → ℝ) :
    r3v E μ p q r = r3v E μ q p r := by
  rw [r3v_symm13, r3v_symm23, r3v_symm13]

/-- Symmetry defect of `rKv`: `K_p(q, r) - K_r(q, p) = A(q p | r μ) - A(q r | p μ)`. -/
lemma rKv_swap_diff (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (μ : V → ℝ) (hμ : ∀ v : V, 0 ≤ μ v) (p q r : V → ℝ) :
    rKv E μ p q r - rKv E μ r q p = rAv E μ q p r μ - rAv E μ q r p μ := by
  have h1 := rA_mu_eq E hw μ hμ q r p
  have h2 := rA_mu_eq E hw μ hμ q p r
  have h3 := r3v_symm23 E μ q r p
  linarith

/-- Rooted-forest triple cumulant `n_{pqr} = ⟨pqr⟩ - A(pq|pr) - A(pq|qr) - A(pr|qr)`. -/
noncomputable def rTriple (E : List (WEdge V)) (μ : V → ℝ) (p q r : V → ℝ) : ℝ :=
  r3v E μ p q r - rAv E μ p q p r - rAv E μ p q q r - rAv E μ p r q r

/-- Edge-coefficient identity when `μ = p + q + r + w`:
    `rTriple p q r - A(pw | qr) = K_p(q, r) + A(pp | qr) - A(pq | pr)`. -/
private lemma edge_id (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (p q r w : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v)
    (hr : ∀ v, 0 ≤ r v) (hw' : ∀ v, 0 ≤ w v) :
    let μ : V → ℝ := fun v => p v + q v + r v + w v
    rTriple E μ p q r - rAv E μ p w q r =
      rKv E μ p q r + rAv E μ p p q r - rAv E μ p q p r := by
  intro μ
  have hμ : ∀ v, 0 ≤ μ v := fun v => by dsimp [μ]; linarith [hp v, hq v, hr v, hw' v]
  have hA := rA_mu_eq E hw μ hμ q r p
  have h3 : r3v E μ p q r = r3v E μ q r p := by rw [r3v_symm12, r3v_symm23]
  have hμ_exp : rAv E μ q r p μ =
      rAv E μ q r p p + rAv E μ q r p q + rAv E μ q r p r + rAv E μ q r p w := by
    dsimp [μ]; rw [rAv_add4, rAv_add4, rAv_add4]
  have hs1 : rAv E μ q r p p = rAv E μ p p q r := rAv_swap _ _ _ _ _ _
  have hs2 : rAv E μ q r p q = rAv E μ p q q r := by rw [rAv_swap, rAv_symm12]
  have hs3 : rAv E μ q r p r = rAv E μ p r q r := rAv_swap _ _ _ _ _ _
  have hs4 : rAv E μ q r p w = rAv E μ p w q r := rAv_swap _ _ _ _ _ _
  unfold rTriple; linarith

/-- Corner-coefficient identity when `μ = p + q + r + w` (here `p, r` are side-1, `q, w` are side-2):
    `M(p, q) - n_{pqw} - n_{pqr} + A(pr|qw) + A(pw|qr) = rAij(p,q) + K_p(q,q) + K_q(p,p) + A(pp|qq) - A(pq|pq)`. -/
private lemma corner_id (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (p q r w : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v)
    (hr : ∀ v, 0 ≤ r v) (hw' : ∀ v, 0 ≤ w v) :
    let μ : V → ℝ := fun v => p v + q v + r v + w v
    rMv E μ p q - rTriple E μ p q w - rTriple E μ p q r + rAv E μ p r q w + rAv E μ p w q r =
      rAij E μ p q + rKv E μ p q q + rKv E μ q p p + (rAv E μ p p q q - rAv E μ p q p q) := by
  intro μ
  have hμ : ∀ v, 0 ≤ μ v := fun v => by dsimp [μ]; linarith [hp v, hq v, hr v, hw' v]
  have hM := rM_eq_rAij_add_rKv_mu E hw μ hμ p q
  have hKμ : rKv E μ p q μ =
      rKv E μ p q p + rKv E μ p q q + rKv E μ p q r + rKv E μ p q w := by
    dsimp [μ]; rw [rKv_add_right, rKv_add_right, rKv_add_right]
  have he1 : rTriple E μ p q w - rAv E μ p r q w =
      rKv E μ p q w + rAv E μ p p q w - rAv E μ p q p w := by
    have := edge_id E hw p q w r hp hq hw' hr
    have hμeq : (fun v => p v + q v + w v + r v) = μ := by funext v; dsimp [μ]; ring
    rw [hμeq] at this; exact this
  have he2 : rTriple E μ q p r - rAv E μ q w p r =
      rKv E μ q p r + rAv E μ q q p r - rAv E μ q p q r := by
    have := edge_id E hw q p r w hq hp hr hw'
    have hμeq : (fun v => q v + p v + r v + w v) = μ := by funext v; dsimp [μ]; ring
    rw [hμeq] at this; exact this
  have ht_symm : rTriple E μ p q r = rTriple E μ q p r := by
    unfold rTriple
    rw [r3v_symm12 E μ p q r, rAv_symm12 E μ p q p r, rAv_symm12 E μ p q q r, rAv_swap E μ p r q r]
    ring
  have hsw1 := rKv_swap_diff E hw μ hμ p q p
  have hsw2 := rKv_swap_diff E hw μ hμ p q r
  -- Note `K_p(q, p) = K_q(p, p)`? No! Use `rKv_swap_diff` with `q` in the middle:
  -- Wait: `rKv_swap_diff E hw μ hμ p q p` is `K_p(q, p) - K_p(q, p) = 0`; we want `K_p(q, p) - K_q(p, p)`!
  -- That is `rKv_swap_diff` applied to `(p, p, q)`: `K_p(p, q) - K_q(p, p) = A(pp|qμ) - A(pq|pμ)`!
  have hsw_pp := rKv_swap_diff E hw μ hμ p p q
  have hsw_pr := rKv_swap_diff E hw μ hμ p r q
  have hKp_symm : rKv E μ p q p = rKv E μ p p q := rKv_symm _ _ _ _ _
  have hKr_symm1 : rKv E μ p q r = rKv E μ p r q := rKv_symm _ _ _ _ _
  have hKr_symm2 : rKv E μ q p r = rKv E μ q r p := rKv_symm _ _ _ _ _
  -- Expand the 4 `A(... | ... μ)` terms over `μ = p + q + r + w`:
  have hA1 : rAv E μ p p q μ = rAv E μ p p q p + rAv E μ p p q q + rAv E μ p p q r + rAv E μ p p q w := by
    dsimp [μ]; rw [rAv_add4, rAv_add4, rAv_add4]
  have hA2 : rAv E μ p q p μ = rAv E μ p q p p + rAv E μ p q p q + rAv E μ p q p r + rAv E μ p q p w := by
    dsimp [μ]; rw [rAv_add4, rAv_add4, rAv_add4]
  have hA3 : rAv E μ r p q μ = rAv E μ r p q p + rAv E μ r p q q + rAv E μ r p q r + rAv E μ r p q w := by
    dsimp [μ]; rw [rAv_add4, rAv_add4, rAv_add4]
  have hA4 : rAv E μ r q p μ = rAv E μ r q p p + rAv E μ r q p q + rAv E μ r q p r + rAv E μ r q p w := by
    dsimp [μ]; rw [rAv_add4, rAv_add4, rAv_add4]
  -- Normalize symmetry pairs among the 16 `rAv` terms:
  have s1 : rAv E μ p p q p = rAv E μ p q p p := by rw [rAv_swap, rAv_symm12]
  have s2 : rAv E μ p p q r = rAv E μ r q p p := by rw [rAv_swap, rAv_symm12]
  have s3 : rAv E μ r p q p = rAv E μ p q p r := by rw [rAv_swap, rAv_symm12, rAv_symm34]
  have s4 : rAv E μ r p q q = rAv E μ q q p r := by rw [rAv_swap, rAv_symm34]
  have s5 : rAv E μ r p q r = rAv E μ r q p r := by rw [rAv_symm12, rAv_symm34, rAv_swap, rAv_symm12, rAv_symm34]
  have s6 : rAv E μ r p q w = rAv E μ p r q w := rAv_symm12 _ _ _ _ _ _
  have s7 : rAv E μ r q p q = rAv E μ q p q r := by rw [rAv_swap, rAv_symm12, rAv_symm34]
  have s8 : rAv E μ r q p w = rAv E μ p w q r := by rw [rAv_swap, rAv_symm34]
  have s9 : rAv E μ q w p r = rAv E μ p r q w := rAv_swap _ _ _ _ _ _
  linarith

/-- Rooted-forest version of Titov's biquadratic polynomial `Bpoly(s, t)`. -/
noncomputable def Bpoly_rooted (E : List (WEdge V)) (a b c d : V → ℝ) (s t : ℝ) : ℝ :=
  let μ : V → ℝ := fun v => a v + b v + c v + d v
  rMv E μ a c * (1 - s) ^ 2 * (1 - t) ^ 2 +
  rMv E μ a d * (1 - s) ^ 2 * t ^ 2 +
  rMv E μ b c * s ^ 2 * (1 - t) ^ 2 +
  rMv E μ b d * s ^ 2 * t ^ 2 -
  rTriple E μ b c d * s ^ 2 -
  rTriple E μ a c d * (1 - s) ^ 2 -
  rTriple E μ a b d * t ^ 2 -
  rTriple E μ a b c * (1 - t) ^ 2 +
  rAv E μ a b c d +
  rAv E μ a c b d * (s - t) ^ 2 +
  rAv E μ a d b c * (s + t - 1) ^ 2

/-- **Universal Theorem 2 (Exact 4-Term Decomposition of `Bpoly`)**:
    for EVERY finite weighted graph `(V, E)`, ALL nonnegative `a, b, c, d`, and ALL `s, t ∈ ℝ`:
    `Bpoly(s, t) = rAij(P₁, P₂) + K_{P₁}(Q₂, Q₂) + K_{P₂}(Q₁, Q₁) + (A(Q₁ Q₁ | Q₂ Q₂) - A(Q₁ Q₂ | Q₁ Q₂))`. -/
theorem Bpoly_rooted_eq_sum_four (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (a b c d : V → ℝ) (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (hc' : ∀ v, 0 ≤ c v) (hd : ∀ v, 0 ≤ d v) (s t : ℝ) :
    let μ : V → ℝ := fun v => a v + b v + c v + d v
    let P1 : V → ℝ := fun v => (1 - s) ^ 2 * a v + s ^ 2 * b v
    let Q1 : V → ℝ := fun v => (1 - s) * a v - s * b v
    let P2 : V → ℝ := fun v => (1 - t) ^ 2 * c v + t ^ 2 * d v
    let Q2 : V → ℝ := fun v => (1 - t) * c v - t * d v
    Bpoly_rooted E a b c d s t =
      rAij E μ P1 P2 + rKv E μ P1 Q2 Q2 + rKv E μ P2 Q1 Q1 +
        (rAv E μ Q1 Q1 Q2 Q2 - rAv E μ Q1 Q2 Q1 Q2) := by
  intro μ P1 Q1 P2 Q2
  -- Expand each of the 4 RHS terms into the 9 Bernstein basis polynomials of `(s, t)`:
  have hAij_exp : rAij E μ P1 P2 =
      (1 - s) ^ 2 * (1 - t) ^ 2 * rAij E μ a c +
      (1 - s) ^ 2 * t ^ 2 * rAij E μ a d +
      s ^ 2 * (1 - t) ^ 2 * rAij E μ b c +
      s ^ 2 * t ^ 2 * rAij E μ b d := by
    unfold rAij; dsimp only [P1, P2]
    simp_rw [Finset.mul_sum]
    have hpt (i j : V) (X : ℝ) :
        ((1 - s) ^ 2 * a i + s ^ 2 * b i) * ((1 - t) ^ 2 * c j + t ^ 2 * d j) * X =
        (1 - s) ^ 2 * (1 - t) ^ 2 * (a i * c j * X) +
        (1 - s) ^ 2 * t ^ 2 * (a i * d j * X) +
        s ^ 2 * (1 - t) ^ 2 * (b i * c j * X) +
        s ^ 2 * t ^ 2 * (b i * d j * X) := by ring
    simp_rw [hpt, Finset.sum_add_distrib]
  have hK1_exp : rKv E μ P1 Q2 Q2 =
      (1 - s) ^ 2 * (1 - t) ^ 2 * rKv E μ a c c -
      2 * (1 - s) ^ 2 * t * (1 - t) * rKv E μ a c d +
      (1 - s) ^ 2 * t ^ 2 * rKv E μ a d d +
      s ^ 2 * (1 - t) ^ 2 * rKv E μ b c c -
      2 * s ^ 2 * t * (1 - t) * rKv E μ b c d +
      s ^ 2 * t ^ 2 * rKv E μ b d d := by
    dsimp only [P1, Q2]
    rw [rKv_add_idx, rKv_smul_idx, rKv_smul_idx]
    have hQ2 (x : V → ℝ) : rKv E μ x (fun v => (1 - t) * c v - t * d v) (fun v => (1 - t) * c v - t * d v) =
        (1 - t) ^ 2 * rKv E μ x c c - 2 * t * (1 - t) * rKv E μ x c d + t ^ 2 * rKv E μ x d d := by
      simp only [rKv_sub_left, rKv_sub_right, rKv_smul_left, rKv_smul_right]
      rw [rKv_symm E μ x d c]; ring
    rw [hQ2 a, hQ2 b]; ring
  have hK2_exp : rKv E μ P2 Q1 Q1 =
      (1 - s) ^ 2 * (1 - t) ^ 2 * rKv E μ c a a -
      2 * s * (1 - s) * (1 - t) ^ 2 * rKv E μ c a b +
      s ^ 2 * (1 - t) ^ 2 * rKv E μ c b b +
      (1 - s) ^ 2 * t ^ 2 * rKv E μ d a a -
      2 * s * (1 - s) * t ^ 2 * rKv E μ d a b +
      s ^ 2 * t ^ 2 * rKv E μ d b b := by
    dsimp only [P2, Q1]
    rw [rKv_add_idx, rKv_smul_idx, rKv_smul_idx]
    have hQ1 (x : V → ℝ) : rKv E μ x (fun v => (1 - s) * a v - s * b v) (fun v => (1 - s) * a v - s * b v) =
        (1 - s) ^ 2 * rKv E μ x a a - 2 * s * (1 - s) * rKv E μ x a b + s ^ 2 * rKv E μ x b b := by
      simp only [rKv_sub_left, rKv_sub_right, rKv_smul_left, rKv_smul_right]
      rw [rKv_symm E μ x b a]; ring
    rw [hQ1 c, hQ1 d]; ring
  have hA_diff_exp : rAv E μ Q1 Q1 Q2 Q2 - rAv E μ Q1 Q2 Q1 Q2 =
      (1 - s) ^ 2 * (1 - t) ^ 2 * (rAv E μ a a c c - rAv E μ a c a c) +
      (1 - s) ^ 2 * t ^ 2 * (rAv E μ a a d d - rAv E μ a d a d) +
      s ^ 2 * (1 - t) ^ 2 * (rAv E μ b b c c - rAv E μ b c b c) +
      s ^ 2 * t ^ 2 * (rAv E μ b b d d - rAv E μ b d b d) -
      2 * (1 - s) ^ 2 * t * (1 - t) * (rAv E μ a a c d - rAv E μ a c a d) -
      2 * s ^ 2 * t * (1 - t) * (rAv E μ b b c d - rAv E μ b c b d) -
      2 * s * (1 - s) * (1 - t) ^ 2 * (rAv E μ c c a b - rAv E μ a c b c) -
      2 * s * (1 - s) * t ^ 2 * (rAv E μ d d a b - rAv E μ a d b d) +
      2 * s * (1 - s) * t * (1 - t) * (2 * rAv E μ a b c d - rAv E μ a c b d - rAv E μ a d b c) := by
    have h1 : rAv E μ Q1 Q1 Q2 Q2 =
        (1 - s) ^ 2 * (1 - t) ^ 2 * rAv E μ a a c c -
        2 * (1 - s) ^ 2 * t * (1 - t) * rAv E μ a a c d +
        (1 - s) ^ 2 * t ^ 2 * rAv E μ a a d d -
        2 * s * (1 - s) * (1 - t) ^ 2 * rAv E μ a b c c +
        4 * s * (1 - s) * t * (1 - t) * rAv E μ a b c d -
        2 * s * (1 - s) * t ^ 2 * rAv E μ a b d d +
        s ^ 2 * (1 - t) ^ 2 * rAv E μ b b c c -
        2 * s ^ 2 * t * (1 - t) * rAv E μ b b c d +
        s ^ 2 * t ^ 2 * rAv E μ b b d d := by
      dsimp only [Q1, Q2]
      simp only [rAv_sub1, rAv_sub2, rAv_sub3, rAv_sub4, rAv_smul1, rAv_smul2, rAv_smul3, rAv_smul4]
      rw [rAv_symm12 E μ b a, rAv_symm12 E μ b a, rAv_symm12 E μ b a, rAv_symm12 E μ b a,
          rAv_symm34 E μ a a d c, rAv_symm34 E μ a b d c, rAv_symm34 E μ b b d c]
      ring
    have h2 : rAv E μ Q1 Q2 Q1 Q2 =
        (1 - s) ^ 2 * (1 - t) ^ 2 * rAv E μ a c a c -
        2 * (1 - s) ^ 2 * t * (1 - t) * rAv E μ a c a d +
        (1 - s) ^ 2 * t ^ 2 * rAv E μ a d a d -
        2 * s * (1 - s) * (1 - t) ^ 2 * rAv E μ a c b c +
        2 * s * (1 - s) * t * (1 - t) * (rAv E μ a c b d + rAv E μ a d b c) -
        2 * s * (1 - s) * t ^ 2 * rAv E μ a d b d +
        s ^ 2 * (1 - t) ^ 2 * rAv E μ b c b c -
        2 * s ^ 2 * t * (1 - t) * rAv E μ b c b d +
        s ^ 2 * t ^ 2 * rAv E μ b d b d := by
      dsimp only [Q1, Q2]
      simp only [rAv_sub1, rAv_sub2, rAv_sub3, rAv_sub4, rAv_smul1, rAv_smul2, rAv_smul3, rAv_smul4]
      rw [rAv_swap E μ a d a c, rAv_swap E μ b c a c, rAv_swap E μ b c a d, rAv_swap E μ b d a c,
          rAv_swap E μ b d a d, rAv_swap E μ b d b c]
      ring
    have hs1 : rAv E μ a b c c = rAv E μ c c a b := rAv_swap _ _ _ _ _ _
    have hs2 : rAv E μ a b d d = rAv E μ d d a b := rAv_swap _ _ _ _ _ _
    rw [h1, h2, hs1, hs2]; ring
  -- Instantiate the 4 corner identities and 4 edge identities:
  have hc_ac : rMv E μ a c - rTriple E μ a c d - rTriple E μ a c b + rAv E μ a b c d + rAv E μ a d c b =
      rAij E μ a c + rKv E μ a c c + rKv E μ c a a + (rAv E μ a a c c - rAv E μ a c a c) := by
    have := corner_id E hw a c b d ha hc' hb hd
    have hμeq : (fun v => a v + c v + b v + d v) = μ := by funext v; dsimp [μ]; ring
    rw [hμeq] at this; exact this
  have hc_ad : rMv E μ a d - rTriple E μ a d c - rTriple E μ a d b + rAv E μ a b d c + rAv E μ a c d b =
      rAij E μ a d + rKv E μ a d d + rKv E μ d a a + (rAv E μ a a d d - rAv E μ a d a d) := by
    have := corner_id E hw a d b c ha hd hb hc'
    have hμeq : (fun v => a v + d v + b v + c v) = μ := by funext v; dsimp [μ]; ring
    rw [hμeq] at this; exact this
  have hc_bc : rMv E μ b c - rTriple E μ b c d - rTriple E μ b c a + rAv E μ b a c d + rAv E μ b d c a =
      rAij E μ b c + rKv E μ b c c + rKv E μ c b b + (rAv E μ b b c c - rAv E μ b c b c) := by
    have := corner_id E hw b c a d hb hc' ha hd
    have hμeq : (fun v => b v + c v + a v + d v) = μ := by funext v; dsimp [μ]; ring
    rw [hμeq] at this; exact this
  have hc_bd : rMv E μ b d - rTriple E μ b d c - rTriple E μ b d a + rAv E μ b a d c + rAv E μ b c d a =
      rAij E μ b d + rKv E μ b d d + rKv E μ d b b + (rAv E μ b b d d - rAv E μ b d b d) := by
    have := corner_id E hw b d a c hb hd ha hc'
    have hμeq : (fun v => b v + d v + a v + c v) = μ := by funext v; dsimp [μ]; ring
    rw [hμeq] at this; exact this
  have he_acd : rTriple E μ a c d - rAv E μ a b c d =
      rKv E μ a c d + rAv E μ a a c d - rAv E μ a c a d := by
    have := edge_id E hw a c d b ha hc' hd hb
    have hμeq : (fun v => a v + c v + d v + b v) = μ := by funext v; dsimp [μ]; ring
    rw [hμeq] at this; exact this
  have he_bcd : rTriple E μ b c d - rAv E μ b a c d =
      rKv E μ b c d + rAv E μ b b c d - rAv E μ b c b d := by
    have := edge_id E hw b c d a hb hc' hd ha
    have hμeq : (fun v => b v + c v + d v + a v) = μ := by funext v; dsimp [μ]; ring
    rw [hμeq] at this; exact this
  have he_cab : rTriple E μ c a b - rAv E μ c d a b =
      rKv E μ c a b + rAv E μ c c a b - rAv E μ c a c b := by
    have := edge_id E hw c a b d hc' ha hb hd
    have hμeq : (fun v => c v + a v + b v + d v) = μ := by funext v; dsimp [μ]; ring
    rw [hμeq] at this; exact this
  have he_dab : rTriple E μ d a b - rAv E μ d c a b =
      rKv E μ d a b + rAv E μ d d a b - rAv E μ d a d b := by
    have := edge_id E hw d a b c hd ha hb hc'
    have hμeq : (fun v => d v + a v + b v + c v) = μ := by funext v; dsimp [μ]; ring
    rw [hμeq] at this; exact this
  -- Normalize remaining `rTriple` and `rAv` symmetries:
  have hT_symm23 (x y z : V → ℝ) : rTriple E μ x y z = rTriple E μ x z y := by
    unfold rTriple
    rw [r3v_symm23, rAv_swap E μ x y x z, rAv_symm34 E μ x y y z, rAv_symm34 E μ x z y z]; ring
  have hT_symm12 (x y z : V → ℝ) : rTriple E μ x y z = rTriple E μ y x z := by
    unfold rTriple; rw [r3v_symm12, rAv_symm12 E μ x y x z, rAv_symm12 E μ x y y z, rAv_swap E μ x z y z]; ring
  have ht1 : rTriple E μ a c b = rTriple E μ a b c := hT_symm23 a c b
  have ht2 : rTriple E μ a d c = rTriple E μ a c d := hT_symm23 a d c
  have ht3 : rTriple E μ a d b = rTriple E μ a b d := hT_symm23 a d b
  have ht4 : rTriple E μ b c a = rTriple E μ a b c := (hT_symm23 b c a).trans (hT_symm12 b a c)
  have ht5 : rTriple E μ b d c = rTriple E μ b c d := hT_symm23 b d c
  have ht6 : rTriple E μ b d a = rTriple E μ a b d := (hT_symm23 b d a).trans (hT_symm12 b a d)
  have ht7 : rTriple E μ c a b = rTriple E μ a b c := (hT_symm12 c a b).trans (hT_symm23 a c b)
  have ht8 : rTriple E μ d a b = rTriple E μ a b d := (hT_symm12 d a b).trans (hT_symm23 a d b)
  have ha1 : rAv E μ a d c b = rAv E μ a d b c := rAv_symm34 _ _ _ _ _ _
  have ha2 : rAv E μ a b d c = rAv E μ a b c d := rAv_symm34 _ _ _ _ _ _
  have ha3 : rAv E μ a c d b = rAv E μ a c b d := rAv_symm34 _ _ _ _ _ _
  have ha4 : rAv E μ b a c d = rAv E μ a b c d := rAv_symm12 _ _ _ _ _ _
  have ha5 : rAv E μ b d c a = rAv E μ a c b d := by rw [rAv_swap, rAv_symm12]
  have ha6 : rAv E μ b a d c = rAv E μ a b c d := by rw [rAv_symm12, rAv_symm34]
  have ha7 : rAv E μ b c d a = rAv E μ a d b c := by rw [rAv_swap, rAv_symm12]
  have ha8 : rAv E μ c d a b = rAv E μ a b c d := rAv_swap _ _ _ _ _ _
  have ha9 : rAv E μ d c a b = rAv E μ a b c d := by rw [rAv_swap, rAv_symm34]
  have ha10 : rAv E μ c a c b = rAv E μ a c b c := by rw [rAv_symm12, rAv_symm34]
  have ha11 : rAv E μ d a d b = rAv E μ a d b d := by rw [rAv_symm12, rAv_symm34]
  rw [hAij_exp, hK1_exp, hK2_exp, hA_diff_exp]
  unfold Bpoly_rooted
  simp only [ht1, ht2, ht3, ht4, ht5, ht6, ha1, ha2, ha3, ha4, ha5, ha6, ha7] at hc_ac hc_ad hc_bc hc_bd
  simp only [ht7, ht8, ha4, ha8, ha9, ha10, ha11] at he_acd he_bcd he_cab he_dab
  linear_combination
    (1 - s) ^ 2 * (1 - t) ^ 2 * hc_ac +
    (1 - s) ^ 2 * t ^ 2 * hc_ad +
    s ^ 2 * (1 - t) ^ 2 * hc_bc +
    s ^ 2 * t ^ 2 * hc_bd -
    2 * (1 - s) ^ 2 * t * (1 - t) * he_acd -
    2 * s ^ 2 * t * (1 - t) * he_bcd -
    2 * s * (1 - s) * (1 - t) ^ 2 * he_cab -
    2 * s * (1 - s) * t ^ 2 * he_dab

/-- **Universal Theorem 2 Corollary (`Bpoly_rooted_nonneg`)**:
    Titov's `Bpoly(s, t) ≥ 0` holds unconditionally for EVERY clean nonnegative graph `(V, E)`,
    ALL nonnegative 4-terminal attachment vectors `a, b, c, d`, and ALL `s, t ∈ ℝ`! -/
theorem Bpoly_rooted_nonneg (E : List (WEdge V)) (hc : cleanW E) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (a b c d : V → ℝ) (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (hc' : ∀ v, 0 ≤ c v) (hd : ∀ v, 0 ≤ d v) (s t : ℝ) :
    0 ≤ Bpoly_rooted E a b c d s t := by
  rw [Bpoly_rooted_eq_sum_four E hw a b c d ha hb hc' hd s t]
  let μ : V → ℝ := fun v => a v + b v + c v + d v
  have hμ : ∀ v, 0 ≤ μ v := fun v => by dsimp [μ]; linarith [ha v, hb v, hc' v, hd v]
  have hP1 : ∀ v, 0 ≤ (1 - s) ^ 2 * a v + s ^ 2 * b v := fun v =>
    add_nonneg (mul_nonneg (sq_nonneg _) (ha v)) (mul_nonneg (sq_nonneg _) (hb v))
  have hP2 : ∀ v, 0 ≤ (1 - t) ^ 2 * c v + t ^ 2 * d v := fun v =>
    add_nonneg (mul_nonneg (sq_nonneg _) (hc' v)) (mul_nonneg (sq_nonneg _) (hd v))
  have h1 := rAij_nonneg E hc hw μ hμ _ _ hP1 hP2
  have h2 := rKv_psd E hc hw μ hμ _ hP1 (fun v => (1 - t) * c v - t * d v)
  have h3 := rKv_psd E hc hw μ hμ _ hP2 (fun v => (1 - s) * a v - s * b v)
  have h4 := rAv_cauchy_schwarz E hc hw μ hμ (fun v => (1 - s) * a v - s * b v)
    (fun v => (1 - t) * c v - t * d v)
  linarith

/-- **Universal Theorem 3 (`Vx_rooted_nonneg`)**:
    Titov's `Vx ≥ 0` holds unconditionally for EVERY clean nonnegative graph `(V, E)`
    and ALL nonnegative `a, b, c, d`, as a direct specialization of `Bpoly_rooted_nonneg`! -/
theorem Vx_rooted_nonneg (E : List (WEdge V)) (hc : cleanW E) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (a b c d : V → ℝ) (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (hc' : ∀ v, 0 ≤ c v) (hd : ∀ v, 0 ≤ d v) :
    let μ : V → ℝ := fun v => a v + b v + c v + d v
    let M1 := rMv E μ a c + rMv E μ a d
    let M2 := rMv E μ b c + rMv E μ b d
    (M1 + M2) * (rTriple E μ a b c + rTriple E μ a b d - rAv E μ a c b d - rAv E μ a d b c) ≤ M1 * M2 := by
  intro μ M1 M2
  have hμ : ∀ v, 0 ≤ μ v := fun v => by dsimp [μ]; linarith [ha v, hb v, hc' v, hd v]
  let h : V → ℝ := fun v => c v + d v
  have hh : ∀ v, 0 ≤ h v := fun v => add_nonneg (hc' v) (hd v)
  have hμ_eq : (fun v => a v + b v + h v + (0 : V → ℝ) v) = μ := by
    funext v; dsimp [h, μ]; ring
  have hM1 : rMv E μ a h = M1 := by
    dsimp [M1, h]; rw [rMv_symm, rMv_add_left, rMv_symm E μ c, rMv_symm E μ d]
  have hM2 : rMv E μ b h = M2 := by
    dsimp [M2, h]; rw [rMv_symm, rMv_add_left, rMv_symm E μ c, rMv_symm E μ d]
  have hM1_nn : 0 ≤ M1 := by
    rw [← hM1]; unfold rMv
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (ha i) (rM_nonneg E hw μ hμ i j)) (hh j)
  have hM2_nn : 0 ≤ M2 := by
    rw [← hM2]; unfold rMv
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hb i) (rM_nonneg E hw μ hμ i j)) (hh j)
  have hT_zero (p q : V → ℝ) : rTriple E μ p q (0 : V → ℝ) = 0 := by
    unfold rTriple r3v rAv rMv r22v; simp
  have hA_zero (p q r : V → ℝ) : rAv E μ p q r (0 : V → ℝ) = 0 := by
    unfold rAv rMv r22v; simp
  have hT_h : rTriple E μ a b h =
      rTriple E μ a b c + rTriple E μ a b d - rAv E μ a c b d - rAv E μ a d b c := by
    unfold rTriple
    have h3 : r3v E μ a b h = r3v E μ a b c + r3v E μ a b d := by
      unfold r3v; dsimp [h]; simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    have hA1 : rAv E μ a b a h = rAv E μ a b a c + rAv E μ a b a d := rAv_add4 _ _ _ _ _ _ _
    have hA2 : rAv E μ a b b h = rAv E μ a b b c + rAv E μ a b b d := rAv_add4 _ _ _ _ _ _ _
    have hA3 : rAv E μ a h b h = rAv E μ a c b c + rAv E μ a c b d + rAv E μ a d b c + rAv E μ a d b d := by
      dsimp [h]; rw [rAv_add2, rAv_add4, rAv_add4]; ring
    linarith
  have hB (s : ℝ) : 0 ≤ M1 * (1 - s) ^ 2 + M2 * s ^ 2 -
      (rTriple E μ a b c + rTriple E μ a b d - rAv E μ a c b d - rAv E μ a d b c) := by
    have hnn := Bpoly_rooted_nonneg E hc hw a b h 0 ha hb hh (fun _ => le_rfl) s 0
    unfold Bpoly_rooted at hnn; dsimp only at hnn
    rw [hμ_eq, hM1, hM2, hT_h, hT_zero, hT_zero, hT_zero, hA_zero, hA_zero] at hnn
    have hAz : rAv E μ a (0 : V → ℝ) b h = 0 := by rw [rAv_swap]; exact hA_zero b h a
    have hMz : rMv E μ a (0 : V → ℝ) = 0 := by unfold rMv; simp
    have hMz2 : rMv E μ b (0 : V → ℝ) = 0 := by unfold rMv; simp
    rw [hAz, hMz, hMz2] at hnn
    linarith
  rcases eq_or_lt_of_le (add_nonneg hM1_nn hM2_nn) with hsum0 | hsum_pos
  · have h1 : M1 = 0 := by linarith
    have h2 : M2 = 0 := by linarith
    rw [h1, h2]; norm_num
  · have h := hB (M1 / (M1 + M2))
    have hmul := mul_nonneg hsum_pos.le h
    have heq : (M1 + M2) * (M1 * (1 - M1 / (M1 + M2)) ^ 2 + M2 * (M1 / (M1 + M2)) ^ 2 -
        (rTriple E μ a b c + rTriple E μ a b d - rAv E μ a c b d - rAv E μ a d b c)) =
        M1 * M2 - (M1 + M2) * (rTriple E μ a b c + rTriple E μ a b d - rAv E μ a c b d - rAv E μ a d b c) := by
      field_simp [hsum_pos.ne']; ring
    linarith

/-- Symmetric corollary `Vy ≥ 0` for all clean nonnegative graphs. -/
theorem Vy_rooted_nonneg (E : List (WEdge V)) (hc : cleanW E) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (a b c d : V → ℝ) (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v)
    (hc' : ∀ v, 0 ≤ c v) (hd : ∀ v, 0 ≤ d v) :
    let μ : V → ℝ := fun v => a v + b v + c v + d v
    let M1 := rMv E μ a c + rMv E μ b c
    let M2 := rMv E μ a d + rMv E μ b d
    (M1 + M2) * (rTriple E μ a c d + rTriple E μ b c d - rAv E μ a c b d - rAv E μ a d b c) ≤ M1 * M2 := by
  intro μ M1 M2
  have h := Vx_rooted_nonneg E hc hw c d a b hc' hd ha hb
  dsimp only at h
  have hμeq : (fun v => c v + d v + a v + b v) = μ := by funext v; dsimp [μ]; ring
  rw [hμeq] at h
  have hT_symm23 (x y z : V → ℝ) : rTriple E μ x y z = rTriple E μ x z y := by
    unfold rTriple
    rw [r3v_symm23, rAv_swap E μ x y x z, rAv_symm34 E μ x y y z, rAv_symm34 E μ x z y z]; ring
  have hT_symm12 (x y z : V → ℝ) : rTriple E μ x y z = rTriple E μ y x z := by
    unfold rTriple; rw [r3v_symm12, rAv_symm12 E μ x y x z, rAv_symm12 E μ x y y z, rAv_swap E μ x z y z]; ring
  have h1 : rMv E μ c a = rMv E μ a c := rMv_symm _ _ _ _
  have h2 : rMv E μ c b = rMv E μ b c := rMv_symm _ _ _ _
  have h3 : rMv E μ d a = rMv E μ a d := rMv_symm _ _ _ _
  have h4 : rMv E μ d b = rMv E μ b d := rMv_symm _ _ _ _
  have h5 : rTriple E μ c d a = rTriple E μ a c d := (hT_symm23 c d a).trans (hT_symm12 c a d)
  have h6 : rTriple E μ c d b = rTriple E μ b c d := (hT_symm23 c d b).trans (hT_symm12 c b d)
  have h7 : rAv E μ c a d b = rAv E μ a c b d := by rw [rAv_symm12, rAv_symm34]
  have h8 : rAv E μ c b d a = rAv E μ a d b c := by rw [rAv_swap, rAv_symm12, rAv_symm34]
  rw [h1, h2, h3, h4, h5, h6, h7, h8] at h
  exact h

end UniversalBpoly

end ForestStability

