import MatrixStable

/-!
# Centeno's Four-Vertex Matrix Inequality (`Theorem thm:matrix`, 2026-12-28)

Formalizes Sections 2–4 of `sources/centeno.tex` (Ignacio Bolívar Centeno, 2026-12-28)
completely from scratch on top of `MatrixStable.lean`'s `forestKNum_nonneg`:

1. Block notation for rooted spanning forests on `(V, E, μ)`:
   `rM`, `r3`, `r22`, `rA`, `rK`, and exact identities `rM_row_sum`, `rA_mu_eq`, `rK_psd`.
2. Vertex-removal identity (`lem:remove`) reducing `V` to `V' := {v : V // v ≠ x}`
   with `β v = w(x, v)` and `μ' v = μ v + β v`:
   `Z = Z' * S`, `rM x v = h v / S`, `S * (rM - rM') = S² * rK x = h hᵀ + Φ`,
   and `J μ + diag J = S * h`.
3. `prop_real` (`Proposition prop:real`): for every splitting `μ = ∑_{i : Fin k} z_i`
   with `z_i ≥ 0`, all `x, y : V`, and all `ξ : Fin k → ℝ`:
   ```
     0 ≤ rF E z x y ξ   ∧   (rL E z x y ξ)² ≤ 2 * rM E μ x y * rF E z x y ξ.
   ```
4. `centeno_matrix_ineq` (`Theorem thm:matrix`) & `centeno_cor_used` (`Corollary cor:used`):
   for every `cleanW` nonnegative graph with 4 distinct marks `a, b, c, d`,
   the symmetric `2 × 2` matrix
   ```
     [[n_abc - ρ, ρ - (σ+τ)/2], [ρ - (σ+τ)/2, n_abd - ρ]]
   ```
   is positive semidefinite!

Prepared by Liuning Peng (@Magicalliuning) with Antigravity.
-/

namespace ForestStability

open SimpleGraph BigOperators

section RootedBlocks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Normalized weight of acyclic forests of `E` where `i, j` lie in one live tree (`M_{ij}`). -/
noncomputable def rM (E : List (WEdge V)) (μ : V → ℝ) (i j : V) : ℝ :=
  forestN E μ i j

/-- Normalized weight of acyclic forests where `i, j, k` lie in one live tree (`⟨ijk⟩`). -/
noncomputable def r3Num (E : List (WEdge V)) (μ : V → ℝ) (i j k : V) : ℝ :=
  ∑ F : Finset (Fin E.length),
    @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
        (fromEdgeSet (edgeSub E F)).Reachable i j ∧ (fromEdgeSet (edgeSub E F)).Reachable i k)
      (Classical.propDecidable _)
      (edgeWeight E F * ∏ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) i), compWeight μ C) 0

noncomputable def r3 (E : List (WEdge V)) (μ : V → ℝ) (i j k : V) : ℝ :=
  r3Num E μ i j k / forestR E μ

/-- Normalized weight of acyclic forests where `i, j` lie in one live tree and `k, l` in another (`⟨ij|kl⟩`). -/
noncomputable def r22Num (E : List (WEdge V)) (μ : V → ℝ) (i j k l : V) : ℝ :=
  ∑ F : Finset (Fin E.length),
    @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
        (fromEdgeSet (edgeSub E F)).Reachable i j ∧
        (fromEdgeSet (edgeSub E F)).Reachable k l ∧
        ¬ (fromEdgeSet (edgeSub E F)).Reachable i k)
      (Classical.propDecidable _)
      (edgeWeight E F *
        ∏ C ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) i)).erase (compOf (edgeSub E F) k),
          compWeight μ C) 0

noncomputable def r22 (E : List (WEdge V)) (μ : V → ℝ) (i j k l : V) : ℝ :=
  r22Num E μ i j k l / forestR E μ

/-- Bilinear extension of `rM`. -/
noncomputable def rMv (E : List (WEdge V)) (μ : V → ℝ) (p q : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, p i * rM E μ i j * q j

/-- Multilinear extension of `r3`. -/
noncomputable def r3v (E : List (WEdge V)) (μ : V → ℝ) (p q s : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, ∑ k : V, p i * q j * s k * r3 E μ i j k

/-- Multilinear extension of `r22`. -/
noncomputable def r22v (E : List (WEdge V)) (μ : V → ℝ) (p q r s : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, ∑ k : V, ∑ l : V, p i * q j * r k * s l * r22 E μ i j k l

/-- `A(pq|rs) = M(p,q) M(r,s) - ⟨pq|rs⟩`. -/
noncomputable def rAv (E : List (WEdge V)) (μ : V → ℝ) (p q r s : V → ℝ) : ℝ :=
  rMv E μ p q * rMv E μ r s - r22v E μ p q r s

/-- `K_s(p,q) = ∑_k s_k A(kk|pq)`. -/
noncomputable def rKv (E : List (WEdge V)) (μ : V → ℝ) (s p q : V → ℝ) : ℝ :=
  ∑ k : V, s k * rAv E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0) p q

lemma forestR_pos (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (μ : V → ℝ) (hμ : ∀ v : V, 0 ≤ μ v) : 0 < forestR E μ := by
  have hcw (C : Finset V) : 0 ≤ compWeight μ C := by
    dsimp [compWeight]; linarith [Finset.sum_nonneg (s := C) fun v _ => hμ v]
  have hnn (F : Finset (Fin E.length)) :
      0 ≤ @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
        (edgeWeight E F * ∏ C ∈ compSets (edgeSub E F), compWeight μ C) 0 := by
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun i _ => hw _ (List.get_mem E i))
        (Finset.prod_nonneg fun C _ => hcw C)
    · exact le_rfl
  have h0 : 1 ≤ @ite ℝ ((fromEdgeSet (edgeSub E ∅)).IsAcyclic) (Classical.propDecidable _)
      (edgeWeight E ∅ * ∏ C ∈ compSets (edgeSub E ∅), compWeight μ C) 0 := by
    have he : edgeSub E ∅ = ∅ := by ext x; simp [edgeSub]
    rw [he, if_pos (by rw [fromEdgeSet_empty]; exact isAcyclic_bot)]
    simp only [edgeWeight, Finset.prod_empty, one_mul]
    have hprod_ge1 (S : Finset (Finset V)) : 1 ≤ ∏ C ∈ S, compWeight μ C := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert C S hCS ih =>
        rw [Finset.prod_insert hCS]
        have hC1 : 1 ≤ compWeight μ C := by
          dsimp [compWeight]; linarith [Finset.sum_nonneg (s := C) fun v _ => hμ v]
        nlinarith
    exact hprod_ge1 _
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (h0.trans (Finset.single_le_sum (fun F _ => hnn F) (Finset.mem_univ ∅)))

lemma rM_symm (E : List (WEdge V)) (μ : V → ℝ) (i j : V) : rM E μ i j = rM E μ j i := by
  unfold rM forestN forestNNum; congr 1
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases h : (fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable i j
  · rw [if_pos h, if_pos ⟨h.1, h.2.symm⟩, compOf_eq_iff.mpr h.2]
  · rw [if_neg h, if_neg (fun ⟨h1, h2⟩ => h ⟨h1, h2.symm⟩)]

lemma rM_nonneg (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (μ : V → ℝ) (hμ : ∀ v : V, 0 ≤ μ v) (i j : V) : 0 ≤ rM E μ i j := by
  refine div_nonneg (Finset.sum_nonneg fun F _ => ?_) (forestR_pos E hw μ hμ).le
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun idx _ => hw _ (List.get_mem E idx))
      (Finset.prod_nonneg fun C _ => by dsimp [compWeight]; linarith [Finset.sum_nonneg (s := C) fun v _ => hμ v])
  · exact le_rfl

/-- `rA(kk|pp)` equals `forestKNum E μ k p / (forestR E μ)²`! -/
lemma rAv_diag_self_eq_KNum (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (μ : V → ℝ) (hμ : ∀ v : V, 0 ≤ μ v) (k : V) (p : V → ℝ) :
    rAv E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0) p p =
    forestKNum E μ k p / (forestR E μ) ^ 2 := by
  have hZ : 0 < forestR E μ := forestR_pos E hw μ hμ
  have hMv_k : rMv E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0) =
      forestNNum E μ k k / forestR E μ := by
    simp [rMv, rM, forestN]
  have hMv_pp : rMv E μ p p = (∑ u : V, ∑ v : V, p u * forestNNum E μ u v * p v) / forestR E μ := by
    unfold rMv rM forestN
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => by rw [div_eq_mul_inv]; ring
  have h22_k : r22v E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0) p p =
      (∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F *
            ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) k),
              (∑ u ∈ C, p u) ^ 2 *
                ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) k)).erase C, compWeight μ C') 0) /
      forestR E μ := by
    unfold r22v r22
    have hcollapse :
        (∑ i : V, ∑ j : V, ∑ u : V, ∑ v : V,
          (if i = k then (1 : ℝ) else 0) * (if j = k then 1 else 0) * p u * p v *
            (r22Num E μ i j u v / forestR E μ)) =
        ∑ u : V, ∑ v : V, p u * p v * (r22Num E μ k k u v / forestR E μ) := by
      simp [ite_mul, one_mul, zero_mul]
    rw [hcollapse]
    unfold r22Num
    have hsw : ∑ u : V, ∑ v : V, p u * p v * ((∑ F, @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
        (fromEdgeSet (edgeSub E F)).Reachable k k ∧ (fromEdgeSet (edgeSub E F)).Reachable u v ∧
        ¬ (fromEdgeSet (edgeSub E F)).Reachable k u) (Classical.propDecidable _)
        (edgeWeight E F *
          ∏ C ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) k)).erase (compOf (edgeSub E F) u),
            compWeight μ C) 0) / forestR E μ) =
      (∑ F, ∑ u : V, ∑ v : V, @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
        (fromEdgeSet (edgeSub E F)).Reachable u v ∧ ¬ (fromEdgeSet (edgeSub E F)).Reachable k u)
        (Classical.propDecidable _)
        (edgeWeight E F * (p u * p v) *
          ∏ C ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) k)).erase (compOf (edgeSub E F) u),
            compWeight μ C) 0) / forestR E μ := by
      simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
      congr 1
      calc (∑ u : V, ∑ v : V, ∑ F : Finset (Fin E.length),
              p u * p v * @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
                (fromEdgeSet (edgeSub E F)).Reachable k k ∧ (fromEdgeSet (edgeSub E F)).Reachable u v ∧
                ¬ (fromEdgeSet (edgeSub E F)).Reachable k u) (Classical.propDecidable _)
                (edgeWeight E F *
                  ∏ C ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) k)).erase (compOf (edgeSub E F) u),
                    compWeight μ C) 0)
          = ∑ u : V, ∑ F : Finset (Fin E.length), ∑ v : V,
              p u * p v * @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
                (fromEdgeSet (edgeSub E F)).Reachable k k ∧ (fromEdgeSet (edgeSub E F)).Reachable u v ∧
                ¬ (fromEdgeSet (edgeSub E F)).Reachable k u) (Classical.propDecidable _)
                (edgeWeight E F *
                  ∏ C ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) k)).erase (compOf (edgeSub E F) u),
                    compWeight μ C) 0 :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ F : Finset (Fin E.length), ∑ u : V, ∑ v : V,
              p u * p v * @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
                (fromEdgeSet (edgeSub E F)).Reachable k k ∧ (fromEdgeSet (edgeSub E F)).Reachable u v ∧
                ¬ (fromEdgeSet (edgeSub E F)).Reachable k u) (Classical.propDecidable _)
                (edgeWeight E F *
                  ∏ C ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) k)).erase (compOf (edgeSub E F) u),
                    compWeight μ C) 0 :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun v _ => ?_
            by_cases h : (fromEdgeSet (edgeSub E F)).IsAcyclic ∧
                (fromEdgeSet (edgeSub E F)).Reachable u v ∧ ¬ (fromEdgeSet (edgeSub E F)).Reachable k u
            · rw [if_pos ⟨h.1, .rfl, h.2⟩, if_pos h]; ring
            · rw [if_neg (fun h' => h ⟨h'.1, h'.2.2⟩), if_neg h]; ring
    rw [hsw]; congr 1; refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · rw [if_pos hF, Finset.mul_sum]
      let cs := compSets (edgeSub E F)
      let Ck := compOf (edgeSub E F) k
      have hdisj := compSets_pairwise_disjoint (edgeSub E F)
      have hcov := compSets_cover (edgeSub E F)
      let f : V → ℝ := fun u => ∑ v : V,
        @ite ℝ ((fromEdgeSet (edgeSub E F)).Reachable u v ∧ ¬ (fromEdgeSet (edgeSub E F)).Reachable k u)
          (Classical.propDecidable _)
          (edgeWeight E F * (p u * p v) *
            ∏ C' ∈ (cs.erase Ck).erase (compOf (edgeSub E F) u), compWeight μ C') 0
      have hf_eq : ∑ u : V, ∑ v : V,
          @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
            (fromEdgeSet (edgeSub E F)).Reachable u v ∧ ¬ (fromEdgeSet (edgeSub E F)).Reachable k u)
            (Classical.propDecidable _)
            (edgeWeight E F * (p u * p v) *
              ∏ C' ∈ (cs.erase Ck).erase (compOf (edgeSub E F) u), compWeight μ C') 0 = ∑ u : V, f u :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
          by_cases h : (fromEdgeSet (edgeSub E F)).Reachable u v ∧ ¬ (fromEdgeSet (edgeSub E F)).Reachable k u
          · rw [if_pos ⟨hF, h⟩, if_pos h]
          · rw [if_neg (fun h' => h h'.2), if_neg h]
      have hbi : (Finset.univ : Finset V) = cs.biUnion id := by
        ext u; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]; exact hcov u
      have hpart_u : (∑ u : V, f u) = ∑ C ∈ cs, ∑ u ∈ C, f u := by
        rw [hbi]
        exact Finset.sum_biUnion fun a ha b hb hab => hdisj ha hb hab
      rw [hf_eq, hpart_u]
      have hCk_mem : Ck ∈ cs := compSets_mem_iff.mpr ⟨k, rfl⟩
      rw [← Finset.add_sum_erase cs _ hCk_mem]
      have hzero : ∑ u ∈ Ck, f u = 0 :=
        Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => by
          rw [if_neg (fun h => h.2 (mem_compOf.mp hu))]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun C hC => ?_
      have hC_cs : C ∈ cs := Finset.mem_of_mem_erase hC
      have hC_ne : C ≠ Ck := (Finset.mem_erase.mp hC).1
      have hterm : ∑ u ∈ C, f u =
          ∑ u ∈ C, ∑ v ∈ C, edgeWeight E F * (p u * p v) *
            ∏ C' ∈ (cs.erase Ck).erase C, compWeight μ C' := by
        refine Finset.sum_congr rfl fun u hu => ?_
        dsimp [f]
        have hCu : compOf (edgeSub E F) u = C := compSets_eq_of_mem hC_cs hu
        have hnot_k : ¬ (fromEdgeSet (edgeSub E F)).Reachable k u := fun hr =>
          hC_ne (hCu.symm.trans (compOf_eq_iff.mpr hr).symm)
        have hmem_v (v : V) : (fromEdgeSet (edgeSub E F)).Reachable u v ↔ v ∈ C := by
          rw [← hCu, mem_compOf]
        have hite_v (v : V) :
            @ite ℝ ((fromEdgeSet (edgeSub E F)).Reachable u v ∧ ¬ (fromEdgeSet (edgeSub E F)).Reachable k u)
              (Classical.propDecidable _)
              (edgeWeight E F * (p u * p v) * ∏ C' ∈ (cs.erase Ck).erase (compOf (edgeSub E F) u), compWeight μ C') 0 =
            if v ∈ C then
              edgeWeight E F * (p u * p v) * ∏ C' ∈ (cs.erase Ck).erase C, compWeight μ C' else 0 := by
          by_cases hv : v ∈ C
          · rw [if_pos ⟨(hmem_v v).mpr hv, hnot_k⟩, if_pos hv, hCu]
          · rw [if_neg (fun h => hv ((hmem_v v).mp h.1)), if_neg hv]
        rw [Finset.sum_congr rfl fun v _ => hite_v v, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext v; simp) (fun _ _ => rfl)
      rw [hterm]
      have hfac : (∑ u ∈ C, ∑ v ∈ C, p u * p v) = (∑ u ∈ C, p u) ^ 2 := by
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
      calc ∑ u ∈ C, ∑ v ∈ C, edgeWeight E F * (p u * p v) * ∏ C' ∈ (cs.erase Ck).erase C, compWeight μ C'
          = edgeWeight E F * (∑ u ∈ C, ∑ v ∈ C, p u * p v) * ∏ C' ∈ (cs.erase Ck).erase C, compWeight μ C' := by
              rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]
        _ = edgeWeight E F * ((∑ u ∈ C, p u) ^ 2 * ∏ C' ∈ (cs.erase Ck).erase C, compWeight μ C') := by
              rw [hfac]; ring
    · simp [hF]
  unfold rAv forestKNum
  rw [hMv_k, hMv_pp, h22_k]
  field_simp [hZ.ne']

/-- **Lemma `lem:K` of Centeno (2026-12-28)**: for `s ≥ 0`, `K_s` is positive semidefinite! -/
theorem rKv_psd (E : List (WEdge V)) (hc : cleanW E) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (μ : V → ℝ) (hμ : ∀ v : V, 0 ≤ μ v) (s : V → ℝ) (hs : ∀ v : V, 0 ≤ s v) (p : V → ℝ) :
    0 ≤ rKv E μ s p p := by
  unfold rKv
  refine Finset.sum_nonneg fun k _ => mul_nonneg (hs k) ?_
  rw [rAv_diag_self_eq_KNum E hw μ hμ k p]
  exact div_nonneg (forestKNum_nonneg E hc hw μ k p) (sq_nonneg _)

/-- **Equation `(eq:row)` of Centeno**: `M μ + diag M = 1`. -/
lemma rM_row_sum (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (μ : V → ℝ) (hμ : ∀ v : V, 0 ≤ μ v) (k : V) :
    (∑ l : V, rM E μ k l * μ l) + rM E μ k k = 1 := by
  have hZ := (forestR_pos E hw μ hμ).ne'
  have hnum : (∑ l : V, forestNNum E μ k l * μ l) + forestNNum E μ k k = forestR E μ := by
    unfold forestNNum forestR
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · let cs := compSets (edgeSub E F)
      let Ck := compOf (edgeSub E F) k
      have hCk_mem : Ck ∈ cs := compSets_mem_iff.mpr ⟨k, rfl⟩
      rw [if_pos ⟨hF, .rfl⟩, if_pos hF]
      have hl_sum : ∑ l : V, @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
            (fromEdgeSet (edgeSub E F)).Reachable k l) (Classical.propDecidable _)
          (edgeWeight E F * ∏ C ∈ cs.erase Ck, compWeight μ C) 0 * μ l =
        (∑ l ∈ Ck, μ l) * (edgeWeight E F * ∏ C ∈ cs.erase Ck, compWeight μ C) := by
        have h1 : ∀ l : V, @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
              (fromEdgeSet (edgeSub E F)).Reachable k l) (Classical.propDecidable _)
            (edgeWeight E F * ∏ C ∈ cs.erase Ck, compWeight μ C) 0 * μ l =
          if l ∈ Ck then
            μ l * (edgeWeight E F * ∏ C ∈ cs.erase Ck, compWeight μ C) else 0 := by
          intro l; by_cases hl : l ∈ Ck
          · rw [if_pos hl, if_pos ⟨hF, mem_compOf.mp hl⟩]; ring
          · rw [if_neg hl, if_neg (fun h => hl (mem_compOf.mpr h.2)), zero_mul]
        rw [Finset.sum_congr rfl fun l _ => h1 l, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun l : V => l ∈ Ck) = Ck := by ext l; simp
        rw [hf, ← Finset.sum_mul]
      change (∑ l : V, @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
            (fromEdgeSet (edgeSub E F)).Reachable k l) (Classical.propDecidable _)
          (edgeWeight E F * ∏ C ∈ cs.erase Ck, compWeight μ C) 0 * μ l) +
        edgeWeight E F * ∏ C ∈ cs.erase Ck, compWeight μ C =
        edgeWeight E F * ∏ C ∈ cs, compWeight μ C
      rw [hl_sum, ← Finset.mul_prod_erase cs (compWeight μ) hCk_mem]
      dsimp [compWeight]; ring
    · simp [hF]
  unfold rM forestN
  have h1 : (∑ l : V, forestNNum E μ k l / forestR E μ * μ l) + forestNNum E μ k k / forestR E μ =
      ((∑ l : V, forestNNum E μ k l * μ l) + forestNNum E μ k k) / forestR E μ := by
    simp_rw [div_eq_mul_inv]
    rw [add_mul, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun l _ => by ring
  rw [h1, hnum, div_self hZ]

/-- **Equation `(eq:full)` of Centeno**: `A(pq|sμ) = ⟨pqs⟩ - K_s(p, q)`. -/
lemma rA_mu_eq (E : List (WEdge V)) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    (μ : V → ℝ) (hμ : ∀ v : V, 0 ≤ μ v) (p q s : V → ℝ) :
    rAv E μ p q s μ = r3v E μ p q s - rKv E μ s p q := by
  classical
  have hZ := (forestR_pos E hw μ hμ).ne'
  have hpt (i j k : V) :
      rAv E μ (fun v => if v = i then 1 else 0) (fun v => if v = j then 1 else 0)
        (fun v => if v = k then 1 else 0) μ =
      r3 E μ i j k - rAv E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0)
        (fun v => if v = i then 1 else 0) (fun v => if v = j then 1 else 0) := by
    have hM1 : rMv E μ (fun v => if v = i then 1 else 0) (fun v => if v = j then 1 else 0) = rM E μ i j := by
      simp [rMv]
    have hM2 : rMv E μ (fun v => if v = k then 1 else 0) μ = 1 - rM E μ k k := by
      have hr := rM_row_sum E hw μ hμ k
      simp [rMv]; linarith
    have hM3 : rMv E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0) = rM E μ k k := by
      simp [rMv]
    have h22_rel :
        (∑ l : V, μ l * r22Num E μ i j k l) =
        forestNNum E μ i j - r3Num E μ i j k - r22Num E μ k k i j := by
      unfold r22Num forestNNum r3Num
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun F _ => ?_
      by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
      · by_cases hij : (fromEdgeSet (edgeSub E F)).Reachable i j
        · let cs := compSets (edgeSub E F)
          let Ci := compOf (edgeSub E F) i
          let Ck := compOf (edgeSub E F) k
          have hCi_mem : Ci ∈ cs := compSets_mem_iff.mpr ⟨i, rfl⟩
          have hCk_mem : Ck ∈ cs := compSets_mem_iff.mpr ⟨k, rfl⟩
          by_cases hik : (fromEdgeSet (edgeSub E F)).Reachable i k
          · simp [hF, hij, hik, hik.symm]
          · have hCne : Ck ≠ Ci := fun h => hik (compOf_eq_iff.mp h).symm
            have hCk_er : Ck ∈ cs.erase Ci := Finset.mem_erase.mpr ⟨hCne, hCk_mem⟩
            rw [if_pos ⟨hF, hij⟩, if_neg (fun h => hik h.2.2), sub_zero,
                if_pos ⟨hF, .rfl, hij, fun h => hik h.symm⟩]
            have heq_er : (cs.erase Ck).erase Ci = (cs.erase Ci).erase Ck := by
              ext C; simp [and_left_comm]
            have hL_eq : ∑ l : V, μ l * @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
                (fromEdgeSet (edgeSub E F)).Reachable i j ∧
                (fromEdgeSet (edgeSub E F)).Reachable k l ∧
                ¬ (fromEdgeSet (edgeSub E F)).Reachable i k) (Classical.propDecidable _)
                (edgeWeight E F * ∏ C ∈ (cs.erase Ci).erase Ck, compWeight μ C) 0 =
              (∑ l ∈ Ck, μ l) * (edgeWeight E F * ∏ C ∈ (cs.erase Ci).erase Ck, compWeight μ C) := by
              have h1 : ∀ l : V, μ l * @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic ∧
                  (fromEdgeSet (edgeSub E F)).Reachable i j ∧
                  (fromEdgeSet (edgeSub E F)).Reachable k l ∧
                  ¬ (fromEdgeSet (edgeSub E F)).Reachable i k) (Classical.propDecidable _)
                  (edgeWeight E F * ∏ C ∈ (cs.erase Ci).erase Ck, compWeight μ C) 0 =
                if l ∈ Ck then
                  μ l * (edgeWeight E F * ∏ C ∈ (cs.erase Ci).erase Ck, compWeight μ C) else 0 := by
                intro l; by_cases hl : l ∈ Ck
                · rw [if_pos hl, if_pos ⟨hF, hij, mem_compOf.mp hl, hik⟩]
                · rw [if_neg hl, if_neg (fun h => hl (mem_compOf.mpr h.2.2.1)), mul_zero]
              rw [Finset.sum_congr rfl fun l _ => h1 l, ← Finset.sum_filter]
              have hf : Finset.univ.filter (fun l : V => l ∈ Ck) = Ck := by ext l; simp
              rw [hf, ← Finset.sum_mul]
            rw [hL_eq, heq_er, ← Finset.mul_prod_erase (cs.erase Ci) (compWeight μ) hCk_er]
            dsimp [compWeight]; ring
        · simp [hF, hij]
      · simp [hF]
    unfold rAv
    rw [hM1, hM2, hM3]
    have h22_l : r22v E μ (fun v => if v = i then 1 else 0) (fun v => if v = j then 1 else 0)
        (fun v => if v = k then 1 else 0) μ = (∑ l : V, μ l * r22Num E μ i j k l) / forestR E μ := by
      unfold r22v r22
      have hcol : ∑ a : V, ∑ b : V, ∑ c : V, ∑ l : V,
          (if a = i then (1 : ℝ) else 0) * (if b = j then 1 else 0) * (if c = k then 1 else 0) * μ l *
            (r22Num E μ a b c l / forestR E μ) =
          ∑ l : V, μ l * (r22Num E μ i j k l / forestR E μ) := by
        simp [ite_mul, one_mul, zero_mul]
      rw [hcol]; simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    have h22_r : r22v E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0)
        (fun v => if v = i then 1 else 0) (fun v => if v = j then 1 else 0) =
      r22Num E μ k k i j / forestR E μ := by
      unfold r22v r22; simp [ite_mul, one_mul, zero_mul]
    rw [h22_l, h22_r, h22_rel]; unfold r3 rM forestN; field_simp [hZ]; ring
  -- Extend from basis `(i, j, k)` to arbitrary `(p, q, s)` by trilinearity!
  have hlin :
      rAv E μ p q s μ - (r3v E μ p q s - rKv E μ s p q) =
      ∑ i : V, ∑ j : V, ∑ k : V, p i * q j * s k *
        (rAv E μ (fun v => if v = i then 1 else 0) (fun v => if v = j then 1 else 0)
          (fun v => if v = k then 1 else 0) μ -
         (r3 E μ i j k - rAv E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0)
          (fun v => if v = i then 1 else 0) (fun v => if v = j then 1 else 0))) := by
    have hM1 : rMv E μ p q * rMv E μ s μ =
        ∑ i : V, ∑ j : V, ∑ k : V, p i * q j * s k * (rM E μ i j * rMv E μ (fun v => if v = k then 1 else 0) μ) := by
      have hk (k : V) : rMv E μ (fun v => if v = k then 1 else 0) μ = ∑ l : V, rM E μ k l * μ l := by
        unfold rMv; simp [ite_mul, one_mul, zero_mul]
      simp_rw [hk]; unfold rMv; simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have h22a : r22v E μ p q s μ =
        ∑ i : V, ∑ j : V, ∑ k : V, p i * q j * s k *
          r22v E μ (fun v => if v = i then 1 else 0) (fun v => if v = j then 1 else 0)
            (fun v => if v = k then 1 else 0) μ := by
      unfold r22v; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      have hcol : ∑ a : V, ∑ b : V, ∑ c : V, ∑ l : V,
          (if a = i then (1 : ℝ) else 0) * (if b = j then 1 else 0) * (if c = k then 1 else 0) * μ l * r22 E μ a b c l =
          ∑ l : V, μ l * r22 E μ i j k l := by simp [ite_mul, one_mul, zero_mul]
      rw [hcol, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    have h22b : ∑ k : V, s k * r22v E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0) p q =
        ∑ i : V, ∑ j : V, ∑ k : V, p i * q j * s k *
          r22v E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0)
            (fun v => if v = i then 1 else 0) (fun v => if v = j then 1 else 0) := by
      have hcol1 (k : V) : r22v E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0) p q =
          ∑ i : V, ∑ j : V, p i * q j * r22 E μ k k i j := by
        unfold r22v; simp [ite_mul, one_mul, zero_mul]
      have hcol2 (k i j : V) : r22v E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0)
          (fun v => if v = i then 1 else 0) (fun v => if v = j then 1 else 0) = r22 E μ k k i j := by
        unfold r22v; simp [ite_mul, one_mul, zero_mul]
      simp_rw [hcol1, hcol2, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have hK_exp : rKv E μ s p q =
        ∑ i : V, ∑ j : V, ∑ k : V, p i * q j * s k *
          (rM E μ k k * rM E μ i j -
            r22v E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0)
              (fun v => if v = i then 1 else 0) (fun v => if v = j then 1 else 0)) := by
      unfold rKv rAv
      simp_rw [mul_sub, Finset.sum_sub_distrib, h22b]
      have hfst : ∑ k : V, s k * (rMv E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0) * rMv E μ p q) =
          ∑ i : V, ∑ j : V, ∑ k : V, p i * q j * s k * (rM E μ k k * rM E μ i j) := by
        have hk (k : V) : rMv E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0) = rM E μ k k := by
          unfold rMv; simp [ite_mul, one_mul, zero_mul]
        simp_rw [hk]; unfold rMv; simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      rw [hfst]
    unfold rAv r3v; rw [hM1, h22a, hK_exp]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hm1 : rMv E μ (fun v => if v = i then 1 else 0) (fun v => if v = j then 1 else 0) = rM E μ i j := by
      unfold rMv; simp [ite_mul, one_mul, zero_mul]
    have hm2 : rMv E μ (fun v => if v = k then 1 else 0) (fun v => if v = k then 1 else 0) = rM E μ k k := by
      unfold rMv; simp [ite_mul, one_mul, zero_mul]
    rw [hm1, hm2]; ring
  have hzero : rAv E μ p q s μ - (r3v E μ p q s - rKv E μ s p q) = 0 := by
    rw [hlin]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
      rw [hpt i j k]; ring
  linarith

end RootedBlocks

end ForestStability
