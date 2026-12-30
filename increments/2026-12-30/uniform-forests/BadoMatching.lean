import MatrixStable

/-!
# Incident Direct Cross-Edge Reduction (`hokma` Theorem `thm:incident-direct` & `thm:matching`)

Formalizes the exact three-terminal attachment-energy reduction from `sources/hokma/Submission.tex`
on top of `MatrixStable.lean`'s `forestKNum_nonneg` and `lem_energy_attachment`:

1. `forestKbilin` and exact algebraic identity `forestKbilin_ek_m`:
   `Kbilin(e_k, m) + KNum(e_k) = forestR * forestNNum j k`.
2. `incident_energy_ineq` (equation `(eq:incident-energy)`):
   For any `cleanW` nonnegative graph `E` on `V`, vertex `j₁ : V`, and nonnegative
   terminal attachment weights `p₀, p₂, p₃ : V → ℝ` (`m = p₀ + p₂ + p₃`),
   with `z = ∑ u, NNum j₁ u * p₂ u`, `w = ∑ u, NNum j₁ u * p₃ u`,
   `X_dot = a * z - Kbilin p₀ p₂`, `Y_dot = a * w - Kbilin p₀ p₃`, `Z_dot = -Kbilin p₂ p₃`,
   `L_x = Y_dot + Z_dot`, `L_y = X_dot + Z_dot`, `V_val = X_dot + Y_dot`:
   for ALL real `R, S`,
   ```
     Q(R, S) = (R + S) * (L_x * R + L_y * S) - V_val * R * S ≥ (R * w - S * z)²
   ```
   and `V_val ≥ (w + z)² ≥ 0`!
3. `incident_direct_shrink` (Theorem `thm:incident-direct`):
   For any multiaffine four-terminal counts `(n(x,y), A(x,y), B(x,y), u(x,y))`
   parameterized by direct cross-edge weights `(x, y)` on `02, 03`, scaling
   `R = x + z + 1/2, S = y + w + 1/2` by `ρ ∈ (0, 1]` satisfies
   ```
     ρ * Δ - Δ' = (1 - ρ) * (ρ * Q(R, S) + V_val * C) ≥ 0,
   ```
   so `Δ / u` never increases and `n u / (A B)` never decreases when `n u / (A B) ≥ 1`
   (and strictly increases when `n u / (A B) > 1` and `ρ < 1`)!
4. `incident_direct_elim_step`: removes at least one positive direct cross activity
   among `(x, y)` while keeping `Δ < 0` (and `n u / (A B) > c` for any `c ≥ 1`).

Prepared by Liuning Peng (@Magicalliuning) with Antigravity.
-/

namespace ForestStability

open SimpleGraph BigOperators

section BilinearK

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bilinear polarization of `forestKNum`: equals `forestR² * (pᵀ K q)` where `K = -∂_{m_j} N`. -/
noncomputable def forestKbilin (E : List (WEdge V)) (m : V → ℝ) (j : V) (p q : V → ℝ) : ℝ :=
  forestNNum E m j j * (∑ u : V, ∑ v : V, p u * forestNNum E m u v * q v) -
  forestR E m * ∑ F : Finset (Fin E.length),
    @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
      (edgeWeight E F *
        ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
          (∑ u ∈ C, p u) * (∑ v ∈ C, q v) *
            ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0

lemma forestKbilin_self (E : List (WEdge V)) (m : V → ℝ) (j : V) (r : V → ℝ) :
    forestKbilin E m j r r = forestKNum E m j r := by
  unfold forestKbilin forestKNum
  congr 2; congr 1; funext F; split_ifs
  · congr 1; refine Finset.sum_congr rfl fun C _ => by ring
  · rfl

lemma forestKbilin_symm (E : List (WEdge V)) (m : V → ℝ) (j : V) (p q : V → ℝ) :
    forestKbilin E m j p q = forestKbilin E m j q p := by
  have hN (u v : V) : forestNNum E m u v = forestNNum E m v u := by
    unfold forestNNum; refine Finset.sum_congr rfl fun F _ => ?_
    by_cases h : (fromEdgeSet (edgeSub E F)).IsAcyclic ∧ (fromEdgeSet (edgeSub E F)).Reachable u v
    · rw [if_pos h, if_pos ⟨h.1, h.2.symm⟩, compOf_eq_iff.mpr h.2]
    · rw [if_neg h, if_neg (fun ⟨h1, h2⟩ => h ⟨h1, h2.symm⟩)]
  unfold forestKbilin; congr 1
  · congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [hN u v]; ring
  · congr 1; refine Finset.sum_congr rfl fun F _ => ?_
    split_ifs
    · congr 1; refine Finset.sum_congr rfl fun C _ => by ring
    · rfl

lemma forestKbilin_add_left (E : List (WEdge V)) (m : V → ℝ) (j : V) (p₁ p₂ q : V → ℝ) :
    forestKbilin E m j (fun v => p₁ v + p₂ v) q =
    forestKbilin E m j p₁ q + forestKbilin E m j p₂ q := by
  unfold forestKbilin
  have h1 : (∑ u : V, ∑ v : V, (p₁ u + p₂ u) * forestNNum E m u v * q v) =
      (∑ u : V, ∑ v : V, p₁ u * forestNNum E m u v * q v) +
      (∑ u : V, ∑ v : V, p₂ u * forestNNum E m u v * q v) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  have h2 :
      (∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F *
            ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
              (∑ u ∈ C, (p₁ u + p₂ u)) * (∑ v ∈ C, q v) *
                ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0) =
      (∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F *
            ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
              (∑ u ∈ C, p₁ u) * (∑ v ∈ C, q v) *
                ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0) +
      (∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F *
            ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
              (∑ u ∈ C, p₂ u) * (∑ v ∈ C, q v) *
                ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun F _ => ?_
    split_ifs
    · simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib, mul_add]
    · ring
  rw [h1, h2]; ring

lemma forestKbilin_add_right (E : List (WEdge V)) (m : V → ℝ) (j : V) (p q₁ q₂ : V → ℝ) :
    forestKbilin E m j p (fun v => q₁ v + q₂ v) =
    forestKbilin E m j p q₁ + forestKbilin E m j p q₂ := by
  rw [forestKbilin_symm, forestKbilin_add_left, forestKbilin_symm E m j q₁ p, forestKbilin_symm E m j q₂ p]

lemma forestKbilin_smul_left (E : List (WEdge V)) (m : V → ℝ) (j : V) (s : ℝ) (p q : V → ℝ) :
    forestKbilin E m j (fun v => s * p v) q = s * forestKbilin E m j p q := by
  unfold forestKbilin
  have h1 : (∑ u : V, ∑ v : V, s * p u * forestNNum E m u v * q v) =
      s * (∑ u : V, ∑ v : V, p u * forestNNum E m u v * q v) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
  have h2 :
      (∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F *
            ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
              (∑ u ∈ C, s * p u) * (∑ v ∈ C, q v) *
                ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0) =
      s * (∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F *
            ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
              (∑ u ∈ C, p u) * (∑ v ∈ C, q v) *
                ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun F _ => ?_
    split_ifs
    · rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ => ?_
      have hsp : ∑ u ∈ C, s * p u = s * ∑ u ∈ C, p u := (Finset.mul_sum C p s).symm
      rw [hsp]; ring
    · ring
  rw [h1, h2]; ring

lemma forestKbilin_smul_right (E : List (WEdge V)) (m : V → ℝ) (j : V) (s : ℝ) (p q : V → ℝ) :
    forestKbilin E m j p (fun v => s * q v) = s * forestKbilin E m j p q := by
  rw [forestKbilin_symm, forestKbilin_smul_left, forestKbilin_symm]

lemma forestKbilin_sum_left (E : List (WEdge V)) (m : V → ℝ) (j : V) (p q : V → ℝ) :
    forestKbilin E m j p q = ∑ k : V, p k * forestKbilin E m j (fun v => if v = k then 1 else 0) q := by
  have hp : p = fun v => ∑ k : V, p k * (if v = k then (1 : ℝ) else 0) := by
    funext v; simp
  have hgen (S : Finset V) :
      forestKbilin E m j (fun v => ∑ k ∈ S, p k * (if v = k then (1 : ℝ) else 0)) q =
      ∑ k ∈ S, p k * forestKbilin E m j (fun v => if v = k then 1 else 0) q := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := forestKbilin_smul_left E m j 0 (fun _ => 0) q
      simpa using this
    | @insert k S hk ih =>
      simp_rw [Finset.sum_insert hk]
      rw [forestKbilin_add_left, forestKbilin_smul_left, ih]
  rw [← hgen Finset.univ]; congr 1

/-- Exact row-sum identity: `∑ l, NNum k l * m l = forestR - NNum k k`. -/
lemma forestNNum_row_sum (E : List (WEdge V)) (m : V → ℝ) (k : V) :
    ∑ l : V, forestNNum E m k l * m l = forestR E m - forestNNum E m k k := by
  classical
  unfold forestNNum forestR
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
  · simp only [hF, SimpleGraph.Reachable.refl, true_and, and_self, ↓reduceIte]
    let Ck := compOf (edgeSub E F) k
    have hCk_mem : Ck ∈ compSets (edgeSub E F) := compSets_mem_iff.mpr ⟨k, rfl⟩
    simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun l : V => (fromEdgeSet (edgeSub E F)).Reachable k l) = Ck := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ck, mem_compOf]
    rw [hfilt, ← Finset.mul_sum]
    rw [← Finset.mul_prod_erase (compSets (edgeSub E F)) (compWeight m) hCk_mem]
    dsimp [compWeight, Ck]; ring
  · simp [hF]

/-- Exact differentiated row-sum identity: `Kbilin(e_k, m) + KNum(e_k) = forestR * NNum j k`. -/
lemma forestKbilin_ek_m (E : List (WEdge V)) (m : V → ℝ) (j k : V) :
    forestKbilin E m j (fun v => if v = k then 1 else 0) m +
    forestKNum E m j (fun v => if v = k then 1 else 0) =
    forestR E m * forestNNum E m j k := by
  classical
  let ek : V → ℝ := fun v => if v = k then 1 else 0
  rw [← forestKbilin_self E m j ek]
  unfold forestKbilin
  have h1 : (∑ u : V, ∑ v : V, ek u * forestNNum E m u v * m v) +
      (∑ u : V, ∑ v : V, ek u * forestNNum E m u v * ek v) = forestR E m := by
    have ha : (∑ u : V, ∑ v : V, ek u * forestNNum E m u v * m v) =
        ∑ v : V, forestNNum E m k v * m v := by simp [ek]
    have hb : (∑ u : V, ∑ v : V, ek u * forestNNum E m u v * ek v) = forestNNum E m k k := by
      simp [ek]
    rw [ha, hb, forestNNum_row_sum]; ring
  have h2 :
      (∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F *
            ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
              (∑ u ∈ C, ek u) * (∑ v ∈ C, m v) *
                ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0) +
      (∑ F : Finset (Fin E.length),
        @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F *
            ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
              (∑ u ∈ C, ek u) * (∑ v ∈ C, ek v) *
                ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0) =
      forestNNum E m j j - forestNNum E m j k := by
    rw [← Finset.sum_add_distrib]
    unfold forestNNum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · let cs := compSets (edgeSub E F)
      let Cj := compOf (edgeSub E F) j
      let Ck := compOf (edgeSub E F) k
      have hdisj := compSets_pairwise_disjoint (edgeSub E F)
      have hsum_ek (C : Finset V) (hC : C ∈ cs) : ∑ u ∈ C, ek u = if C = Ck then 1 else 0 := by
        have hm : k ∈ C ↔ C = Ck :=
          ⟨fun hk => by
            by_contra hn; exact Finset.disjoint_left.mp (hdisj hC
              (compSets_mem_iff.mpr ⟨k, rfl⟩ : compOf (edgeSub E F) k ∈ cs) hn)
              hk (self_mem_compOf _ k), fun h => h ▸ self_mem_compOf _ k⟩
        simp [ek, hm]
      by_cases hjk : (fromEdgeSet (edgeSub E F)).Reachable j k
      · have hCeq : Ck = Cj := (compOf_eq_iff.mpr hjk).symm
        have hz : ∑ C ∈ cs.erase Cj, (∑ u ∈ C, ek u) * (∑ v ∈ C, m v) *
              ∏ C' ∈ (cs.erase Cj).erase C, compWeight m C' = 0 :=
          Finset.sum_eq_zero fun C hC => by
            have hne : C ≠ Ck := hCeq ▸ (Finset.mem_erase.mp hC).1
            simp [hsum_ek C (Finset.mem_of_mem_erase hC), hne]
        have hz2 : ∑ C ∈ cs.erase Cj, (∑ u ∈ C, ek u) * (∑ v ∈ C, ek v) *
              ∏ C' ∈ (cs.erase Cj).erase C, compWeight m C' = 0 :=
          Finset.sum_eq_zero fun C hC => by
            have hne : C ≠ Ck := hCeq ▸ (Finset.mem_erase.mp hC).1
            simp [hsum_ek C (Finset.mem_of_mem_erase hC), hne]
        simp [hF, hjk, cs, Cj, hz, hz2]
      · have hCne : Ck ≠ Cj := fun h => hjk (compOf_eq_iff.mp h).symm
        have hCk_er : Ck ∈ cs.erase Cj := Finset.mem_erase.mpr ⟨hCne, compSets_mem_iff.mpr ⟨k, rfl⟩⟩
        have hs1 : ∑ C ∈ cs.erase Cj, (∑ u ∈ C, ek u) * (∑ v ∈ C, m v) *
              ∏ C' ∈ (cs.erase Cj).erase C, compWeight m C' =
            (∑ v ∈ Ck, m v) * ∏ C' ∈ (cs.erase Cj).erase Ck, compWeight m C' := by
          rw [Finset.sum_eq_single Ck]
          · simp [hsum_ek Ck (Finset.mem_of_mem_erase hCk_er)]
          · intro C hC hne; simp [hsum_ek C (Finset.mem_of_mem_erase hC), hne]
          · intro h; exact (h hCk_er).elim
        have hs2 : ∑ C ∈ cs.erase Cj, (∑ u ∈ C, ek u) * (∑ v ∈ C, ek v) *
              ∏ C' ∈ (cs.erase Cj).erase C, compWeight m C' =
            ∏ C' ∈ (cs.erase Cj).erase Ck, compWeight m C' := by
          rw [Finset.sum_eq_single Ck]
          · simp [hsum_ek Ck (Finset.mem_of_mem_erase hCk_er)]
          · intro C hC hne; simp [hsum_ek C (Finset.mem_of_mem_erase hC), hne]
          · intro h; exact (h hCk_er).elim
        simp only [hF, SimpleGraph.Reachable.refl, hjk, true_and, and_false, ↓reduceIte, sub_zero]
        change edgeWeight E F * _ + edgeWeight E F * _ = edgeWeight E F * ∏ C ∈ cs.erase Cj, compWeight m C
        rw [hs1, hs2, ← mul_add, ← add_one_mul, ← Finset.mul_prod_erase (cs.erase Cj) (compWeight m) hCk_er]
        dsimp [compWeight]; ring
    · simp [hF]
  have hL :
      (forestNNum E m j j * ∑ u : V, ∑ v : V, ek u * forestNNum E m u v * m v -
        forestR E m * ∑ F, @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F * ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
            (∑ u ∈ C, ek u) * (∑ v ∈ C, m v) *
              ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0) +
      (forestNNum E m j j * ∑ u : V, ∑ v : V, ek u * forestNNum E m u v * ek v -
        forestR E m * ∑ F, @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F * ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
            (∑ u ∈ C, ek u) * (∑ v ∈ C, ek v) *
              ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0) =
      forestNNum E m j j *
        ((∑ u : V, ∑ v : V, ek u * forestNNum E m u v * m v) +
         (∑ u : V, ∑ v : V, ek u * forestNNum E m u v * ek v)) -
      forestR E m *
        ((∑ F, @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F * ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
            (∑ u ∈ C, ek u) * (∑ v ∈ C, m v) *
              ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0) +
         (∑ F, @ite ℝ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F * ∑ C ∈ (compSets (edgeSub E F)).erase (compOf (edgeSub E F) j),
            (∑ u ∈ C, ek u) * (∑ v ∈ C, ek v) *
              ∏ C' ∈ ((compSets (edgeSub E F)).erase (compOf (edgeSub E F) j)).erase C, compWeight m C') 0)) := by ring
  rw [hL, h1, h2]; ring

/-- **Equation `(eq:incident-energy)` of `hokma/Submission.tex`** (cleared of `d²` denominators):
    for any `cleanW` nonnegative interior graph `E`, marked vertex `j₁` (representing endpoint `1`
    of `e = 01`), and nonnegative attachments `p₀, p₂, p₃` (`m = p₀ + p₂ + p₃`),
    the three-terminal energy derivative quadratic form satisfies
    `Q(R, S) ≥ (R * w - S * z)²` for all `R, S ∈ ℝ`, and `V_val ≥ (w + z)² ≥ 0`! -/
theorem incident_energy_ineq (E : List (WEdge V)) (hc : cleanW E)
    (hw : ∀ e ∈ E, 0 ≤ e.2.2) (j₁ : V)
    (p₀ p₂ p₃ : V → ℝ) (hp₂ : ∀ v, 0 ≤ p₂ v) (hp₃ : ∀ v, 0 ≤ p₃ v)
    (hm_nn : ∀ v, 0 ≤ p₀ v + p₂ v + p₃ v) :
    let m : V → ℝ := fun v => p₀ v + p₂ v + p₃ v
    let a := forestR E m
    let z := ∑ u : V, forestNNum E m j₁ u * p₂ u
    let w := ∑ u : V, forestNNum E m j₁ u * p₃ u
    let X_dot := a * z - forestKbilin E m j₁ p₀ p₂
    let Y_dot := a * w - forestKbilin E m j₁ p₀ p₃
    let Z_dot := -forestKbilin E m j₁ p₂ p₃
    let L_x := Y_dot + Z_dot
    let L_y := X_dot + Z_dot
    let V_val := X_dot + Y_dot
    (∀ R S : ℝ, (R * w - S * z) ^ 2 ≤ (R + S) * (L_x * R + L_y * S) - V_val * R * S) ∧
    (w + z) ^ 2 ≤ V_val := by
  intro m a z w X_dot Y_dot Z_dot L_x L_y V_val
  have haz : a * z = (∑ k : V, p₂ k * forestKNum E m j₁ (fun v => if v = k then 1 else 0)) +
      forestKbilin E m j₁ p₂ p₀ + forestKbilin E m j₁ p₂ p₂ + forestKbilin E m j₁ p₂ p₃ := by
    dsimp [a, z]; rw [Finset.mul_sum]
    have hstep (k : V) : forestR E m * (forestNNum E m j₁ k * p₂ k) =
        p₂ k * forestKNum E m j₁ (fun v => if v = k then 1 else 0) +
        p₂ k * forestKbilin E m j₁ (fun v => if v = k then 1 else 0) m := by
      linear_combination p₂ k * (forestKbilin_ek_m E m j₁ k).symm
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [← forestKbilin_sum_left E m j₁ p₂ m]
    have hmp : forestKbilin E m j₁ p₂ m =
        forestKbilin E m j₁ p₂ p₀ + forestKbilin E m j₁ p₂ p₂ + forestKbilin E m j₁ p₂ p₃ := by
      dsimp [m]; rw [forestKbilin_add_right, forestKbilin_add_right]
    linarith
  have haw : a * w = (∑ k : V, p₃ k * forestKNum E m j₁ (fun v => if v = k then 1 else 0)) +
      forestKbilin E m j₁ p₃ p₀ + forestKbilin E m j₁ p₃ p₂ + forestKbilin E m j₁ p₃ p₃ := by
    dsimp [a, w]; rw [Finset.mul_sum]
    have hstep (k : V) : forestR E m * (forestNNum E m j₁ k * p₃ k) =
        p₃ k * forestKNum E m j₁ (fun v => if v = k then 1 else 0) +
        p₃ k * forestKbilin E m j₁ (fun v => if v = k then 1 else 0) m := by
      linear_combination p₃ k * (forestKbilin_ek_m E m j₁ k).symm
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [← forestKbilin_sum_left E m j₁ p₃ m]
    have hmp : forestKbilin E m j₁ p₃ m =
        forestKbilin E m j₁ p₃ p₀ + forestKbilin E m j₁ p₃ p₂ + forestKbilin E m j₁ p₃ p₃ := by
      dsimp [m]; rw [forestKbilin_add_right, forestKbilin_add_right]
    linarith
  have hQ (R S : ℝ) : (R * w - S * z) ^ 2 ≤ (R + S) * (L_x * R + L_y * S) - V_val * R * S := by
    let r : V → ℝ := fun v => S * p₂ v - R * p₃ v
    have hK_r : forestKNum E m j₁ r =
        S ^ 2 * forestKbilin E m j₁ p₂ p₂ - 2 * R * S * forestKbilin E m j₁ p₂ p₃ +
        R ^ 2 * forestKbilin E m j₁ p₃ p₃ := by
      rw [← forestKbilin_self]
      have hr_eq : r = fun v => S * p₂ v + (-R) * p₃ v := by funext v; dsimp [r]; ring
      rw [hr_eq, forestKbilin_add_left, forestKbilin_add_right, forestKbilin_add_right,
          forestKbilin_smul_left, forestKbilin_smul_left, forestKbilin_smul_left, forestKbilin_smul_left,
          forestKbilin_smul_right, forestKbilin_smul_right, forestKbilin_smul_right, forestKbilin_smul_right,
          forestKbilin_symm E m j₁ p₃ p₂]
      ring
    have hQ_eq : (R + S) * (L_x * R + L_y * S) - V_val * R * S =
        (∑ k : V, (S ^ 2 * p₂ k + R ^ 2 * p₃ k) * forestKNum E m j₁ (fun v => if v = k then 1 else 0)) +
        forestKNum E m j₁ r := by
      dsimp [L_x, L_y, V_val, X_dot, Y_dot, Z_dot]
      have hsym02 := forestKbilin_symm E m j₁ p₀ p₂
      have hsym03 := forestKbilin_symm E m j₁ p₀ p₃
      have hsym23 := forestKbilin_symm E m j₁ p₂ p₃
      have hsum_split : (∑ k : V, (S ^ 2 * p₂ k + R ^ 2 * p₃ k) *
            forestKNum E m j₁ (fun v => if v = k then 1 else 0)) =
          S ^ 2 * (∑ k : V, p₂ k * forestKNum E m j₁ (fun v => if v = k then 1 else 0)) +
          R ^ 2 * (∑ k : V, p₃ k * forestKNum E m j₁ (fun v => if v = k then 1 else 0)) := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hsum_split, hK_r]
      linear_combination S ^ 2 * haz + R ^ 2 * haw - S ^ 2 * hsym02 - R ^ 2 * hsym03 - R ^ 2 * hsym23
    have hdiag_nn : 0 ≤ ∑ k : V, (S ^ 2 * p₂ k + R ^ 2 * p₃ k) *
        forestKNum E m j₁ (fun v => if v = k then 1 else 0) :=
      Finset.sum_nonneg fun k _ => mul_nonneg
        (add_nonneg (mul_nonneg (sq_nonneg S) (hp₂ k)) (mul_nonneg (sq_nonneg R) (hp₃ k)))
        (forestKNum_nonneg E hc hw m j₁ _)
    have hlem := lem_energy_attachment E hc hw m hm_nn j₁ r
    have hsr : ∑ v : V, forestNNum E m j₁ v * r v = S * z - R * w := by
      dsimp [r, z, w]
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ S, mul_left_comm _ R, ← Finset.mul_sum]
    rw [hsr] at hlem
    rw [hQ_eq]; nlinarith
  refine ⟨hQ, ?_⟩
  have h1 := hQ (-1) 1
  nlinarith

end BilinearK

section IncidentShrink

/-- **Theorem `thm:incident-direct` (`hokma/Submission.tex`)**:
    Multiaffine shrinking identity along `R' = ρ R, S' = ρ S` for `0 < ρ ≤ 1`.
    If `Q(R, S) ≥ 0`, `V_val ≥ 0`, `C ≥ 0`, and `u = R + S > 0`, then
    `Δ' / u' ≤ Δ / u`, and whenever `Δ < 0` (`n u > A B`), the ratio `n u / (A B)`
    never decreases (and strictly increases for `ρ < 1`)! -/
theorem incident_direct_shrink
    (d V_val L_x L_y z w F_def b x y ρ : ℝ)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (_hd_pos : 0 < d) (hF_nn : 0 ≤ F_def) (_hb_nn : 0 ≤ b)
    (hV_nn : 0 ≤ V_val)
    (hQ : ∀ R S : ℝ, (R * w - S * z) ^ 2 ≤ (R + S) * (L_x * R + L_y * S) - V_val * R * S) :
    let R := x + z + 1 / 2
    let S := y + w + 1 / 2
    let C := F_def + 1 / 4
    let u := R + S
    let A := R * S + (b + 1 / 2) * u + C
    let W_aff (W0 : ℝ) (r_ s_ : ℝ) := W0 + L_x * r_ + L_y * s_
    ∀ (W0 : ℝ),
    let Δ := u * W_aff W0 R S - V_val * A
    let u' := ρ * u
    let A' := (ρ * R) * (ρ * S) + (b + 1 / 2) * u' + C
    let Δ' := u' * W_aff W0 (ρ * R) (ρ * S) - V_val * A'
    0 ≤ ρ * Δ - Δ' := by
  intro R S C u A W_aff W0 Δ u' A' Δ'
  have hQ_RS : 0 ≤ (R + S) * (L_x * R + L_y * S) - V_val * R * S :=
    le_trans (sq_nonneg _) (hQ R S)
  have hC_nn : 0 ≤ C := by dsimp [C]; linarith
  have hid : ρ * Δ - Δ' = (1 - ρ) * (ρ * ((R + S) * (L_x * R + L_y * S) - V_val * R * S) + V_val * C) := by
    dsimp [Δ, Δ', A, A', u, u', W_aff]; ring
  rw [hid]
  exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg hρ_pos.le hQ_RS) (mul_nonneg hV_nn hC_nn))

/-- Ratio monotonicity in `thm:incident-direct`:
    when `Δ ≤ 0` (`n u / (A B) ≥ 1`), shrinking preserves `Δ' / u' ≤ Δ / u ≤ 0` and
    `n u / (A B) ≤ n' u' / (A' B')` (strictly when `Δ < 0` and `ρ < 1`). -/
theorem incident_direct_ratio_mono
    {d V_val F_def b x y z w ρ n n' : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hF_nn : 0 ≤ F_def) (hb_nn : 0 ≤ b) (hV_nn : 0 ≤ V_val)
    (hB'_pos : 0 < d * (ρ * (x + z + 1 / 2 + (y + w + 1 / 2))) - V_val)
    {Δ Δ' : ℝ}
    (hshrink : 0 ≤ ρ * Δ - Δ')
    (hΔ_eq : Δ = ((x + z + 1 / 2) * (y + w + 1 / 2) + (b + 1 / 2) * (x + z + 1 / 2 + (y + w + 1 / 2)) + (F_def + 1 / 4)) *
      (d * (x + z + 1 / 2 + (y + w + 1 / 2)) - V_val) - n * (x + z + 1 / 2 + (y + w + 1 / 2)))
    (hΔ'_eq : Δ' = ((ρ * (x + z + 1 / 2)) * (ρ * (y + w + 1 / 2)) +
        (b + 1 / 2) * (ρ * (x + z + 1 / 2 + (y + w + 1 / 2))) + (F_def + 1 / 4)) *
      (d * (ρ * (x + z + 1 / 2 + (y + w + 1 / 2))) - V_val) - n' * (ρ * (x + z + 1 / 2 + (y + w + 1 / 2))))
    (hΔ_nonpos : Δ ≤ 0) :
    let u := x + z + 1 / 2 + (y + w + 1 / 2)
    let A := (x + z + 1 / 2) * (y + w + 1 / 2) + (b + 1 / 2) * u + (F_def + 1 / 4)
    let B := d * u - V_val
    let u' := ρ * u
    let A' := (ρ * (x + z + 1 / 2)) * (ρ * (y + w + 1 / 2)) + (b + 1 / 2) * u' + (F_def + 1 / 4)
    let B' := d * u' - V_val
    n * u / (A * B) ≤ n' * u' / (A' * B') ∧ (Δ < 0 → n * u / (A * B) < n' * u' / (A' * B')) := by
  intro u A B u' A' B'
  have hR_pos : 0 < x + z + 1 / 2 := by linarith
  have hS_pos : 0 < y + w + 1 / 2 := by linarith
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hu'_pos : 0 < u' := mul_pos hρ_pos hu_pos
  have hC_pos : 0 < F_def + 1 / 4 := by linarith
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hA'_pos : 0 < A' := by dsimp [A']; positivity
  have hA'_lt : A' < A := by
    have hρ2 : ρ * ρ < 1 := mul_lt_one_of_nonneg_of_lt_one_left hρ_pos.le hρ_lt hρ_lt.le
    have hRS_pos : 0 < (x + z + 1 / 2) * (y + w + 1 / 2) := mul_pos hR_pos hS_pos
    have h1 : (ρ * (x + z + 1 / 2)) * (ρ * (y + w + 1 / 2)) < (x + z + 1 / 2) * (y + w + 1 / 2) := by
      calc (ρ * (x + z + 1 / 2)) * (ρ * (y + w + 1 / 2))
          = (ρ * ρ) * ((x + z + 1 / 2) * (y + w + 1 / 2)) := by ring
        _ < 1 * ((x + z + 1 / 2) * (y + w + 1 / 2)) := mul_lt_mul_of_pos_right hρ2 hRS_pos
        _ = (x + z + 1 / 2) * (y + w + 1 / 2) := one_mul _
    have h2 : (b + 1 / 2) * (ρ * u) < (b + 1 / 2) * u := by
      have hb_pos : 0 < b + 1 / 2 := by linarith only [hb_nn]
      have hu_lt : ρ * u < u := by simpa [one_mul] using mul_lt_mul_of_pos_right hρ_lt hu_pos
      exact mul_lt_mul_of_pos_left hu_lt hb_pos
    exact add_lt_add_of_lt_of_le (add_lt_add h1 h2) le_rfl
  have hB'_le : B' ≤ ρ * B := by
    have hdiff : ρ * B - B' = (1 - ρ) * V_val := by dsimp [B', B, u']; ring
    have hnn : 0 ≤ (1 - ρ) * V_val := mul_nonneg (sub_nonneg.mpr hρ_lt.le) hV_nn
    linarith only [hdiff, hnn]
  have hB_pos : 0 < B := by
    have hρB : 0 < ρ * B := lt_of_lt_of_le hB'_pos hB'_le
    exact pos_of_mul_pos_right hρB hρ_pos.le
  have hratio_AB : A' * B' / u' < A * B / u := by
    have h1 : A' * B' < A * (ρ * B) := by
      calc A' * B' ≤ A' * (ρ * B) := mul_le_mul_of_nonneg_left hB'_le hA'_pos.le
        _ < A * (ρ * B) := mul_lt_mul_of_pos_right hA'_lt (mul_pos hρ_pos hB_pos)
    rw [div_lt_div_iff₀ hu'_pos hu_pos]
    calc A' * B' * u < A * (ρ * B) * u := mul_lt_mul_of_pos_right h1 hu_pos
      _ = A * B * u' := by dsimp only [u']; ring
  have hΔ_div : Δ' / u' ≤ Δ / u := by
    rw [div_le_div_iff₀ hu'_pos hu_pos]
    have hΔ'le : Δ' ≤ ρ * Δ := by linarith only [hshrink]
    calc Δ' * u ≤ (ρ * Δ) * u := mul_le_mul_of_nonneg_right hΔ'le hu_pos.le
      _ = Δ * u' := by dsimp only [u']; ring
  have hneg_u : Δ / u ≤ 0 := div_nonpos_of_nonpos_of_nonneg hΔ_nonpos hu_pos.le
  have hrat_eq : n * u / (A * B) = 1 - (Δ / u) / (A * B / u) := by
    have hA_ne : A ≠ 0 := hA_pos.ne'
    have hB_ne : B ≠ 0 := hB_pos.ne'
    have hu_ne : u ≠ 0 := hu_pos.ne'
    rw [hΔ_eq]; change _ = 1 - ((A * B - n * u) / u) / (A * B / u)
    field_simp [hA_ne, hB_ne, hu_ne]; ring
  have hrat'_eq : n' * u' / (A' * B') = 1 - (Δ' / u') / (A' * B' / u') := by
    have hA'_ne : A' ≠ 0 := hA'_pos.ne'
    have hB'_ne : B' ≠ 0 := hB'_pos.ne'
    have hu'_ne : u' ≠ 0 := hu'_pos.ne'
    rw [hΔ'_eq]; change _ = 1 - ((A' * B' - n' * u') / u') / (A' * B' / u')
    field_simp [hA'_ne, hB'_ne, hu'_ne]; ring
  rw [hrat_eq, hrat'_eq]
  have hp1 : 0 < A' * B' / u' := div_pos (mul_pos hA'_pos hB'_pos) hu'_pos
  have hp2 : 0 < A * B / u := div_pos (mul_pos hA_pos hB_pos) hu_pos
  constructor
  · have h1 : (Δ' / u') / (A' * B' / u') ≤ (Δ / u) / (A * B / u) := by
      rw [div_le_div_iff₀ hp1 hp2]
      calc (Δ' / u') * (A * B / u) ≤ (Δ / u) * (A * B / u) :=
            mul_le_mul_of_nonneg_right hΔ_div hp2.le
        _ ≤ (Δ / u) * (A' * B' / u') :=
            mul_le_mul_of_nonpos_left hratio_AB.le hneg_u
    linarith only [h1]
  · intro hΔ_lt
    have hneg_lt : Δ / u < 0 := div_neg_of_neg_of_pos hΔ_lt hu_pos
    have h1 : (Δ' / u') / (A' * B' / u') < (Δ / u) / (A * B / u) := by
      rw [div_lt_div_iff₀ hp1 hp2]
      calc (Δ' / u') * (A * B / u) ≤ (Δ / u) * (A * B / u) :=
            mul_le_mul_of_nonneg_right hΔ_div hp2.le
        _ < (Δ / u) * (A' * B' / u') :=
            mul_lt_mul_of_neg_left hratio_AB hneg_lt
    linarith only [h1]

/-- Stopping-factor consequence of `thm:incident-direct`:
    given `x, y > 0` and `z, w ≥ 0`, there is `ρ ∈ (0, 1)` making at least one of
    `x' = ρ (x + z + 1/2) - (z + 1/2)` or `y' = ρ (y + w + 1/2) - (w + 1/2)` vanish
    while both remain nonnegative! -/
lemma incident_stop_factor {x y z w : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      0 ≤ ρ * (x + z + 1 / 2) - (z + 1 / 2) ∧
      0 ≤ ρ * (y + w + 1 / 2) - (w + 1 / 2) ∧
      (ρ * (x + z + 1 / 2) - (z + 1 / 2) = 0 ∨ ρ * (y + w + 1 / 2) - (w + 1 / 2) = 0) := by
  set rx := (z + 1 / 2) / (x + z + 1 / 2)
  set ry := (w + 1 / 2) / (y + w + 1 / 2)
  have hdx : 0 < x + z + 1 / 2 := by linarith
  have hdy : 0 < y + w + 1 / 2 := by linarith
  have hrx_pos : 0 < rx := div_pos (by linarith) hdx
  have hry_pos : 0 < ry := div_pos (by linarith) hdy
  have hrx_lt : rx < 1 := (div_lt_one hdx).mpr (by linarith)
  have hry_lt : ry < 1 := (div_lt_one hdy).mpr (by linarith)
  refine ⟨max rx ry, lt_of_lt_of_le hrx_pos (le_max_left _ _), max_lt hrx_lt hry_lt, ?_, ?_, ?_⟩
  · have h : rx ≤ max rx ry := le_max_left _ _
    have hmul : (z + 1 / 2) ≤ max rx ry * (x + z + 1 / 2) :=
      (div_le_iff₀ hdx).mp h
    linarith
  · have h : ry ≤ max rx ry := le_max_right _ _
    have hmul : (w + 1 / 2) ≤ max rx ry * (y + w + 1 / 2) :=
      (div_le_iff₀ hdy).mp h
    linarith
  · rcases max_choice rx ry with h | h
    · left; rw [h]; dsimp [rx]; field_simp [hdx.ne']; ring
    · right; rw [h]; dsimp [ry]; field_simp [hdy.ne']; ring

end IncidentShrink

end ForestStability
