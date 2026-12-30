import ForestTheorem

/-!
# Spanning-forest partition stability and the universal 3-terminal inequality

Completes the full real-stability proof:
- `eval_forestMPoly`: `bondAll E (shiftAll univ.toList (rootedList E))` evaluates
  to the weighted spanning-forest partition polynomial
  `∑_{F forest} (∏_{e ∈ F} w_e) · ∏_{C ∈ cc(F)} (1 + ∑_{v ∈ C} z_v)`.
- `isStable_forestMPoly`: real stability for all simple weighted graphs with
  nonnegative weights.
- `threeTerminal_ineq`: homogeneous 3-terminal forest discriminant inequality
  `g^2 + (A * L + l₁ * l₂) * g ≤ d * A * l₁ * l₂` for all nonnegative weights,
  where `L = l₁ + l₂` and `g = d * T - A * L - l₁ * l₂`.
- `threeTerminal_linear`: immediate corollary `L * g ≤ d * l₁ * l₂` (i.e. `U_x ≥ 0`).

Prepared by Liuning Peng (@Magicalliuning) with Antigravity.
-/

namespace ForestStability

open SimpleGraph

section ForestMain
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Subset-list of edges indexed by `T : Finset (Fin E.length)`. -/
def sublistE (E : List (WEdge V)) (T : Finset (Fin E.length)) : List (WEdge V) :=
  ((List.finRange E.length).filter (· ∈ T)).map E.get

/-- Valid derivative sequence on a pairwise-disjoint block family `cs`:
    each edge hits two distinct remaining blocks and removes both. -/
def validDeriv (cs : Finset (Finset V)) : List (WEdge V) → Prop
  | [] => True
  | e :: L => ∃ Cu ∈ cs, ∃ Cv ∈ cs, e.1 ∈ Cu ∧ e.2.1 ∈ Cv ∧ Cu ≠ Cv ∧
      validDeriv ((cs.erase Cu).erase Cv) L

/-- Blocks of `cs` containing an endpoint of some edge in `L`. -/
noncomputable def touchedBlocks (cs : Finset (Finset V)) (L : List (WEdge V)) : Finset (Finset V) := by
  classical
  exact cs.filter fun C => ∃ e ∈ L, e.1 ∈ C ∨ e.2.1 ∈ C

lemma pderivEdges_compMPoly (c : Finset V → ℝ) (cs : Finset (Finset V))
    (hdisj : (cs : Set (Finset V)).Pairwise Disjoint) (L : List (WEdge V)) :
    (validDeriv cs L → pderivEdges L (compMPoly c cs) = compMPoly c (cs \ touchedBlocks cs L)) ∧
    (¬ validDeriv cs L → pderivEdges L (compMPoly c cs) = 0) := by
  classical
  induction L generalizing cs with
  | nil =>
    have ht : touchedBlocks cs [] = ∅ := by ext C; simp [touchedBlocks]
    simp [validDeriv, pderivEdges, ht]
  | cons e L ih =>
    have hswap (P : MPoly V) : pderivEdges (e :: L) P = pderivEdges L (pderiv e.1 (pderiv e.2.1 P)) := by
      have hp_comm (a : V) (M : List (WEdge V)) (Q : MPoly V) :
          pderiv a (pderivEdges M Q) = pderivEdges M (pderiv a Q) := by
        induction M with
        | nil => rfl
        | cons e' M ihM =>
          simp only [pderivEdges, List.foldr_cons]
          change pderiv a (pderiv e'.1 (pderiv e'.2.1 (pderivEdges M Q))) =
            pderiv e'.1 (pderiv e'.2.1 (pderivEdges M (pderiv a Q)))
          rw [pderiv_comm a e'.1, pderiv_comm a e'.2.1, ihM]
      simp only [pderivEdges, List.foldr_cons]
      change pderiv e.1 (pderiv e.2.1 (pderivEdges L P)) = _
      rw [hp_comm e.2.1 L P, hp_comm e.1 L (pderiv e.2.1 P)]
      rfl
    rw [hswap]
    have hmem_uniq {w : V} {C₁ C₂ : Finset V} (h1 : C₁ ∈ cs) (h2 : C₂ ∈ cs)
        (w1 : w ∈ C₁) (w2 : w ∈ C₂) : C₁ = C₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj h1 h2 hne) w1 w2
    by_cases he : ∃ Cu ∈ cs, ∃ Cv ∈ cs, e.1 ∈ Cu ∧ e.2.1 ∈ Cv
    · obtain ⟨Cu, hCu, Cv, hCv, hu, hv⟩ := he
      rw [pderiv_edge_compMPoly c hdisj hCu hCv hu hv]
      by_cases hsame : Cu = Cv
      · rw [if_pos hsame, pderivEdges_zero]
        refine ⟨fun hv' => ?_, fun _ => rfl⟩
        obtain ⟨Cu', hCu', Cv', hCv', hu', hv'', hne', _⟩ := hv'
        have e1 : Cu' = Cu := hmem_uniq hCu' hCu hu' hu
        have e2 : Cv' = Cv := hmem_uniq hCv' hCv hv'' hv
        exact (hne' (e1.trans (hsame.trans e2.symm))).elim
      · rw [if_neg hsame]
        let cs' := (cs.erase Cu).erase Cv
        have hdisj' : (cs' : Set (Finset V)).Pairwise Disjoint :=
          hdisj.mono (fun C hC => by
            simp only [cs', Finset.mem_coe, Finset.mem_erase] at hC ⊢
            exact hC.2.2)
        have hv_iff : validDeriv cs (e :: L) ↔ validDeriv cs' L := by
          constructor
          · rintro ⟨Cu', hCu', Cv', hCv', hu', hv', _, hrest⟩
            have e1 : Cu' = Cu := hmem_uniq hCu' hCu hu' hu
            have e2 : Cv' = Cv := hmem_uniq hCv' hCv hv' hv
            subst e1; subst e2; exact hrest
          · intro hrest
            exact ⟨Cu, hCu, Cv, hCv, hu, hv, hsame, hrest⟩
        have hsdiff : cs' \ touchedBlocks cs' L = cs \ touchedBlocks cs (e :: L) := by
          ext C
          simp only [cs', touchedBlocks, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter,
            List.mem_cons]
          constructor
          · rintro ⟨⟨hneCv, hneCu, hCcs⟩, hnot⟩
            refine ⟨hCcs, ?_⟩
            rintro ⟨_, e', rfl | heL, h1 | h2⟩
            · exact hneCu (hmem_uniq hCcs hCu h1 hu)
            · exact hneCv (hmem_uniq hCcs hCv h2 hv)
            · exact hnot ⟨⟨hneCv, hneCu, hCcs⟩, e', heL, Or.inl h1⟩
            · exact hnot ⟨⟨hneCv, hneCu, hCcs⟩, e', heL, Or.inr h2⟩
          · rintro ⟨hCcs, hnot⟩
            have hneCu : C ≠ Cu := fun eq => hnot ⟨hCcs, e, Or.inl rfl, Or.inl (eq ▸ hu)⟩
            have hneCv : C ≠ Cv := fun eq => hnot ⟨hCcs, e, Or.inl rfl, Or.inr (eq ▸ hv)⟩
            refine ⟨⟨hneCv, hneCu, hCcs⟩, ?_⟩
            rintro ⟨_, e', heL, hh⟩
            exact hnot ⟨hCcs, e', Or.inr heL, hh⟩
        rw [hv_iff, ← hsdiff]
        exact ih cs' hdisj'
    · have hzero : pderiv e.1 (pderiv e.2.1 (compMPoly c cs)) = 0 := by
        funext S
        simp only [pderiv, Pi.zero_apply]
        by_cases h1 : e.1 ∈ S
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : e.2.1 ∈ insert e.1 S
          · simp [h2]
          · simp only [h2, ↓reduceIte]
            unfold compMPoly
            rw [if_neg]
            intro ⟨_, hsub⟩
            have hm1 := Finset.mem_biUnion.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            have hm2 := Finset.mem_biUnion.mp (hsub (Finset.mem_insert_self _ _))
            obtain ⟨Cu, hCu, hu⟩ := hm1
            obtain ⟨Cv, hCv, hv⟩ := hm2
            exact he ⟨Cu, hCu, Cv, hCv, hu, hv⟩
      rw [hzero, pderivEdges_zero]
      refine ⟨fun hv' => ?_, fun _ => rfl⟩
      obtain ⟨Cu, hCu, Cv, hCv, hu, hv, _, _⟩ := hv'
      exact (he ⟨Cu, hCu, Cv, hCv, hu, hv⟩).elim

/-- The weighted spanning-forest partition polynomial of a simple weighted edge list `E`. -/
noncomputable def forestMPoly (E : List (WEdge V)) : MPoly V :=
  bondAll E (shiftAll Finset.univ.toList (rootedList E))

lemma isStable_forestMPoly (E : List (WEdge V)) (hc : cleanW E) (hw : ∀ e ∈ E, 0 ≤ e.2.2) :
    IsStable (forestMPoly E) :=
  (isStable_rootedList E).shiftAll Finset.univ.toList |>.bondAll E (fun e he => ⟨hw e he, hc.1 e he⟩)

/-- For `cleanW E`, distinct indices map to distinct unordered pairs. -/
lemma cleanW_inj (E : List (WEdge V)) (hc : cleanW E) {i j : Fin E.length}
    (h : s((E.get i).1, (E.get i).2.1) = s((E.get j).1, (E.get j).2.1)) : i = j := by
  have hnd := hc.2
  rw [List.nodup_iff_injective_getElem] at hnd
  have hi : i.val < (E.map fun e => s(e.1, e.2.1)).length := by simp [i.isLt]
  have hj : j.val < (E.map fun e => s(e.1, e.2.1)).length := by simp [j.isLt]
  have := hnd (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) (by simpa [List.get_eq_getElem] using h)
  exact Fin.ext (by simpa using congrArg Fin.val this)

lemma cleanW_edgeSub_finset (E : List (WEdge V)) (hc : cleanW E) (F : Finset (Fin E.length)) :
    let eEmb : Fin E.length ↪ Sym2 V :=
      ⟨fun i => s((E.get i).1, (E.get i).2.1), fun _ _ h => cleanW_inj E hc h⟩
    ((F.map eEmb : Finset (Sym2 V)) : Set (Sym2 V)) = edgeSub E F := by
  ext e
  simp [edgeSub]

lemma cleanW_isForestIdx_iff (E : List (WEdge V)) (hc : cleanW E) (F : Finset (Fin E.length)) :
    isForestIdx E F ↔ (fromEdgeSet (edgeSub E F)).IsAcyclic := by
  constructor
  · exact fun h => h.2.2
  · intro hac
    exact ⟨fun i _ => hc.1 (E.get i) (List.get_mem E i),
      fun _ _ _ _ h => cleanW_inj E hc h, hac⟩

/-- Unshifted component sum equals `shiftAll univ (rootedList E)`. -/
lemma shiftAll_rootedList_eq (E : List (WEdge V)) (hc : cleanW E) :
    shiftAll Finset.univ.toList (rootedList E) = fun S =>
      ∑ F : Finset (Fin E.length),
        @ite _ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F * compMPoly (fun C => (C.card : ℝ)) (compSets (edgeSub E F)) S)
          0 := by
  classical
  apply mpoly_eq_of_eval_eq
  intro z
  rw [eval_shiftAll, eval_rootedList_eq_idxSum]
  have hcnt (v : V) : (Finset.univ.toList.count v : ℂ) = 1 := by
    have : Finset.univ.toList.count v = 1 :=
      List.count_eq_one_of_mem (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ v))
    simp [this]
  have hsum_eval :
      eval (fun S => ∑ F : Finset (Fin E.length),
        if (fromEdgeSet (edgeSub E F)).IsAcyclic then
          edgeWeight E F * compMPoly (fun C => (C.card : ℝ)) (compSets (edgeSub E F)) S
        else 0) z =
      ∑ F : Finset (Fin E.length),
        if (fromEdgeSet (edgeSub E F)).IsAcyclic then
          (edgeWeight E F : ℂ) * eval (compMPoly (fun C => (C.card : ℝ)) (compSets (edgeSub E F))) z
        else 0 := by
    unfold eval
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases hf : (fromEdgeSet (edgeSub E F)).IsAcyclic
    · simp only [hf, ↓reduceIte, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
    · simp [hf]
  rw [hsum_eval]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [cleanW_isForestIdx_iff E hc F]
  by_cases hf : (fromEdgeSet (edgeSub E F)).IsAcyclic
  · rw [if_pos hf, if_pos hf, eval_compMPoly _ (compSets_pairwise_disjoint _)]
    congr 1
    refine Finset.prod_congr rfl fun C _ => ?_
    simp [hcnt, Finset.sum_add_distrib, add_comm]
  · simp [hf]

private lemma validDeriv_avoiding {cs : Finset (Finset V)} {L : List (WEdge V)} {U : Finset V}
    (hvd : validDeriv cs L) (hdisj : ∀ C ∈ cs, Disjoint C U) :
    ∀ e ∈ L, e.1 ∉ U ∧ e.2.1 ∉ U := by
  induction L generalizing cs with
  | nil => intro e he; simp at he
  | cons e' L ih =>
    obtain ⟨C1, hC1, C2, hC2, h1, h2, _, hrest⟩ := hvd
    intro e he
    rcases List.mem_cons.mp he with rfl | heL
    · exact ⟨Finset.disjoint_left.mp (hdisj C1 hC1) h1,
             Finset.disjoint_left.mp (hdisj C2 hC2) h2⟩
    · exact ih hrest (fun C hC => hdisj C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC))) e heL

private lemma validDeriv_erase_of_avoiding {cs : Finset (Finset V)} {L : List (WEdge V)}
    {U : Finset (Finset V)} (hdisj : (cs : Set (Finset V)).Pairwise Disjoint)
    (hvd : validDeriv cs L) (hav : ∀ e ∈ L, ∀ C ∈ U, e.1 ∉ C ∧ e.2.1 ∉ C) :
    validDeriv (cs \ U) L := by
  induction L generalizing cs with
  | nil => trivial
  | cons e L ih =>
    obtain ⟨C1, hC1, C2, hC2, h1, h2, hne, hrest⟩ := hvd
    have hC1n : C1 ∉ U := fun h => (hav e (List.mem_cons_self ..) C1 h).1 h1
    have hC2n : C2 ∉ U := fun h => (hav e (List.mem_cons_self ..) C2 h).2 h2
    have hdisj' : (((cs.erase C1).erase C2) : Set (Finset V)).Pairwise Disjoint :=
      hdisj.mono fun C hC => by
        simp only [Finset.mem_coe, Finset.mem_erase] at hC ⊢
        exact hC.2.2
    have hrest' := ih hdisj' hrest (fun e' he' => hav e' (List.mem_cons_of_mem _ he'))
    have heq : ((cs \ U).erase C1).erase C2 = ((cs.erase C1).erase C2) \ U := by
      ext C; simp only [Finset.mem_erase, Finset.mem_sdiff]; tauto
    exact ⟨C1, Finset.mem_sdiff.mpr ⟨hC1, hC1n⟩,
           C2, Finset.mem_sdiff.mpr ⟨hC2, hC2n⟩,
           h1, h2, hne, heq ▸ hrest'⟩

private lemma compOf_union_avoiding {A B : Set (Sym2 V)} {U : Finset V} {x : V}
    (hU : U = compOf A x) (hav : ∀ e ∈ B, ∀ p ∈ e, p ∉ U) :
    (∀ y ∈ U, compOf (A ∪ B) y = U) := by
  have hno_cross : ∀ p q, (fromEdgeSet (A ∪ B)).Adj p q → (p ∈ U ↔ q ∈ U) := by
    intro p q hpq
    obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj _).mp hpq
    rcases hmem with hA | hB
    · have hadjA : (fromEdgeSet A).Adj p q := (fromEdgeSet_adj _).mpr ⟨hA, hne⟩
      subst hU
      simp only [mem_compOf]
      exact ⟨fun hr => hr.trans hadjA.reachable, fun hr => hr.trans hadjA.reachable.symm⟩
    · constructor
      · intro hp; exact (hav s(p, q) hB p (Sym2.mem_mk_left _ _) hp).elim
      · intro hq; exact (hav s(p, q) hB q (Sym2.mem_mk_right _ _) hq).elim
  have hreach_stay : ∀ p q, (fromEdgeSet (A ∪ B)).Reachable p q → (p ∈ U ↔ q ∈ U) := by
    intro p q ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hno_cross _ _ hadj).trans ih
  intro y hy
  ext q
  rw [mem_compOf]
  constructor
  · intro hr; exact (hreach_stay y q hr).mp hy
  · intro hq
    have h1 : (fromEdgeSet A).Reachable x y := mem_compOf.mp (hU ▸ hy)
    have h2 : (fromEdgeSet A).Reachable x q := mem_compOf.mp (hU ▸ hq)
    exact (h1.symm.trans h2).mono (fromEdgeSet_mono Set.subset_union_left)

private lemma edgeSub_union (E : List (WEdge V)) (A B : Finset (Fin E.length)) :
    edgeSub E (A ∪ B) = edgeSub E A ∪ edgeSub E B := by
  ext e; simp only [edgeSub, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_union]
  constructor
  · rintro ⟨i, hi | hi, rfl⟩; exact Or.inl ⟨i, hi, rfl⟩; exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩); exact ⟨i, Or.inl hi, rfl⟩; exact ⟨i, Or.inr hi, rfl⟩

/-- Exact equality between untouched blocks of `F'` and components of `F' ∪ T` containing no edge of `T`. -/
lemma untouched_compSets_eq (E : List (WEdge V)) (hc : cleanW E)
    (F' T : Finset (Fin E.length)) :
    compSets (edgeSub E F') \ touchedBlocks (compSets (edgeSub E F')) (sublistE E T) =
    (compSets (edgeSub E (F' ∪ T))).filter
      (fun C => (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅) := by
  classical
  ext C
  simp only [Finset.mem_sdiff, touchedBlocks, Finset.mem_filter, sublistE, List.mem_map,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨hC, hnot⟩
    obtain ⟨x, rfl⟩ := compSets_mem_iff.mp hC
    have hav : ∀ e ∈ edgeSub E T, ∀ p ∈ e, p ∉ compOf (edgeSub E F') x := by
      rintro e ⟨i, hi, rfl⟩ p hp hpC
      apply hnot
      refine ⟨hC, E.get i, ⟨i, hi, rfl⟩, ?_⟩
      rcases Sym2.mem_iff.mp hp with rfl | rfl
      · exact Or.inl hpC
      · exact Or.inr hpC
    have heq : compOf (edgeSub E (F' ∪ T)) x = compOf (edgeSub E F') x := by
      rw [edgeSub_union]
      exact compOf_union_avoiding rfl hav x (self_mem_compOf _ _)
    refine ⟨compSets_mem_iff.mpr ⟨x, heq⟩, Finset.eq_empty_of_forall_notMem fun i hi => ?_⟩
    obtain ⟨hiT, hall⟩ := Finset.mem_filter.mp hi
    exact hav s((E.get i).1, (E.get i).2.1) ⟨i, hiT, rfl⟩ _ (Sym2.mem_mk_left _ _)
      (hall _ (Sym2.mem_mk_left _ _))
  · rintro ⟨hC, hemp⟩
    obtain ⟨x, rfl⟩ := compSets_mem_iff.mp hC
    have hno_end (i : Fin E.length) (hi : i ∈ T) :
        (E.get i).1 ∉ compOf (edgeSub E (F' ∪ T)) x ∧
        (E.get i).2.1 ∉ compOf (edgeSub E (F' ∪ T)) x := by
      have hadj : (fromEdgeSet (edgeSub E (F' ∪ T))).Adj (E.get i).1 (E.get i).2.1 :=
        (fromEdgeSet_adj _).mpr ⟨⟨i, Finset.mem_union_right _ hi, rfl⟩,
          hc.1 (E.get i) (List.get_mem E i)⟩
      have hbad (hmem : (E.get i).1 ∈ compOf (edgeSub E (F' ∪ T)) x ∨
                        (E.get i).2.1 ∈ compOf (edgeSub E (F' ∪ T)) x) : False := by
        have h12 : (E.get i).1 ∈ compOf (edgeSub E (F' ∪ T)) x ∧
                   (E.get i).2.1 ∈ compOf (edgeSub E (F' ∪ T)) x := by
          rcases hmem with h1 | h2
          · exact ⟨h1, mem_compOf.mpr ((mem_compOf.mp h1).trans hadj.reachable)⟩
          · exact ⟨mem_compOf.mpr ((mem_compOf.mp h2).trans hadj.reachable.symm), h2⟩
        have hmem_f : i ∈ T.filter (fun j => ∀ y ∈ s((E.get j).1, (E.get j).2.1), y ∈ compOf (edgeSub E (F' ∪ T)) x) := by
          refine Finset.mem_filter.mpr ⟨hi, fun y hy => ?_⟩
          rcases Sym2.mem_iff.mp hy with rfl | rfl
          · exact h12.1
          · exact h12.2
        rw [hemp] at hmem_f
        exact Finset.notMem_empty _ hmem_f
      exact ⟨fun h => hbad (Or.inl h), fun h => hbad (Or.inr h)⟩
    have hcomp_eq : compOf (edgeSub E F') x = compOf (edgeSub E (F' ∪ T)) x := by
      ext y
      simp only [mem_compOf]
      constructor
      · intro hr; exact hr.mono (fromEdgeSet_mono (by rw [edgeSub_union]; exact Set.subset_union_left))
      · intro ⟨w⟩
        have hwalk : ∀ {a b : V} (q : (fromEdgeSet (edgeSub E (F' ∪ T))).Walk a b),
            a ∈ compOf (edgeSub E (F' ∪ T)) x → (fromEdgeSet (edgeSub E F')).Reachable a b := by
          intro a b q ha
          induction q with
          | nil => exact .rfl
          | @cons a₁ a₂ _ hadj _ ih =>
            obtain ⟨⟨i, hi, heq⟩, hne⟩ := (fromEdgeSet_adj _).mp hadj
            have h2 : a₂ ∈ compOf (edgeSub E (F' ∪ T)) x :=
              mem_compOf.mpr ((mem_compOf.mp ha).trans hadj.reachable)
            rcases Finset.mem_union.mp hi with hiF | hiT
            · have hmemF : s(a₁, a₂) ∈ edgeSub E F' := ⟨i, hiF, heq⟩
              exact (Adj.reachable ((fromEdgeSet_adj _).mpr ⟨hmemF, hne⟩)).trans (ih h2)
            · have ha_end : (E.get i).1 = a₁ ∨ (E.get i).2.1 = a₁ := by
                have hm : a₁ ∈ s((E.get i).1, (E.get i).2.1) := by
                  rw [heq]; exact Sym2.mem_mk_left _ _
                rcases Sym2.mem_iff.mp hm with h1 | h2
                · exact Or.inl h1.symm
                · exact Or.inr h2.symm
              rcases ha_end with rfl | rfl
              · exact ((hno_end i hiT).1 ha).elim
              · exact ((hno_end i hiT).2 ha).elim
        exact hwalk w (self_mem_compOf _ _)
    refine ⟨compSets_mem_iff.mpr ⟨x, hcomp_eq⟩, ?_⟩
    rintro ⟨_, e, ⟨i, hiT, rfl⟩, h1 | h2⟩
    · exact (hno_end i hiT).1 h1
    · exact (hno_end i hiT).2 h2

/-- Structural characterization of `validDeriv` on the connected components of a forest `F'`. -/
lemma validDeriv_sublist_iff (E : List (WEdge V)) (hc : cleanW E)
    (F' T : Finset (Fin E.length)) (hac' : (fromEdgeSet (edgeSub E F')).IsAcyclic) :
    validDeriv (compSets (edgeSub E F')) (sublistE E T) ↔
      Disjoint F' T ∧
      (fromEdgeSet (edgeSub E (F' ∪ T))).IsAcyclic ∧
      (∀ C ∈ compSets (edgeSub E (F' ∪ T)),
        (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1) := by
  classical
  have hlist : ∀ (M : List (Fin E.length)), M.Nodup →
      let Tm := M.toFinset
      validDeriv (compSets (edgeSub E F')) (M.map E.get) ↔
        Disjoint F' Tm ∧
        (fromEdgeSet (edgeSub E (F' ∪ Tm))).IsAcyclic ∧
        (∀ C ∈ compSets (edgeSub E (F' ∪ Tm)),
          (Tm.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1) := by
    intro M
    induction M with
    | nil => intro _; simp [validDeriv, hac']
    | cons j M ih =>
      intro hnd
      obtain ⟨hjM, hndM⟩ := List.nodup_cons.mp hnd
      set Tm := M.toFinset
      set Tjm := (j :: M).toFinset
      set u := (E.get j).1
      set v := (E.get j).2.1
      have huv : u ≠ v := hc.1 (E.get j) (List.get_mem E j)
      let cs' := compSets (edgeSub E F')
      let Cu := compOf (edgeSub E F') u
      let Cv := compOf (edgeSub E F') v
      have hCu : Cu ∈ cs' := compSets_mem_iff.mpr ⟨u, rfl⟩
      have hCv : Cv ∈ cs' := compSets_mem_iff.mpr ⟨v, rfl⟩
      have hu : u ∈ Cu := self_mem_compOf _ _
      have hv : v ∈ Cv := self_mem_compOf _ _
      have hmem_uniq {w : V} {C₁ C₂ : Finset V} (h1 : C₁ ∈ cs') (h2 : C₂ ∈ cs')
          (w1 : w ∈ C₁) (w2 : w ∈ C₂) : C₁ = C₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (compSets_pairwise_disjoint _ h1 h2 hne) w1 w2
      have hTjm_eq : Tjm = insert j Tm := by ext i; simp [Tjm, Tm]
      have hins_edge : edgeSub E (F' ∪ Tjm) = insert s(u, v) (edgeSub E (F' ∪ Tm)) := by
        ext e; simp only [edgeSub, Set.mem_ofPred_eq, Set.mem_insert_iff, hTjm_eq,
          Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨i, hi | (rfl | hi), rfl⟩
          · exact Or.inr ⟨i, Or.inl hi, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨i, Or.inr hi, rfl⟩
        · rintro (rfl | ⟨i, hi | hi, rfl⟩)
          · exact ⟨j, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨i, Or.inl hi, rfl⟩
          · exact ⟨i, Or.inr (Or.inr hi), rfl⟩
      have hvalid_cons :
          validDeriv cs' (E.get j :: M.map E.get) ↔
            Cu ≠ Cv ∧ validDeriv ((cs'.erase Cu).erase Cv) (M.map E.get) := by
        constructor
        · rintro ⟨C1, hC1, C2, hC2, hu1, hv2, hne, hrest⟩
          have e1 : C1 = Cu := hmem_uniq hC1 hCu hu1 hu
          have e2 : C2 = Cv := hmem_uniq hC2 hCv hv2 hv
          subst e1; subst e2; exact ⟨hne, hrest⟩
        · rintro ⟨hne, hrest⟩
          exact ⟨Cu, hCu, Cv, hCv, hu, hv, hne, hrest⟩
      have hmono_vd : ∀ (cs1 cs2 : Finset (Finset V)) (L0 : List (WEdge V)),
          cs1 ⊆ cs2 → validDeriv cs1 L0 → validDeriv cs2 L0 := by
        intro cs1 cs2 L0
        induction L0 generalizing cs1 cs2 with
        | nil => intro _ _; trivial
        | cons e' L' ihL =>
          intro hsub ⟨C1, hC1, C2, hC2, h1, h2, hne, hr⟩
          refine ⟨C1, hsub hC1, C2, hsub hC2, h1, h2, hne, ihL _ _ ?_ hr⟩
          intro C hC; simp only [Finset.mem_erase] at hC ⊢
          exact ⟨hC.1, hC.2.1, hsub hC.2.2⟩
      have hsub_erase : (cs'.erase Cu).erase Cv ⊆ cs' := fun C hC =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC)
      have hdj_uv : ∀ C0 ∈ (cs'.erase Cu).erase Cv, Disjoint C0 (Cu ∪ Cv) := fun C0 hC0 => by
        have ⟨hneCv, hC0'⟩ := Finset.mem_erase.mp hC0
        have ⟨hneCu, hC0cs⟩ := Finset.mem_erase.mp hC0'
        exact Finset.disjoint_union_right.mpr
          ⟨compSets_pairwise_disjoint _ hC0cs hCu hneCu,
           compSets_pairwise_disjoint _ hC0cs hCv hneCv⟩
      constructor
      · intro hvd
        obtain ⟨hneCuCv, hvM⟩ := hvalid_cons.mp hvd
        obtain ⟨hdM, hacM, hcardM⟩ := (ih hndM).mp (hmono_vd _ _ _ hsub_erase hvM)
        have havoid : ∀ k ∈ Tm, (E.get k).1 ∉ Cu ∪ Cv ∧ (E.get k).2.1 ∉ Cu ∪ Cv := fun k hk =>
          validDeriv_avoiding hvM hdj_uv (E.get k) (List.mem_map.mpr ⟨k, List.mem_toFinset.mp hk, rfl⟩)
        have hav_B (U : Finset V) (hU : U ⊆ Cu ∪ Cv) :
            ∀ e ∈ edgeSub E Tm, ∀ p ∈ e, p ∉ U := by
          rintro e ⟨k, hk, rfl⟩ p hp hpU
          rcases Sym2.mem_iff.mp hp with rfl | rfl
          · exact (havoid k hk).1 (hU hpU)
          · exact (havoid k hk).2 (hU hpU)
        have hCu_eq : compOf (edgeSub E (F' ∪ Tm)) u = Cu := by
          rw [edgeSub_union]; exact compOf_union_avoiding rfl (hav_B Cu Finset.subset_union_left) u hu
        have hCv_eq : compOf (edgeSub E (F' ∪ Tm)) v = Cv := by
          rw [edgeSub_union]; exact compOf_union_avoiding rfl (hav_B Cv Finset.subset_union_right) v hv
        have hsep_Tm : ¬ (fromEdgeSet (edgeSub E (F' ∪ Tm))).Reachable u v := fun hr =>
          hneCuCv (by rw [← hCu_eq, ← hCv_eq]; exact compOf_eq_iff.mpr hr)
        have hj_not_F' : j ∉ F' := fun hjF =>
          hsep_Tm (Adj.reachable ((fromEdgeSet_adj _).mpr ⟨⟨j, Finset.mem_union_left _ hjF, rfl⟩, huv⟩))
        refine ⟨by rw [hTjm_eq, Finset.disjoint_insert_right]; exact ⟨hj_not_F', hdM⟩, ?_, ?_⟩
        · rw [hins_edge]
          have heq_sup : fromEdgeSet (insert s(u, v) (edgeSub E (F' ∪ Tm))) =
              fromEdgeSet (edgeSub E (F' ∪ Tm)) ⊔ SimpleGraph.edge u v := by
            rw [show insert s(u, v) (edgeSub E (F' ∪ Tm)) = edgeSub E (F' ∪ Tm) ∪ {s(u, v)}
              by ext x; simp [or_comm], fromEdgeSet_union]
            rfl
          rw [heq_sup, isAcyclic_sup_fromEdgeSet_iff]
          exact ⟨hacM, fun hr => (hsep_Tm hr).elim⟩
        · intro C hC
          rw [hins_edge, compSets_insert_disjoint _ huv hsep_Tm, hCu_eq, hCv_eq] at hC
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · have hfilt : (Tjm.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ Cu ∪ Cv) = {j} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_singleton, hTjm_eq, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hiM, hall⟩
                · rfl
                · exact ((havoid i hiM).1 (hall _ (Sym2.mem_mk_left _ _))).elim
              · rintro rfl; refine ⟨Or.inl rfl, fun x hx => ?_⟩
                rcases Sym2.mem_iff.mp hx with rfl | rfl
                · exact Finset.mem_union_left _ hu
                · exact Finset.mem_union_right _ hv
            rw [hfilt]; simp
          · have ⟨_, hC''⟩ := Finset.mem_erase.mp hC'
            have ⟨hneCu, hCTm⟩ := Finset.mem_erase.mp hC''
            have hj_not : ¬ (∀ x ∈ s(u, v), x ∈ C) := fun hall =>
              hneCu (by rw [← hCu_eq]; exact (compSets_eq_of_mem hCTm (hall u (Sym2.mem_mk_left _ _))).symm)
            have hfilt : (Tjm.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) =
                (Tm.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) := by
              ext i; simp only [Finset.mem_filter, hTjm_eq, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hiM, hall⟩; exact (hj_not hall).elim; exact ⟨hiM, hall⟩
              · rintro ⟨hiM, hall⟩; exact ⟨Or.inr hiM, hall⟩
            rw [hfilt]; exact hcardM C hCTm
      · rintro ⟨hd_all, hac_all, hcard_all⟩
        have hdM : Disjoint F' Tm := hd_all.mono_right (by intro i hi; simp [hTjm_eq, hi])
        have hsub_e : edgeSub E (F' ∪ Tm) ⊆ edgeSub E (F' ∪ Tjm) := by
          rintro e ⟨i, hi, rfl⟩
          refine ⟨i, ?_, rfl⟩
          rw [hTjm_eq]
          rcases Finset.mem_union.mp hi with h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h)
        have hacM : (fromEdgeSet (edgeSub E (F' ∪ Tm))).IsAcyclic :=
          hac_all.anti (fromEdgeSet_mono hsub_e)
        have hj_not_FTm : j ∉ F' ∪ Tm := by
          intro hj
          rcases Finset.mem_union.mp hj with hF | hM
          · exact Finset.disjoint_left.mp hd_all hF (by simp [hTjm_eq])
          · exact hjM (List.mem_toFinset.mp hM)
        have hnot_uv : s(u, v) ∉ edgeSub E (F' ∪ Tm) := by
          rintro ⟨i, hi, heq⟩
          exact hj_not_FTm (cleanW_inj E hc heq ▸ hi)
        have hsep_Tm : ¬ (fromEdgeSet (edgeSub E (F' ∪ Tm))).Reachable u v := by
          intro hr
          have heq_sup : fromEdgeSet (edgeSub E (F' ∪ Tjm)) =
              fromEdgeSet (edgeSub E (F' ∪ Tm)) ⊔ SimpleGraph.edge u v := by
            rw [hins_edge, show insert s(u, v) (edgeSub E (F' ∪ Tm)) = edgeSub E (F' ∪ Tm) ∪ {s(u, v)}
              by ext x; simp [or_comm], fromEdgeSet_union]
            rfl
          have hac' := heq_sup ▸ hac_all
          rw [isAcyclic_sup_fromEdgeSet_iff] at hac'
          rcases hac'.2 hr with h | hadj
          · exact huv h
          · exact hnot_uv ((fromEdgeSet_adj _).mp hadj).1
        have hneCuCv : Cu ≠ Cv := fun eq =>
          hsep_Tm ((compOf_eq_iff.mp eq).mono (fromEdgeSet_mono (by
            rw [edgeSub_union]; exact Set.subset_union_left)))
        let Cu' := compOf (edgeSub E (F' ∪ Tm)) u
        let Cv' := compOf (edgeSub E (F' ∪ Tm)) v
        have hCu_sub : Cu ⊆ Cu' := fun x hx =>
          mem_compOf.mpr ((mem_compOf.mp hx).mono (fromEdgeSet_mono (by
            rw [edgeSub_union]; exact Set.subset_union_left)))
        have hCv_sub : Cv ⊆ Cv' := fun x hx =>
          mem_compOf.mpr ((mem_compOf.mp hx).mono (fromEdgeSet_mono (by
            rw [edgeSub_union]; exact Set.subset_union_left)))
        have hcs_all : compSets (edgeSub E (F' ∪ Tjm)) =
            insert (Cu' ∪ Cv') (((compSets (edgeSub E (F' ∪ Tm))).erase Cu').erase Cv') := by
          rw [hins_edge, compSets_insert_disjoint _ huv hsep_Tm]
        have hCuv_mem : Cu' ∪ Cv' ∈ compSets (edgeSub E (F' ∪ Tjm)) := by
          rw [hcs_all]; exact Finset.mem_insert_self _ _
        have hcomp_u_eq : compOf (edgeSub E (F' ∪ Tjm)) u = Cu' ∪ Cv' := by
          have hu_in : u ∈ Cu' ∪ Cv' := Finset.mem_union_left _ (self_mem_compOf _ _)
          exact compSets_eq_of_mem hCuv_mem hu_in
        have hno_M_hit : ∀ k ∈ Tm, (E.get k).1 ∉ Cu' ∪ Cv' ∧ (E.get k).2.1 ∉ Cu' ∪ Cv' := by
          intro k hk
          have hk_adj : (fromEdgeSet (edgeSub E (F' ∪ Tjm))).Adj (E.get k).1 (E.get k).2.1 :=
            (fromEdgeSet_adj _).mpr ⟨⟨k, Finset.mem_union_right _ (by simp [hTjm_eq, hk]), rfl⟩,
              hc.1 (E.get k) (List.get_mem E k)⟩
          have hboth (hm : (E.get k).1 ∈ Cu' ∪ Cv' ∨ (E.get k).2.1 ∈ Cu' ∪ Cv') : False := by
            have hmem12 : (E.get k).1 ∈ Cu' ∪ Cv' ∧ (E.get k).2.1 ∈ Cu' ∪ Cv' := by
              rcases hm with h1 | h2
              · refine ⟨h1, ?_⟩
                rw [← hcomp_u_eq, mem_compOf] at h1 ⊢
                exact h1.trans hk_adj.reachable
              · refine ⟨?_, h2⟩
                rw [← hcomp_u_eq, mem_compOf] at h2 ⊢
                exact h2.trans hk_adj.reachable.symm
            have hkj : k ≠ j := fun eq => hjM (eq ▸ List.mem_toFinset.mp hk)
            have hj_in : j ∈ Tjm.filter (fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ Cu' ∪ Cv') := by
              refine Finset.mem_filter.mpr ⟨by simp [hTjm_eq], fun x hx => ?_⟩
              rcases Sym2.mem_iff.mp hx with rfl | rfl
              · exact Finset.mem_union_left _ (self_mem_compOf _ _)
              · exact Finset.mem_union_right _ (self_mem_compOf _ _)
            have hk_in : k ∈ Tjm.filter (fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ Cu' ∪ Cv') := by
              refine Finset.mem_filter.mpr ⟨by simp [hTjm_eq, hk], fun x hx => ?_⟩
              rcases Sym2.mem_iff.mp hx with rfl | rfl
              · exact hmem12.1
              · exact hmem12.2
            have h2le : 2 ≤ (Tjm.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ Cu' ∪ Cv').card :=
              Finset.one_lt_card.mpr ⟨k, hk_in, j, hj_in, hkj⟩
            linarith [hcard_all _ hCuv_mem]
          exact ⟨fun h1 => hboth (Or.inl h1), fun h2 => hboth (Or.inr h2)⟩
        have hcardM : ∀ C ∈ compSets (edgeSub E (F' ∪ Tm)),
            (Tm.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1 := by
          intro C hC
          by_cases h1 : C = Cu'
          · have : (Tm.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅ := by
              refine Finset.eq_empty_of_forall_notMem fun k hk => ?_
              obtain ⟨hkM, hall⟩ := Finset.mem_filter.mp hk
              exact (hno_M_hit k hkM).1 (Finset.mem_union_left _ (h1 ▸ hall _ (Sym2.mem_mk_left _ _)))
            rw [this, Finset.card_empty]; exact Nat.zero_le _
          by_cases h2 : C = Cv'
          · have : (Tm.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅ := by
              refine Finset.eq_empty_of_forall_notMem fun k hk => ?_
              obtain ⟨hkM, hall⟩ := Finset.mem_filter.mp hk
              exact (hno_M_hit k hkM).1 (Finset.mem_union_right _ (h2 ▸ hall _ (Sym2.mem_mk_left _ _)))
            rw [this, Finset.card_empty]; exact Nat.zero_le _
          have hC_all : C ∈ compSets (edgeSub E (F' ∪ Tjm)) := by
            rw [hcs_all]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hC⟩⟩)
          have hsub_f : (Tm.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) ⊆
              (Tjm.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) :=
            Finset.filter_subset_filter _ (by intro i hi; simp [hTjm_eq, hi])
          exact (Finset.card_le_card hsub_f).trans (hcard_all C hC_all)
        have hvM_full : validDeriv cs' (M.map E.get) := (ih hndM).mpr ⟨hdM, hacM, hcardM⟩
        have hvM : validDeriv ((cs'.erase Cu).erase Cv) (M.map E.get) := by
          have heq_cs : (cs'.erase Cu).erase Cv = cs' \ ({Cu, Cv} : Finset (Finset V)) := by
            ext C; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
              Finset.mem_singleton, not_or]; tauto
          rw [heq_cs]
          refine validDeriv_erase_of_avoiding (compSets_pairwise_disjoint _) hvM_full ?_
          intro e he C hC
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
          have ⟨hn1, hn2⟩ := hno_M_hit k (List.mem_toFinset.mpr hk)
          rcases Finset.mem_insert.mp hC with rfl | hCv'
          · exact ⟨fun h => hn1 (Finset.mem_union_left _ (hCu_sub h)),
                   fun h => hn2 (Finset.mem_union_left _ (hCu_sub h))⟩
          · rw [Finset.mem_singleton.mp hCv']
            exact ⟨fun h => hn1 (Finset.mem_union_right _ (hCv_sub h)),
                   fun h => hn2 (Finset.mem_union_right _ (hCv_sub h))⟩
        exact hvalid_cons.mpr ⟨hneCuCv, hvM⟩
  have hM := hlist ((List.finRange E.length).filter (· ∈ T))
    ((List.nodup_finRange E.length).filter _)
  have hTm : ((List.finRange E.length).filter (· ∈ T)).toFinset = T := by
    ext i; simp [List.mem_filter, List.mem_finRange]
  rw [show sublistE E T = ((List.finRange E.length).filter (· ∈ T)).map E.get from rfl]
  simpa only [hTm] using hM

private lemma pderivEdges_sum {ι : Type*} (s : Finset ι) (L : List (WEdge V)) (f : ι → MPoly V) :
    pderivEdges L (fun S => ∑ i ∈ s, f i S) = fun S => ∑ i ∈ s, pderivEdges L (f i) S := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [pderivEdges, List.foldr_cons]
    change pderiv e.1 (pderiv e.2.1 (pderivEdges L _)) = _
    rw [ih, pderiv_sum, pderiv_sum]
    rfl

private lemma pderivEdges_smul (a : ℝ) (L : List (WEdge V)) (P : MPoly V) :
    pderivEdges L (fun S => a * P S) = fun S => a * pderivEdges L P S := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [pderivEdges, List.foldr_cons]
    change pderiv e.1 (pderiv e.2.1 (pderivEdges L _)) = _
    rw [ih, pderiv_smul, pderiv_smul]
    rfl

private lemma comp_sum_factor {α : Type*} [DecidableEq α]
    (S : Finset (Finset V)) (EC : Finset V → Finset α)
    (a : Finset V → ℂ)
    (hdisj : (S : Set (Finset V)).Pairwise fun C₁ C₂ => Disjoint (EC C₁) (EC C₂)) :
    ∑ T ∈ (S.biUnion EC).powerset,
      (if ∀ C ∈ S, (T ∩ EC C).card ≤ 1 then
        (-1 : ℂ) ^ T.card * ∏ C ∈ S, if T ∩ EC C = ∅ then a C else 1
      else 0) =
    ∏ C ∈ S, (a C - ((EC C).card : ℂ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert C S hCS ih =>
    have hdisjS : (S : Set (Finset V)).Pairwise fun C₁ C₂ => Disjoint (EC C₁) (EC C₂) :=
      hdisj.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hdjC : Disjoint (EC C) (S.biUnion EC) := by
      rw [Finset.disjoint_biUnion_right]
      intro C' hC'
      have hne : C ≠ C' := fun eq => hCS (eq ▸ hC')
      exact hdisj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hC') hne
    have hsingle :
        ∑ T₁ ∈ (EC C).powerset,
          (if T₁.card ≤ 1 then (-1 : ℂ) ^ T₁.card * (if T₁ = ∅ then a C else 1) else 0) =
        a C - ((EC C).card : ℂ) := by
      have hsub_eq :
          (EC C).powerset.filter (fun T₁ => T₁.card ≤ 1) =
          insert ∅ ((EC C).map ⟨fun x => {x}, Finset.singleton_injective⟩) := by
        ext T₁
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hsub, hle⟩
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
          · exact Or.inl (Finset.card_eq_zero.mp h0)
          · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
            exact Or.inr ⟨x, hsub (Finset.mem_singleton_self x), rfl⟩
        · rintro (rfl | ⟨x, hx, rfl⟩)
          · exact ⟨Finset.empty_subset _, by simp⟩
          · exact ⟨Finset.singleton_subset_iff.mpr hx, by simp⟩
      have h0_not : (∅ : Finset α) ∉ (EC C).map ⟨fun x => {x}, Finset.singleton_injective⟩ := by
        simp [Finset.singleton_ne_empty]
      rw [← Finset.sum_filter, hsub_eq, Finset.sum_insert h0_not]
      simp [Finset.sum_map, Finset.singleton_ne_empty, sub_eq_add_neg]
    rw [Finset.biUnion_insert, Finset.prod_insert hCS, ← hsingle, ← ih hdisjS, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun T _ => (T ∩ EC C, T ∩ S.biUnion EC)) ?_ ?_ ?_ ?_
    · intro T hT
      have hsub := Finset.mem_powerset.mp hT
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    · intro T₁ h₁ T₂ h₂ heq
      obtain ⟨e1, e2⟩ := Prod.mk.inj heq
      have hsplit (T : Finset α) (hsub : T ⊆ EC C ∪ S.biUnion EC) :
          T = (T ∩ EC C) ∪ (T ∩ S.biUnion EC) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx; exact (Finset.mem_union.mp (hsub hx)).imp (⟨hx, ·⟩) (⟨hx, ·⟩)
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      rw [hsplit T₁ (Finset.mem_powerset.mp h₁), hsplit T₂ (Finset.mem_powerset.mp h₂), e1, e2]
    · rintro ⟨T₁, T₂⟩ hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      have hs1 := Finset.mem_powerset.mp h1
      have hs2 := Finset.mem_powerset.mp h2
      refine ⟨T₁ ∪ T₂, Finset.mem_powerset.mpr (Finset.union_subset_union hs1 hs2), ?_⟩
      ext x
      · simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxC⟩; exact hx1; exact (Finset.disjoint_left.mp hdjC hxC (hs2 hx2)).elim
        · intro hx1; exact ⟨Or.inl hx1, hs1 hx1⟩
      · simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxS⟩; exact (Finset.disjoint_left.mp hdjC (hs1 hx1) hxS).elim; exact hx2
        · intro hx2; exact ⟨Or.inr hx2, hs2 hx2⟩
    · intro T hT
      have hsub := Finset.mem_powerset.mp hT
      set T₁ := T ∩ EC C
      set T₂ := T ∩ S.biUnion EC
      have hdjT : Disjoint T₁ T₂ := hdjC.mono Finset.inter_subset_right Finset.inter_subset_right
      have hTun : T = T₁ ∪ T₂ := by
        ext x; simp only [T₁, T₂, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx; exact (Finset.mem_union.mp (hsub hx)).imp (⟨hx, ·⟩) (⟨hx, ·⟩)
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hcardT : T.card = T₁.card + T₂.card := by
        rw [hTun, Finset.card_union_of_disjoint hdjT]
      have hT2_inter (C' : Finset V) (hC' : C' ∈ S) : T ∩ EC C' = T₂ ∩ EC C' := by
        ext x; simp only [T₂, Finset.mem_inter]
        constructor
        · rintro ⟨hx, hx'⟩; exact ⟨⟨hx, Finset.mem_biUnion.mpr ⟨C', hC', hx'⟩⟩, hx'⟩
        · rintro ⟨⟨hx, _⟩, hx'⟩; exact ⟨hx, hx'⟩
      have hiff_le :
          (∀ C' ∈ insert C S, (T ∩ EC C').card ≤ 1) ↔
          (T₁.card ≤ 1 ∧ ∀ C' ∈ S, (T₂ ∩ EC C').card ≤ 1) := by
        constructor
        · intro h
          refine ⟨h C (Finset.mem_insert_self _ _), fun C' hC' => ?_⟩
          rw [← hT2_inter C' hC']; exact h C' (Finset.mem_insert_of_mem hC')
        · rintro ⟨h1, h2⟩ C' hC'
          rcases Finset.mem_insert.mp hC' with rfl | hC'S
          · exact h1
          · rw [hT2_inter C' hC'S]; exact h2 C' hC'S
      by_cases hcond : T₁.card ≤ 1 ∧ ∀ C' ∈ S, (T₂ ∩ EC C').card ≤ 1
      · rw [if_pos (hiff_le.mpr hcond), if_pos hcond.1, if_pos hcond.2, hcardT, pow_add,
          Finset.prod_insert hCS]
        have hprod_eq :
            ∏ C' ∈ S, (if T ∩ EC C' = ∅ then a C' else 1) =
            ∏ C' ∈ S, (if T₂ ∩ EC C' = ∅ then a C' else 1) :=
          Finset.prod_congr rfl fun C' hC' => by rw [hT2_inter C' hC']
        rw [hprod_eq]; ring
      · rw [if_neg (fun h => hcond (hiff_le.mp h))]
        by_cases h1 : T₁.card ≤ 1
        · rw [if_pos h1, if_neg (fun h2 => hcond ⟨h1, h2⟩), mul_zero]
        · rw [if_neg h1, zero_mul]

/-- Exact spanning-forest partition polynomial formula for `forestMPoly E`. -/
theorem eval_forestMPoly (E : List (WEdge V)) (hc : cleanW E) (z : V → ℂ) :
    eval (forestMPoly E) z =
      ∑ F : Finset (Fin E.length),
        @ite _ ((fromEdgeSet (edgeSub E F)).IsAcyclic) (Classical.propDecidable _)
          ((edgeWeight E F : ℂ) * ∏ C ∈ compSets (edgeSub E F), (1 + ∑ v ∈ C, z v))
          0 := by
  classical
  unfold forestMPoly
  rw [bondAll_eq_sum, shiftAll_rootedList_eq E hc]
  -- Evaluate the outer sum over `T` and inner sum over `F'`
  have hstep1 :
      eval (fun S => ∑ T : Finset (Fin E.length),
        (-1 : ℝ) ^ T.card * (∏ i ∈ T, (E.get i).2.2) *
          pderivEdges (sublistE E T) (fun S' =>
            ∑ F' : Finset (Fin E.length),
              if (fromEdgeSet (edgeSub E F')).IsAcyclic then
                edgeWeight E F' * compMPoly (fun C => (C.card : ℝ)) (compSets (edgeSub E F')) S'
              else 0) S) z =
      ∑ T : Finset (Fin E.length), ∑ F' : Finset (Fin E.length),
        if (fromEdgeSet (edgeSub E F')).IsAcyclic ∧
            Disjoint F' T ∧
            (fromEdgeSet (edgeSub E (F' ∪ T))).IsAcyclic ∧
            (∀ C ∈ compSets (edgeSub E (F' ∪ T)),
              (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1) then
          (-1 : ℂ) ^ T.card * (edgeWeight E (F' ∪ T) : ℂ) *
            ∏ C ∈ compSets (edgeSub E (F' ∪ T)),
              if (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅ then
                (C.card : ℂ) + ∑ v ∈ C, z v
              else 1
        else 0 := by
    unfold eval
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [pderivEdges_sum]
    simp_rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F' _ => ?_
    by_cases hF' : (fromEdgeSet (edgeSub E F')).IsAcyclic
    · rw [show (fun S' => @ite ℝ ((fromEdgeSet (edgeSub E F')).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F' * compMPoly (fun C => (C.card : ℝ)) (compSets (edgeSub E F')) S') 0) =
          (fun S' => edgeWeight E F' * compMPoly (fun C => (C.card : ℝ)) (compSets (edgeSub E F')) S')
        from by funext S'; exact if_pos hF']
      have hsm := pderivEdges_smul (edgeWeight E F') (sublistE E T)
        (compMPoly (fun C => (C.card : ℝ)) (compSets (edgeSub E F')))
      have hsm' := congrFun hsm
      simp_rw [hsm']
      have hpd := pderivEdges_compMPoly (fun C => (C.card : ℝ)) (compSets (edgeSub E F'))
        (compSets_pairwise_disjoint _) (sublistE E T)
      have hv_iff := validDeriv_sublist_iff E hc F' T hF'
      by_cases hvd : validDeriv (compSets (edgeSub E F')) (sublistE E T)
      · obtain ⟨hd, hacFT, hcard⟩ := hv_iff.mp hvd
        rw [hpd.1 hvd, if_pos ⟨hF', hd, hacFT, hcard⟩]
        have hdisj_sub :
            (((compSets (edgeSub E F') \ touchedBlocks (compSets (edgeSub E F')) (sublistE E T)) :
              Finset (Finset V)) : Set (Finset V)).Pairwise Disjoint :=
          (compSets_pairwise_disjoint _).mono fun C hC => (Finset.mem_sdiff.mp (Finset.mem_coe.mp hC)).1
        simp_rw [Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
        rw [show (∑ i : Finset V, ((compMPoly (fun C => (C.card : ℝ))
              (compSets (edgeSub E F') \ touchedBlocks (compSets (edgeSub E F')) (sublistE E T)) i : ℝ) : ℂ) *
              ∏ v ∈ i, z v) =
            eval (compMPoly (fun C => (C.card : ℝ))
              (compSets (edgeSub E F') \ touchedBlocks (compSets (edgeSub E F')) (sublistE E T))) z
          from rfl,
          eval_compMPoly _ hdisj_sub, untouched_compSets_eq E hc F' T]
        have hwt : edgeWeight E (F' ∪ T) = edgeWeight E F' * edgeWeight E T := by
          unfold edgeWeight; exact Finset.prod_union hd
        have hwt_t : (∏ i ∈ T, (E.get i).2.2) = edgeWeight E T := rfl
        rw [hwt_t, hwt]
        have hpf :
            ∏ C ∈ (compSets (edgeSub E (F' ∪ T))).filter
              (fun C => (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅),
              ((C.card : ℂ) + ∑ v ∈ C, z v) =
            ∏ C ∈ compSets (edgeSub E (F' ∪ T)),
              if (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅ then
                (C.card : ℂ) + ∑ v ∈ C, z v
              else 1 := by
          rw [Finset.prod_filter]
        push_cast; rw [hpf]; ring
      · rw [hpd.2 hvd, if_neg (fun h => hvd (hv_iff.mpr h.2))]
        simp
    · rw [show (fun S' => @ite ℝ ((fromEdgeSet (edgeSub E F')).IsAcyclic) (Classical.propDecidable _)
          (edgeWeight E F' * compMPoly (fun C => (C.card : ℝ)) (compSets (edgeSub E F')) S') 0) = 0
        from by funext S'; exact if_neg hF', pderivEdges_zero]
      simp [hF']
  change eval (fun S => ∑ T : Finset (Fin E.length),
      (-1 : ℝ) ^ T.card * (∏ i ∈ T, (E.get i).2.2) *
        pderivEdges (sublistE E T) (fun S' =>
          ∑ F' : Finset (Fin E.length),
            if (fromEdgeSet (edgeSub E F')).IsAcyclic then
              edgeWeight E F' * compMPoly (fun C => (C.card : ℝ)) (compSets (edgeSub E F')) S'
            else 0) S) z = _
  rw [hstep1]
  -- Swap `(T, F')` to `(F, T)` where `F = F' ∪ T` and `F' = F \ T`
  have hswap :
      (∑ T : Finset (Fin E.length), ∑ F' : Finset (Fin E.length),
        if (fromEdgeSet (edgeSub E F')).IsAcyclic ∧
            Disjoint F' T ∧
            (fromEdgeSet (edgeSub E (F' ∪ T))).IsAcyclic ∧
            (∀ C ∈ compSets (edgeSub E (F' ∪ T)),
              (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1) then
          (-1 : ℂ) ^ T.card * (edgeWeight E (F' ∪ T) : ℂ) *
            ∏ C ∈ compSets (edgeSub E (F' ∪ T)),
              if (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅ then
                (C.card : ℂ) + ∑ v ∈ C, z v
              else 1
        else 0) =
      ∑ F : Finset (Fin E.length),
        if (fromEdgeSet (edgeSub E F)).IsAcyclic then
          (edgeWeight E F : ℂ) *
            ∑ T ∈ F.powerset,
              if ∀ C ∈ compSets (edgeSub E F),
                  (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1 then
                (-1 : ℂ) ^ T.card *
                  ∏ C ∈ compSets (edgeSub E F),
                    if (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅ then
                      (C.card : ℂ) + ∑ v ∈ C, z v
                    else 1
              else 0
        else 0 := by
    rw [← Finset.sum_product']
    have hrhs :
        (∑ F : Finset (Fin E.length),
          if (fromEdgeSet (edgeSub E F)).IsAcyclic then
            (edgeWeight E F : ℂ) *
              ∑ T ∈ F.powerset,
                if ∀ C ∈ compSets (edgeSub E F),
                    (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1 then
                  (-1 : ℂ) ^ T.card *
                    ∏ C ∈ compSets (edgeSub E F),
                      if (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅ then
                        (C.card : ℂ) + ∑ v ∈ C, z v
                      else 1
                else 0
          else 0) =
        ∑ q ∈ (Finset.univ : Finset (Finset (Fin E.length) × Finset (Fin E.length))).filter (fun q => q.2 ⊆ q.1),
          if (fromEdgeSet (edgeSub E q.1)).IsAcyclic ∧
              (∀ C ∈ compSets (edgeSub E q.1),
                (q.2.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1) then
            (-1 : ℂ) ^ q.2.card * (edgeWeight E q.1 : ℂ) *
              ∏ C ∈ compSets (edgeSub E q.1),
                if (q.2.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅ then
                  (C.card : ℂ) + ∑ v ∈ C, z v
                else 1
          else 0 := by
      calc (∑ F : Finset (Fin E.length),
            if (fromEdgeSet (edgeSub E F)).IsAcyclic then
              (edgeWeight E F : ℂ) *
                ∑ T ∈ F.powerset,
                  if ∀ C ∈ compSets (edgeSub E F),
                      (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1 then
                    (-1 : ℂ) ^ T.card *
                      ∏ C ∈ compSets (edgeSub E F),
                        if (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅ then
                          (C.card : ℂ) + ∑ v ∈ C, z v
                        else 1
                  else 0
            else 0)
          = ∑ F : Finset (Fin E.length), ∑ T ∈ F.powerset,
              if (fromEdgeSet (edgeSub E F)).IsAcyclic ∧
                  (∀ C ∈ compSets (edgeSub E F),
                    (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1) then
                (-1 : ℂ) ^ T.card * (edgeWeight E F : ℂ) *
                  ∏ C ∈ compSets (edgeSub E F),
                    if (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅ then
                      (C.card : ℂ) + ∑ v ∈ C, z v
                    else 1
              else 0 := by
            refine Finset.sum_congr rfl fun F _ => ?_
            by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
            · rw [if_pos hF, Finset.mul_sum]
              refine Finset.sum_congr rfl fun T _ => ?_
              by_cases hcT : ∀ C ∈ compSets (edgeSub E F),
                  (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1
              · rw [if_pos hcT, if_pos ⟨hF, hcT⟩]; ring
              · rw [if_neg hcT, if_neg (fun h => hcT h.2), mul_zero]
            · rw [if_neg hF]
              exact (Finset.sum_eq_zero fun T _ => by simp [hF]).symm
        _ = ∑ F : Finset (Fin E.length), ∑ T : Finset (Fin E.length),
              if T ⊆ F then
                if (fromEdgeSet (edgeSub E F)).IsAcyclic ∧
                    (∀ C ∈ compSets (edgeSub E F),
                      (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1) then
                  (-1 : ℂ) ^ T.card * (edgeWeight E F : ℂ) *
                    ∏ C ∈ compSets (edgeSub E F),
                      if (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅ then
                        (C.card : ℂ) + ∑ v ∈ C, z v
                      else 1
                else 0
              else 0 :=
            Finset.sum_congr rfl fun F _ => by
              rw [show F.powerset = Finset.univ.filter (· ⊆ F) by ext T; simp, Finset.sum_filter]
        _ = _ := by
            rw [← Finset.sum_product', Finset.sum_filter]
            rfl
    rw [hrhs]
    have hlhs_f :
        (∑ p ∈ (Finset.univ : Finset (Finset (Fin E.length))) ×ˢ Finset.univ,
          if (fromEdgeSet (edgeSub E p.2)).IsAcyclic ∧
              Disjoint p.2 p.1 ∧
              (fromEdgeSet (edgeSub E (p.2 ∪ p.1))).IsAcyclic ∧
              (∀ C ∈ compSets (edgeSub E (p.2 ∪ p.1)),
                (p.1.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1) then
            (-1 : ℂ) ^ p.1.card * (edgeWeight E (p.2 ∪ p.1) : ℂ) *
              ∏ C ∈ compSets (edgeSub E (p.2 ∪ p.1)),
                if (p.1.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅ then
                  (C.card : ℂ) + ∑ v ∈ C, z v
                else 1
          else 0) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Finset (Fin E.length) × Finset (Fin E.length) => Disjoint p.2 p.1),
          if (fromEdgeSet (edgeSub E p.2)).IsAcyclic ∧
              Disjoint p.2 p.1 ∧
              (fromEdgeSet (edgeSub E (p.2 ∪ p.1))).IsAcyclic ∧
              (∀ C ∈ compSets (edgeSub E (p.2 ∪ p.1)),
                (p.1.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1) then
            (-1 : ℂ) ^ p.1.card * (edgeWeight E (p.2 ∪ p.1) : ℂ) *
              ∏ C ∈ compSets (edgeSub E (p.2 ∪ p.1)),
                if (p.1.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅ then
                  (C.card : ℂ) + ∑ v ∈ C, z v
                else 1
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : Disjoint p.2 p.1 <;> simp [h]
    rw [hlhs_f]
    refine Finset.sum_bij (fun p _ => (p.2 ∪ p.1, p.1))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩)
      (fun p₁ h₁ p₂ h₂ heq => by
        obtain ⟨e1, e2⟩ := Prod.mk.inj heq
        have hd1 := (Finset.mem_filter.mp h₁).2
        have hd2 := (Finset.mem_filter.mp h₂).2
        ext i
        · exact Finset.ext_iff.mp e2 i
        · have h := Finset.ext_iff.mp e1 i
          have hi2 := Finset.ext_iff.mp e2 i
          simp only [Finset.mem_union] at h
          constructor
          · intro hi; rcases h.mp (Or.inl hi) with h' | h'
            · exact h'
            · exact (Finset.disjoint_left.mp hd1 hi (hi2.mpr h')).elim
          · intro hi; rcases h.mpr (Or.inl hi) with h' | h'
            · exact h'
            · exact (Finset.disjoint_left.mp hd2 hi (hi2.mp h')).elim)
      (fun q hq => by
        have hsub := (Finset.mem_filter.mp hq).2
        refine ⟨(q.2, q.1 \ q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sdiff_disjoint⟩, ?_⟩
        exact Prod.ext (Finset.sdiff_union_of_subset hsub) rfl)
      (fun p hp => by
        have hd := (Finset.mem_filter.mp hp).2
        have hsub_iff : (fromEdgeSet (edgeSub E (p.2 ∪ p.1))).IsAcyclic →
            (fromEdgeSet (edgeSub E p.2)).IsAcyclic :=
          fun h => h.anti (fromEdgeSet_mono (by rw [edgeSub_union]; exact Set.subset_union_left))
        by_cases hc' : (fromEdgeSet (edgeSub E (p.2 ∪ p.1))).IsAcyclic ∧
            (∀ C ∈ compSets (edgeSub E (p.2 ∪ p.1)),
              (p.1.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1)
        · rw [if_pos ⟨hsub_iff hc'.1, hd, hc'.1, hc'.2⟩, if_pos hc']
        · rw [if_neg (fun h => hc' ⟨h.2.2.1, h.2.2.2⟩), if_neg hc'])
  rw [hswap]
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
  · rw [if_pos hF, if_pos hF]
    congr 1
    let EC : Finset V → Finset (Fin E.length) :=
      fun C => F.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C
    have hbiU : (compSets (edgeSub E F)).biUnion EC = F := by
      ext i; simp only [EC, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hi, _⟩; exact hi
      · intro hi
        refine ⟨compOf (edgeSub E F) (E.get i).1, compSets_mem_iff.mpr ⟨_, rfl⟩, hi, fun x hx => ?_⟩
        have hadj : (fromEdgeSet (edgeSub E F)).Adj (E.get i).1 (E.get i).2.1 :=
          (fromEdgeSet_adj _).mpr ⟨⟨i, hi, rfl⟩, hc.1 (E.get i) (List.get_mem E i)⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact self_mem_compOf _ _
        · exact mem_compOf.mpr hadj.reachable
    have hdisj_EC : ((compSets (edgeSub E F)) : Set (Finset V)).Pairwise
        fun C₁ C₂ => Disjoint (EC C₁) (EC C₂) := fun C₁ h₁ C₂ h₂ hne =>
      Finset.disjoint_left.mpr fun i hi1 hi2 =>
        Finset.disjoint_left.mp (compSets_pairwise_disjoint _ h₁ h₂ hne)
          ((Finset.mem_filter.mp hi1).2 _ (Sym2.mem_mk_left _ _))
          ((Finset.mem_filter.mp hi2).2 _ (Sym2.mem_mk_left _ _))
    have hT_inter (T : Finset (Fin E.length)) (hT : T ∈ F.powerset) (C : Finset V) :
        T ∩ EC C = T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C := by
      have hsub := Finset.mem_powerset.mp hT
      ext i; simp only [EC, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨ht, _, h⟩ => ⟨ht, h⟩, fun ⟨ht, h⟩ => ⟨ht, hsub ht, h⟩⟩
    have hfac := comp_sum_factor (compSets (edgeSub E F)) EC
      (fun C => (C.card : ℂ) + ∑ v ∈ C, z v) hdisj_EC
    rw [hbiU] at hfac
    have hlhs_eq :
        ∑ T ∈ F.powerset,
          (if ∀ C ∈ compSets (edgeSub E F),
              (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C).card ≤ 1 then
            (-1 : ℂ) ^ T.card *
              ∏ C ∈ compSets (edgeSub E F),
                if (T.filter fun i => ∀ x ∈ s((E.get i).1, (E.get i).2.1), x ∈ C) = ∅ then
                  (C.card : ℂ) + ∑ v ∈ C, z v
                else 1
          else 0) =
        ∑ T ∈ F.powerset,
          (if ∀ C ∈ compSets (edgeSub E F), (T ∩ EC C).card ≤ 1 then
            (-1 : ℂ) ^ T.card *
              ∏ C ∈ compSets (edgeSub E F),
                if T ∩ EC C = ∅ then (C.card : ℂ) + ∑ v ∈ C, z v else 1
          else 0) :=
      Finset.sum_congr rfl fun T hT => by simp_rw [hT_inter T hT]
    rw [hlhs_eq, hfac]
    refine Finset.prod_congr rfl fun C hC => ?_
    -- Euler characteristic: `(EC C).card + 1 = C.card`
    let eEmb : Fin E.length ↪ Sym2 V :=
      ⟨fun i => s((E.get i).1, (E.get i).2.1), fun _ _ h => cleanW_inj E hc h⟩
    have hloop : ∀ e ∈ F.map eEmb, ¬ e.IsDiag := by
      intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
      exact by simpa [eEmb] using hc.1 (E.get i) (List.get_mem E i)
    have hFset : ((F.map eEmb : Finset (Sym2 V)) : Set (Sym2 V)) = edgeSub E F :=
      cleanW_edgeSub_finset E hc F
    have heul := forest_component_edges_card (F.map eEmb) hloop (hFset ▸ hF) (hFset ▸ hC)
    have hcard_EC : (EC C).card = ((F.map eEmb).filter fun e => ∀ x ∈ e, x ∈ C).card := by
      have heq_f : (EC C).map eEmb = (F.map eEmb).filter fun e => ∀ x ∈ e, x ∈ C := by
        ext e; simp only [EC, eEmb, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨i, ⟨hi, hall⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hall⟩
        · rintro ⟨⟨i, hi, rfl⟩, hall⟩; exact ⟨i, ⟨hi, hall⟩, rfl⟩
      rw [← heq_f, Finset.card_map]
    have hcast : (C.card : ℂ) - ((EC C).card : ℂ) = 1 := by
      have : (EC C).card + 1 = C.card := by rw [hcard_EC]; exact heul
      have : (C.card : ℂ) = ((EC C).card : ℂ) + 1 := by exact_mod_cast this.symm
      rw [this]; ring
    linear_combination hcast
  · simp [hF]

/-- Partition-class weight sums for three distinct terminals `a, b, h`. -/
noncomputable def threeMass (E : List (WEdge V)) (a b h : V)
    (P : SimpleGraph V → Prop) : ℝ := by
  classical
  exact ∑ F : Finset (Fin E.length),
    if (fromEdgeSet (edgeSub E F)).IsAcyclic ∧ P (fromEdgeSet (edgeSub E F)) then
      edgeWeight E F
    else 0

/-- Universal homogeneous 3-terminal spanning-forest discriminant inequality:
    for any three distinct terminals `a, b, h` in a weighted simple graph with
    nonnegative edge weights, setting
      `d  = w(a | b | h)`, `A  = w(ab | h)`, `l₁ = w(ah | b)`,
      `l₂ = w(bh | a)`,    `T  = w(abh)`,    `L  = l₁ + l₂`,
      `g  = d * T - A * L - l₁ * l₂`,
    we have `g^2 + (A * L + l₁ * l₂) * g ≤ d * A * l₁ * l₂`. -/
theorem threeTerminal_ineq (E : List (WEdge V)) (hc : cleanW E) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    {a b h : V} (hab : a ≠ b) (hah : a ≠ h) (hbh : b ≠ h) :
    let d  := threeMass E a b h (fun G => ¬ G.Reachable a b ∧ ¬ G.Reachable a h ∧ ¬ G.Reachable b h)
    let A  := threeMass E a b h (fun G =>   G.Reachable a b ∧ ¬ G.Reachable a h)
    let l₁ := threeMass E a b h (fun G => ¬ G.Reachable a b ∧   G.Reachable a h)
    let l₂ := threeMass E a b h (fun G => ¬ G.Reachable a b ∧   G.Reachable b h)
    let T  := threeMass E a b h (fun G =>   G.Reachable a b ∧   G.Reachable a h)
    let L  := l₁ + l₂
    let g  := d * T - A * L - l₁ * l₂
    g ^ 2 + (A * L + l₁ * l₂) * g ≤ d * A * l₁ * l₂ := by
  classical
  intro d A l₁ l₂ T L g
  have hmass_nn (P : SimpleGraph V → Prop) : 0 ≤ threeMass E a b h P := by
    refine Finset.sum_nonneg fun F _ => ?_
    split_ifs
    · exact Finset.prod_nonneg fun i _ => hw (E.get i) (List.get_mem E i)
    · exact le_rfl
  have hd_nn : 0 ≤ d := hmass_nn _
  have hA_nn : 0 ≤ A := hmass_nn _
  have hl1_nn : 0 ≤ l₁ := hmass_nn _
  have hl2_nn : 0 ≤ l₂ := hmass_nn _
  have hT_nn : 0 ≤ T := hmass_nn _
  by_cases hd0 : d = 0
  · dsimp only [g]
    rw [hd0]; ring_nf
    nlinarith [mul_nonneg hA_nn (add_nonneg hl1_nn hl2_nn), mul_nonneg hl1_nn hl2_nn]
  have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd0)
  let Z₃ : ℝ := d + A + L + T
  have hZ_pos : 0 < Z₃ := by dsimp only [Z₃, L]; linarith
  -- Evaluate `evalR (forestMPoly E)` at `z_a = x, z_b = y, z_h = s - 1`, others `0`.
  have heval_xyz (x y s : ℝ) :
      let r : V → ℝ := Function.update (Function.update (Function.update 0 h (s - 1)) a x) b y
      evalR (forestMPoly E) r =
        d  * (1 + x) * (1 + y) * s +
        A  * (1 + x + y) * s +
        l₁ * (1 + x + (s - 1)) * (1 + y) +
        l₂ * (1 + y + (s - 1)) * (1 + x) +
        T  * (1 + x + y + (s - 1)) := by
    intro r
    have hcomplex : eval (forestMPoly E) (fun v => (r v : ℂ)) =
        ((d  * (1 + x) * (1 + y) * s +
          A  * (1 + x + y) * s +
          l₁ * (1 + x + (s - 1)) * (1 + y) +
          l₂ * (1 + y + (s - 1)) * (1 + x) +
          T  * (1 + x + y + (s - 1)) : ℝ) : ℂ) := by
      rw [eval_forestMPoly E hc]
      have hterm (F : Finset (Fin E.length)) :
          ∏ C ∈ compSets (edgeSub E F), (1 + ∑ v ∈ C, (r v : ℂ)) =
          ((let G := fromEdgeSet (edgeSub E F)
            if ¬ G.Reachable a b ∧ ¬ G.Reachable a h ∧ ¬ G.Reachable b h then (1 + x) * (1 + y) * s
            else if G.Reachable a b ∧ ¬ G.Reachable a h then (1 + x + y) * s
            else if ¬ G.Reachable a b ∧ G.Reachable a h then (1 + x + (s - 1)) * (1 + y)
            else if ¬ G.Reachable a b ∧ G.Reachable b h then (1 + y + (s - 1)) * (1 + x)
            else (1 + x + y + (s - 1)) : ℝ) : ℂ) := by
        let G := fromEdgeSet (edgeSub E F)
        let cs := compSets (edgeSub E F)
        let Ca := compOf (edgeSub E F) a
        let Cb := compOf (edgeSub E F) b
        let Ch := compOf (edgeSub E F) h
        have hCa : Ca ∈ cs := compSets_mem_iff.mpr ⟨a, rfl⟩
        have hCb : Cb ∈ cs := compSets_mem_iff.mpr ⟨b, rfl⟩
        have hCh : Ch ∈ cs := compSets_mem_iff.mpr ⟨h, rfl⟩
        have hsum_C (C : Finset V) :
            (1 + ∑ v ∈ C, (r v : ℂ)) =
            (1 + (if a ∈ C then (x : ℂ) else 0) + (if b ∈ C then (y : ℂ) else 0) +
              (if h ∈ C then ((s - 1 : ℝ) : ℂ) else 0)) := by
          have hr_eq (v : V) : (r v : ℂ) =
              (if v = a then (x : ℂ) else 0) + (if v = b then (y : ℂ) else 0) +
              (if v = h then ((s - 1 : ℝ) : ℂ) else 0) := by
            by_cases hvb : v = b
            · subst hvb; simp [r, hab.symm, hbh]
            · by_cases hva : v = a
              · subst hva; simp [r, hvb, hah]
              · by_cases hvh : v = h
                · subst hvh; simp [r, hvb, hva]
                · simp [r, hvb, hva, hvh]
          simp_rw [hr_eq, Finset.sum_add_distrib, Finset.sum_ite_eq']
          ring
        have hprod_erase (S : Finset (Finset V)) (hS : S ⊆ cs)
            (hno : ∀ C ∈ S, a ∉ C ∧ b ∉ C ∧ h ∉ C) :
            ∏ C ∈ S, (1 + ∑ v ∈ C, (r v : ℂ)) = 1 :=
          Finset.prod_eq_one fun C hC => by
            obtain ⟨ha, hb, hh⟩ := hno C hC
            rw [hsum_C C]; simp [ha, hb, hh]
        have hmem_other (C : Finset V) (hC : C ∈ cs) (v : V) (hv : v ∈ C) :
            C = compOf (edgeSub E F) v := (compSets_eq_of_mem hC hv).symm
        by_cases h1 : G.Reachable a b
        · have hCab : Ca = Cb := compOf_eq_iff.mpr h1
          by_cases h2 : G.Reachable a h
          · have hCah : Ca = Ch := compOf_eq_iff.mpr h2
            rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]
            rw [← Finset.mul_prod_erase cs _ hCa, hprod_erase _ (Finset.erase_subset _ _)]
            · rw [hsum_C Ca, mul_one, if_pos (self_mem_compOf _ _),
                if_pos (hCab ▸ self_mem_compOf _ _), if_pos (hCah ▸ self_mem_compOf _ _)]
              push_cast; ring
            · intro C hC
              obtain ⟨hne, hCcs⟩ := Finset.mem_erase.mp hC
              exact ⟨fun ha => hne (hmem_other C hCcs a ha),
                     fun hb => hne ((hmem_other C hCcs b hb).trans hCab.symm),
                     fun hh => hne ((hmem_other C hCcs h hh).trans hCah.symm)⟩
          · have hne_ah : Ca ≠ Ch := fun eq => h2 (compOf_eq_iff.mp eq)
            rw [if_neg (by tauto), if_pos ⟨h1, h2⟩]
            rw [← Finset.mul_prod_erase cs _ hCa,
                ← Finset.mul_prod_erase (cs.erase Ca) _ (Finset.mem_erase.mpr ⟨hne_ah.symm, hCh⟩),
                hprod_erase _ (fun C hC => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC))]
            · have hh_not : h ∉ Ca := fun hh => hne_ah (hmem_other Ca hCa h hh)
              have ha_not : a ∉ Ch := fun ha => hne_ah (hmem_other Ch hCh a ha).symm
              have hb_not : b ∉ Ch := fun hb => hne_ah (hCab.trans (hmem_other Ch hCh b hb).symm)
              rw [hsum_C Ca, hsum_C Ch, mul_one,
                if_pos (self_mem_compOf _ _), if_pos (hCab ▸ self_mem_compOf _ _), if_neg hh_not,
                if_neg ha_not, if_neg hb_not, if_pos (self_mem_compOf _ _)]
              push_cast; ring
            · intro C hC
              obtain ⟨hneH, hC'⟩ := Finset.mem_erase.mp hC
              obtain ⟨hneA, hCcs⟩ := Finset.mem_erase.mp hC'
              exact ⟨fun ha => hneA (hmem_other C hCcs a ha),
                     fun hb => hneA ((hmem_other C hCcs b hb).trans hCab.symm),
                     fun hh => hneH (hmem_other C hCcs h hh)⟩
        · by_cases h2 : G.Reachable a h
          · have hCah : Ca = Ch := compOf_eq_iff.mpr h2
            have hne_ab : Ca ≠ Cb := fun eq => h1 (compOf_eq_iff.mp eq)
            rw [if_neg (by tauto), if_neg (by tauto), if_pos ⟨h1, h2⟩]
            rw [← Finset.mul_prod_erase cs _ hCa,
                ← Finset.mul_prod_erase (cs.erase Ca) _ (Finset.mem_erase.mpr ⟨hne_ab.symm, hCb⟩),
                hprod_erase _ (fun C hC => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC))]
            · have hb_not : b ∉ Ca := fun hb => hne_ab (hmem_other Ca hCa b hb)
              have ha_not : a ∉ Cb := fun ha => hne_ab (hmem_other Cb hCb a ha).symm
              have hh_not : h ∉ Cb := fun hh => hne_ab (hCah.trans (hmem_other Cb hCb h hh).symm)
              rw [hsum_C Ca, hsum_C Cb, mul_one,
                if_pos (self_mem_compOf _ _), if_neg hb_not, if_pos (hCah ▸ self_mem_compOf _ _),
                if_neg ha_not, if_pos (self_mem_compOf _ _), if_neg hh_not]
              push_cast; ring
            · intro C hC
              obtain ⟨hneB, hC'⟩ := Finset.mem_erase.mp hC
              obtain ⟨hneA, hCcs⟩ := Finset.mem_erase.mp hC'
              exact ⟨fun ha => hneA (hmem_other C hCcs a ha),
                     fun hb => hneB (hmem_other C hCcs b hb),
                     fun hh => hneA ((hmem_other C hCcs h hh).trans hCah.symm)⟩
          · by_cases h3 : G.Reachable b h
            · have hCbh : Cb = Ch := compOf_eq_iff.mpr h3
              have hne_ab : Ca ≠ Cb := fun eq => h1 (compOf_eq_iff.mp eq)
              rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto), if_pos ⟨h1, h3⟩]
              rw [← Finset.mul_prod_erase cs _ hCb,
                  ← Finset.mul_prod_erase (cs.erase Cb) _ (Finset.mem_erase.mpr ⟨hne_ab, hCa⟩),
                  hprod_erase _ (fun C hC => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC))]
              · have ha_not : a ∉ Cb := fun ha => hne_ab (hmem_other Cb hCb a ha).symm
                have hb_not : b ∉ Ca := fun hb => hne_ab (hmem_other Ca hCa b hb)
                have hh_not : h ∉ Ca := fun hh => hne_ab ((hmem_other Ca hCa h hh).trans hCbh.symm)
                rw [hsum_C Cb, hsum_C Ca, mul_one,
                  if_neg ha_not, if_pos (self_mem_compOf _ _), if_pos (hCbh ▸ self_mem_compOf _ _),
                  if_pos (self_mem_compOf _ _), if_neg hb_not, if_neg hh_not]
                push_cast; ring
              · intro C hC
                obtain ⟨hneA, hC'⟩ := Finset.mem_erase.mp hC
                obtain ⟨hneB, hCcs⟩ := Finset.mem_erase.mp hC'
                exact ⟨fun ha => hneA (hmem_other C hCcs a ha),
                       fun hb => hneB (hmem_other C hCcs b hb),
                       fun hh => hneB ((hmem_other C hCcs h hh).trans hCbh.symm)⟩
            · have hne_ab : Ca ≠ Cb := fun eq => h1 (compOf_eq_iff.mp eq)
              have hne_ah : Ca ≠ Ch := fun eq => h2 (compOf_eq_iff.mp eq)
              have hne_bh : Cb ≠ Ch := fun eq => h3 (compOf_eq_iff.mp eq)
              rw [if_pos ⟨h1, h2, h3⟩]
              rw [← Finset.mul_prod_erase cs _ hCa,
                  ← Finset.mul_prod_erase (cs.erase Ca) _ (Finset.mem_erase.mpr ⟨hne_ab.symm, hCb⟩),
                  ← Finset.mul_prod_erase ((cs.erase Ca).erase Cb) _
                    (Finset.mem_erase.mpr ⟨hne_bh.symm, Finset.mem_erase.mpr ⟨hne_ah.symm, hCh⟩⟩),
                  hprod_erase _ (fun C hC =>
                    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC)))]
              · have h1b : b ∉ Ca := fun hb => hne_ab (hmem_other Ca hCa b hb)
                have h1h : h ∉ Ca := fun hh => hne_ah (hmem_other Ca hCa h hh)
                have h2a : a ∉ Cb := fun ha => hne_ab (hmem_other Cb hCb a ha).symm
                have h2h : h ∉ Cb := fun hh => hne_bh (hmem_other Cb hCb h hh)
                have h3a : a ∉ Ch := fun ha => hne_ah (hmem_other Ch hCh a ha).symm
                have h3b : b ∉ Ch := fun hb => hne_bh (hmem_other Ch hCh b hb).symm
                rw [hsum_C Ca, hsum_C Cb, hsum_C Ch, mul_one,
                  if_pos (self_mem_compOf _ _), if_neg h1b, if_neg h1h,
                  if_neg h2a, if_pos (self_mem_compOf _ _), if_neg h2h,
                  if_neg h3a, if_neg h3b, if_pos (self_mem_compOf _ _)]
                push_cast; ring
              · intro C hC
                obtain ⟨hneH, hC1⟩ := Finset.mem_erase.mp hC
                obtain ⟨hneB, hC2⟩ := Finset.mem_erase.mp hC1
                obtain ⟨hneA, hCcs⟩ := Finset.mem_erase.mp hC2
                exact ⟨fun ha => hneA (hmem_other C hCcs a ha),
                       fun hb => hneB (hmem_other C hCcs b hb),
                       fun hh => hneH (hmem_other C hCcs h hh)⟩
      dsimp only [d, A, l₁, l₂, T, threeMass]
      push_cast
      simp_rw [Finset.sum_mul]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun F _ => ?_
      by_cases hF : (fromEdgeSet (edgeSub E F)).IsAcyclic
      · rw [if_pos hF, hterm F]
        let G := fromEdgeSet (edgeSub E F)
        by_cases h1 : G.Reachable a b <;> by_cases h2 : G.Reachable a h <;> by_cases h3 : G.Reachable b h
        · simp [G, hF, h1, h2, h3]
        · exact (h3 (h1.symm.trans h2)).elim
        · exact (h2 (h1.trans h3)).elim
        · simp [G, hF, h1, h2, h3]; ring
        · exact (h1 (h2.trans h3.symm)).elim
        · simp [G, hF, h1, h2, h3]; ring
        · simp [G, hF, h1, h2, h3]; ring
        · simp [G, hF, h1, h2, h3]; ring
      · simp [hF]
    have hre := congrArg Complex.re hcomplex
    rw [show (eval (forestMPoly E) (fun v => (r v : ℂ))).re = evalR (forestMPoly E) r from by
      unfold eval evalR
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      have : (∏ v ∈ S, (r v : ℂ)) = ((∏ v ∈ S, r v : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]] at hre
    simpa only [Complex.ofReal_re] using hre
  -- Apply `IsStable.bivar_rayleigh` at `(a, b)` for every `s : ℝ` with `d * s + L ≠ 0`!
  let c₂ : ℝ := d * A + A ^ 2 - g
  let c₁ : ℝ := 2 * (d * T + A * T - l₁ * l₂)
  let c₀ : ℝ := (l₁ + T) * (l₂ + T)
  have hquad_ne (s : ℝ) (hne : d * s + L ≠ 0) : 0 ≤ c₂ * s ^ 2 + c₁ * s + c₀ := by
    let r : V → ℝ := Function.update (Function.update (Function.update 0 h (s - 1)) a 0) b 0
    have hray := (isStable_forestMPoly E hc hw).bivar_rayleigh hab r
    let ca := evalR (coef0 a (coef0 b (forestMPoly E))) r
    let cb := evalR (pderiv a (coef0 b (forestMPoly E))) r
    let cc := evalR (coef0 a (pderiv b (forestMPoly E))) r
    let cd := evalR (pderiv a (pderiv b (forestMPoly E))) r
    have hupd (x y : ℝ) :
        evalR (forestMPoly E) (Function.update (Function.update r a x) b y) =
        ca + x * cb + y * cc + x * y * cd := by
      have hcplx := eval_update₂ (forestMPoly E) hab (fun v => (r v : ℂ)) (x : ℂ) (y : ℂ)
      have hev (P : MPoly V) (u : V → ℝ) : (eval P (fun v => (u v : ℂ))).re = evalR P u := by
        unfold eval evalR
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        have : (∏ v ∈ S, (u v : ℂ)) = ((∏ v ∈ S, u v : ℝ) : ℂ) := by push_cast; rfl
        rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hfu : Function.update (Function.update (fun v => (r v : ℂ)) a (x : ℂ)) b (y : ℂ) =
          fun v => (Function.update (Function.update r a x) b y v : ℂ) := by
        funext v; by_cases hvb : v = b
        · subst hvb; simp
        · by_cases hva : v = a
          · subst hva; simp [hvb]
          · simp [hvb, hva]
      rw [hfu] at hcplx
      have hre := congrArg Complex.re hcplx
      rw [hev] at hre
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero, hev] at hre
      exact hre
    have hupd_eq (x y : ℝ) :
        Function.update (Function.update r a x) b y =
        Function.update (Function.update (Function.update (0 : V → ℝ) h (s - 1)) a x) b y := by
      funext v; by_cases hvb : v = b
      · subst hvb; simp
      · by_cases hva : v = a
        · subst hva; simp [hvb]
        · simp [r, hvb, hva]
    have h00 : ca = Z₃ * s := by
      have := hupd 0 0; rw [hupd_eq, heval_xyz] at this; dsimp only [Z₃, L]; linarith
    have h10 : cb = (d + A + l₂) * s + (l₁ + T) := by
      have := hupd 1 0; rw [hupd_eq, heval_xyz] at this; dsimp only [Z₃, L] at h00 ⊢; linarith
    have h01 : cc = (d + A + l₁) * s + (l₂ + T) := by
      have := hupd 0 1; rw [hupd_eq, heval_xyz] at this; dsimp only [Z₃, L] at h00 ⊢; linarith
    have h11 : cd = d * s + L := by
      have := hupd 1 1; rw [hupd_eq, heval_xyz] at this; dsimp only [Z₃, L] at h00 h10 h01 ⊢; linarith
    have hineq : ca * cd ≤ cb * cc := hray (by change cd ≠ 0; rw [h11]; exact hne)
    rw [h00, h10, h01, h11] at hineq
    have hdiff : c₂ * s ^ 2 + c₁ * s + c₀ =
        ((d + A + l₂) * s + (l₁ + T)) * ((d + A + l₁) * s + (l₂ + T)) - (Z₃ * s) * (d * s + L) := by
      dsimp only [c₂, c₁, c₀, Z₃, L, g]; ring
    linarith
  -- Extend from `d * s + L ≠ 0` to all `s : ℝ` by elementary perturbation
  have hquad_all : ∀ s : ℝ, 0 ≤ c₂ * s ^ 2 + c₁ * s + c₀ := by
    intro s
    by_contra hlt
    push Not at hlt
    by_cases hne : d * s + L ≠ 0
    · linarith [hquad_ne s hne]
    · set v0 : ℝ := c₂ * s ^ 2 + c₁ * s + c₀
      set k : ℝ := |2 * c₂ * s + c₁| + |c₂| + 1
      set δ : ℝ := min 1 ((-v0) / (2 * k))
      have hkpos : 0 < k := by positivity
      have hneg_v0 : 0 < -v0 := by linarith
      have hδ : 0 < δ := lt_min one_pos (div_pos hneg_v0 (by linarith))
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδk : δ * k ≤ -v0 / 2 := by
        calc δ * k ≤ ((-v0) / (2 * k)) * k := mul_le_mul_of_nonneg_right (min_le_right _ _) hkpos.le
          _ = -v0 / 2 := by field_simp [hkpos.ne']
      have hne' : d * (s + δ) + L ≠ 0 := by
        have h0 : d * s + L = 0 := not_not.mp hne
        nlinarith
      have hval := hquad_ne (s + δ) hne'
      have hexp : c₂ * (s + δ) ^ 2 + c₁ * (s + δ) + c₀ = v0 + δ * (2 * c₂ * s + c₁ + c₂ * δ) := by
        dsimp only [v0]; ring
      have hbd : 2 * c₂ * s + c₁ + c₂ * δ ≤ k := by
        have h1 : 2 * c₂ * s + c₁ ≤ |2 * c₂ * s + c₁| := le_abs_self _
        have h2 : c₂ * δ ≤ |c₂| := by
          calc c₂ * δ ≤ |c₂| * δ := mul_le_mul_of_nonneg_right (le_abs_self _) hδ.le
            _ ≤ |c₂| * 1 := mul_le_mul_of_nonneg_left hδ1 (abs_nonneg _)
            _ = |c₂| := mul_one _
        dsimp only [k]; linarith
      nlinarith
  -- Nonnegative quadratic for all `s : ℝ` ⇒ `4 * c₀ * c₂ - c₁² ≥ 0`
  have hdisc : 0 ≤ 4 * c₀ * c₂ - c₁ ^ 2 := by
    by_cases hc2 : c₂ = 0
    · rw [hc2] at hquad_all ⊢
      have hc1 : c₁ = 0 := by
        by_contra hne
        have := hquad_all (-(c₀ + 1) / c₁)
        have heq : c₁ * (-(c₀ + 1) / c₁) + c₀ = -1 := by field_simp [hne]; ring
        nlinarith
      rw [hc1]; norm_num
    · by_cases hpos : 0 < c₂
      · have := hquad_all (-c₁ / (2 * c₂))
        have heq : 4 * c₂ * (c₂ * (-c₁ / (2 * c₂)) ^ 2 + c₁ * (-c₁ / (2 * c₂)) + c₀) =
            4 * c₀ * c₂ - c₁ ^ 2 := by field_simp [hpos.ne']; ring
        nlinarith
      · have hneg : c₂ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc2
        set M : ℝ := (|c₁| + |c₀| + 1) / (-c₂) + 1
        have hnc2 : 0 < -c₂ := by linarith
        have hM : 1 ≤ M := by
          have : 0 ≤ (|c₁| + |c₀| + 1) / (-c₂) := div_nonneg (by positivity) hnc2.le
          dsimp only [M]; linarith
        have hval := hquad_all M
        have h1 : c₁ * M ≤ |c₁| * M := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
        have h2 : c₀ ≤ |c₀| * M := by
          calc c₀ ≤ |c₀| := le_abs_self _
            _ = |c₀| * 1 := (mul_one _).symm
            _ ≤ |c₀| * M := mul_le_mul_of_nonneg_left hM (abs_nonneg _)
        have h3 : (-c₂) * M > |c₁| + |c₀| := by
          have hne_c : -c₂ ≠ 0 := by linarith
          calc (-c₂) * M = |c₁| + |c₀| + 1 + (-c₂) := by dsimp only [M]; field_simp [hne_c]; ring
            _ > |c₁| + |c₀| := by linarith
        nlinarith
  have hid : d * (4 * c₀ * c₂ - c₁ ^ 2) =
      4 * Z₃ * (d * A * l₁ * l₂ - g ^ 2 - (A * L + l₁ * l₂) * g) := by
    dsimp only [c₂, c₁, c₀, Z₃, L, g]; ring
  have hmul_nn : 0 ≤ d * A * l₁ * l₂ - g ^ 2 - (A * L + l₁ * l₂) * g := by
    have : 0 ≤ 4 * Z₃ * (d * A * l₁ * l₂ - g ^ 2 - (A * L + l₁ * l₂) * g) := by
      rw [← hid]; exact mul_nonneg hd_nn hdisc
    nlinarith
  linarith

/-- Linear corollary (`U_x ≥ 0` in D. Titov's #1068 / Schubr Theorem 2):
    `L * g ≤ d * l₁ * l₂`, where `L = l₁ + l₂` and `g = d * T - A * L - l₁ * l₂`. -/
theorem threeTerminal_linear (E : List (WEdge V)) (hc : cleanW E) (hw : ∀ e ∈ E, 0 ≤ e.2.2)
    {a b h : V} (hab : a ≠ b) (hah : a ≠ h) (hbh : b ≠ h) :
    let d  := threeMass E a b h (fun G => ¬ G.Reachable a b ∧ ¬ G.Reachable a h ∧ ¬ G.Reachable b h)
    let A  := threeMass E a b h (fun G =>   G.Reachable a b ∧ ¬ G.Reachable a h)
    let l₁ := threeMass E a b h (fun G => ¬ G.Reachable a b ∧   G.Reachable a h)
    let l₂ := threeMass E a b h (fun G => ¬ G.Reachable a b ∧   G.Reachable b h)
    let T  := threeMass E a b h (fun G =>   G.Reachable a b ∧   G.Reachable a h)
    let L  := l₁ + l₂
    let g  := d * T - A * L - l₁ * l₂
    L * g ≤ d * l₁ * l₂ := by
  intro d A l₁ l₂ T L g
  have hmass_nn (P : SimpleGraph V → Prop) : 0 ≤ threeMass E a b h P := by
    refine Finset.sum_nonneg fun F _ => ?_
    split_ifs
    · exact Finset.prod_nonneg fun i _ => hw (E.get i) (List.get_mem E i)
    · exact le_rfl
  have hd_nn : 0 ≤ d := hmass_nn _
  have hA_nn : 0 ≤ A := hmass_nn _
  have hl1_nn : 0 ≤ l₁ := hmass_nn _
  have hl2_nn : 0 ≤ l₂ := hmass_nn _
  have hquad := threeTerminal_ineq E hc hw hab hah hbh
  dsimp only at hquad
  by_contra hlt
  push Not at hlt
  have hLg_pos : 0 < L * g := lt_of_le_of_lt (by positivity) hlt
  have hL_nn : 0 ≤ L := add_nonneg hl1_nn hl2_nn
  have hg_pos : 0 < g := by
    by_contra hg; push Not at hg
    nlinarith
  have hprod_nn : 0 ≤ l₁ * l₂ := mul_nonneg hl1_nn hl2_nn
  have h1 : A * (d * l₁ * l₂ - L * g) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA_nn (by linarith)
  have h2 : 0 < g * (g + l₁ * l₂) := mul_pos hg_pos (by linarith)
  nlinarith

end ForestMain

end ForestStability
