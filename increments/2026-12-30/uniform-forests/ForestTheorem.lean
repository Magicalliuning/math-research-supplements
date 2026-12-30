import ThreeTerminal

/-!
# Main theorems: spanning-forest partition stability and the 3-terminal inequality

1. `mpoly_eq_of_eval_eq`: multiaffine polynomials are uniquely determined by
   their evaluations on `V → ℂ`.
2. `rootedList_eq_forestSum`: exact correspondence between the Laplacian
   determinant polynomial `rootedList E` and the sum over forests of `E`.
3. `isStable_forestMPoly`: for any simple weighted graph `(V, E)` with
   nonnegative edge weights,
     `P_E(z) = ∑_{F ∈ forests E} (∏_{e ∈ F} w_e) · ∏_{C ∈ cc(F)} (1 + ∑_{v ∈ C} z_v)`
   is real stable (`IsStable`).
4. `threeTerminal_ineq` & `threeTerminal_linear`: for any three distinct
   terminals `a, b, h : V` and unnormalized weighted partition masses
   `d, A, l₁, l₂, T` (`L = l₁ + l₂`, `g = d * T - A * L - l₁ * l₂`),
     `g^2 + (A * L + l₁ * l₂) * g ≤ d * A * l₁ * l₂` and `L * g ≤ d * l₁ * l₂`.

Prepared by Liuning Peng (@Magicalliuning) with Antigravity.
Method follows the optional-mark real-stability proof credited in
D. Titov (physics-commons #1068) and S. Schubr (Zenodo 25646400).
-/

namespace ForestStability

open SimpleGraph

section Uniqueness
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma eval_pderiv_eq_diff (P : MPoly V) (i : V) (z : V → ℂ) :
    eval (pderiv i P) z =
      eval P (Function.update z i 1) - eval P (Function.update z i 0) := by
  rw [eval_update P i z 1, eval_update P i z 0]
  ring

lemma eval_pderiv_congr {P Q : MPoly V} (h : ∀ z : V → ℂ, eval P z = eval Q z) (i : V) :
    ∀ z : V → ℂ, eval (pderiv i P) z = eval (pderiv i Q) z := by
  intro z
  rw [eval_pderiv_eq_diff, eval_pderiv_eq_diff, h, h]

lemma pderiv_foldr_zero_eval (L : List V) (P : MPoly V) (S : Finset V)
    (hL : L.Nodup) (hmem : ∀ v, v ∈ L ↔ v ∈ S) :
    eval (L.foldr pderiv P) (fun _ => 0) = (P S : ℂ) := by
  have hfold : ∀ (M : List V) (R : MPoly V) (T : Finset V),
      M.Nodup → (∀ v, v ∈ M ↔ v ∈ T) →
      ∀ U : Finset V, M.foldr pderiv R U = if Disjoint U T then R (U ∪ T) else 0 := by
    intro M
    induction M with
    | nil =>
      intro R T _ hmem U
      have hT : T = ∅ := Finset.eq_empty_of_forall_notMem (fun v hv => by simpa using (hmem v).mpr hv)
      subst hT; simp
    | cons a M ih =>
      intro R T hnd hmem U
      obtain ⟨haM, hndM⟩ := List.nodup_cons.mp hnd
      have haT : a ∈ T := (hmem a).mp (List.mem_cons_self ..)
      have hmem' : ∀ v, v ∈ M ↔ v ∈ T.erase a := by
        intro v
        rw [Finset.mem_erase, ← hmem v, List.mem_cons]
        constructor
        · intro hv; exact ⟨fun eq => haM (eq ▸ hv), Or.inr hv⟩
        · rintro ⟨hne, rfl | hv⟩
          · exact (hne rfl).elim
          · exact hv
      simp only [List.foldr_cons]
      by_cases haU : a ∈ U
      · have hndisj : ¬ Disjoint U T := fun hd => Finset.disjoint_left.mp hd haU haT
        simp [pderiv, haU, hndisj]
      · simp only [pderiv, haU, ↓reduceIte]
        rw [ih R (T.erase a) hndM hmem' (insert a U)]
        have hd_iff : Disjoint (insert a U) (T.erase a) ↔ Disjoint U T := by
          simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_erase]
          constructor
          · intro h x hxU hxT
            have hxa : x ≠ a := fun eq => haU (eq ▸ hxU)
            exact h (Or.inr hxU) ⟨hxa, hxT⟩
          · rintro h x (rfl | hxU) ⟨hne, hxT⟩
            · exact hne rfl
            · exact h hxU hxT
        by_cases hd : Disjoint U T
        · rw [if_pos (hd_iff.mpr hd), if_pos hd]
          congr 1
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hxa : x = a
          · subst hxa; simp [haT]
          · simp [hxa]
        · rw [if_neg (fun h => hd (hd_iff.mp h)), if_neg hd]
  rw [eval, Finset.sum_eq_single ∅]
  · simp [hfold L P S hL hmem ∅]
  · intro U _ hU
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hU
    have : ∏ x ∈ U, (0 : ℂ) = 0 := Finset.prod_eq_zero hv rfl
    simp [this]
  · simp

lemma mpoly_eq_of_eval_eq {P Q : MPoly V} (h : ∀ z : V → ℂ, eval P z = eval Q z) : P = Q := by
  funext S
  have hfold : ∀ L : List V, ∀ z : V → ℂ, eval (L.foldr pderiv P) z = eval (L.foldr pderiv Q) z := by
    intro L
    induction L with
    | nil => exact h
    | cons a L ih => exact eval_pderiv_congr ih a
  have h0 := hfold S.toList (fun _ => 0)
  rw [pderiv_foldr_zero_eval S.toList P S S.nodup_toList (fun v => Finset.mem_toList),
      pderiv_foldr_zero_eval S.toList Q S S.nodup_toList (fun v => Finset.mem_toList)] at h0
  exact Complex.ofReal_injective h0

end Uniqueness

section ForestCorrespondence
variable {V : Type*} [Fintype V] [DecidableEq V]

def edgeSub (E : List (WEdge V)) (F : Finset (Fin E.length)) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ i ∈ F, s((E.get i).1, (E.get i).2.1) = e}

def edgeWeight (E : List (WEdge V)) (F : Finset (Fin E.length)) : ℝ :=
  ∏ i ∈ F, (E.get i).2.2

def isForestIdx (E : List (WEdge V)) (F : Finset (Fin E.length)) : Prop :=
  (∀ i ∈ F, (E.get i).1 ≠ (E.get i).2.1) ∧
  (∀ i ∈ F, ∀ j ∈ F, s((E.get i).1, (E.get i).2.1) = s((E.get j).1, (E.get j).2.1) → i = j) ∧
  (fromEdgeSet (edgeSub E F)).IsAcyclic

def cleanW (E : List (WEdge V)) : Prop :=
  (∀ e ∈ E, e.1 ≠ e.2.1) ∧ (E.map fun e => s(e.1, e.2.1)).Nodup

-- Pull a forest back along vertex contraction `u ↦ v`.
omit [Fintype V] in
private lemma reachable_contract_iff (u v : V) (huv : u ≠ v)
    (H : Set (Sym2 V)) (hsep : ¬ (fromEdgeSet H).Reachable u v)
    (Hc : Set (Sym2 {y : V // y ≠ u}))
    (hHc : Hc = {e | ∃ a b, s(a, b) ∈ H ∧ s(contractVert u v huv a, contractVert u v huv b) = e})
    (x y : {y : V // y ≠ u}) :
    (fromEdgeSet Hc).Reachable x y ↔
      (fromEdgeSet (insert s(u, v) H)).Reachable x.val y.val := by
  let φ : V → {y : V // y ≠ u} := contractVert u v huv
  have hφ_val (a : V) : (fromEdgeSet (insert s(u, v) H)).Reachable a (φ a).val := by
    unfold φ contractVert
    by_cases ha : a = u
    · subst ha
      simp only [↓reduceDIte]
      exact Adj.reachable ((fromEdgeSet_adj _).mpr ⟨Set.mem_insert _ _, huv⟩)
    · simp [ha]
  constructor
  · intro hr
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact .rfl
    | @tail p q _ hpq ih =>
      obtain ⟨hmem, hne⟩ := (fromEdgeSet_adj _).mp hpq
      rw [hHc] at hmem
      obtain ⟨a, b, hab, heq⟩ := hmem
      have hne_ab : a ≠ b := by
        intro eq; subst eq
        exact hne (by
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1.symm.trans h2
          · exact h2.symm.trans h1)
      have hadj : (fromEdgeSet (insert s(u, v) H)).Adj a b :=
        (fromEdgeSet_adj _).mpr ⟨Set.mem_insert_of_mem _ hab, hne_ab⟩
      rcases Sym2.eq_iff.mp heq with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · have h1 : (fromEdgeSet (insert s(u, v) H)).Reachable p.val a := by
          rw [← hp]; exact (hφ_val a).symm
        have h2 : (fromEdgeSet (insert s(u, v) H)).Reachable b q.val := by
          rw [← hq]; exact hφ_val b
        exact ih.trans (h1.trans (hadj.reachable.trans h2))
      · have h1 : (fromEdgeSet (insert s(u, v) H)).Reachable p.val b := by
          rw [← hq]; exact (hφ_val b).symm
        have h2 : (fromEdgeSet (insert s(u, v) H)).Reachable a q.val := by
          rw [← hp]; exact hφ_val a
        exact ih.trans (h1.trans (hadj.symm.reachable.trans h2))
  · intro hr
    have hstep (a b : V) (hr' : (fromEdgeSet (insert s(u, v) H)).Reachable a b) :
        (fromEdgeSet Hc).Reachable (φ a) (φ b) := by
      rw [reachable_iff_reflTransGen] at hr'
      induction hr' with
      | refl => exact .rfl
      | @tail p q _ hpq ih =>
        obtain ⟨hmem, _⟩ := (fromEdgeSet_adj _).mp hpq
        rcases Set.mem_insert_iff.mp hmem with heq | hH
        · rcases Sym2.eq_iff.mp heq with ⟨p1, p2⟩ | ⟨p1, p2⟩
          · rw [p1] at ih; rw [p2]
            have : φ u = φ v := by simp [φ, contractVert, huv.symm]
            rwa [this] at ih
          · rw [p1] at ih; rw [p2]
            have : φ v = φ u := by simp [φ, contractVert, huv.symm]
            rwa [this] at ih
        · by_cases hφeq : φ p = φ q
          · rwa [hφeq] at ih
          · have hadj : (fromEdgeSet Hc).Adj (φ p) (φ q) := by
              refine (fromEdgeSet_adj _).mpr ⟨?_, hφeq⟩
              rw [hHc]; exact ⟨p, q, hH, rfl⟩
            exact ih.trans hadj.reachable
    have hxφ : φ x.val = x := by simp [φ, contractVert, x.prop]
    have hyφ : φ y.val = y := by simp [φ, contractVert, y.prop]
    simpa [hxφ, hyφ] using hstep x.val y.val hr

set_option maxHeartbeats 800000 in
/-- Bijection of forest condition and component sum across contracting edge `0 = (u, v, w)`. -/
private lemma contract_forest_step (u v : V) (huv : u ≠ v) (w : ℝ)
    (E : List (WEdge V)) (T : Finset (Fin E.length)) :
    let F : Finset (Fin (E.length + 1)) := insert 0 (T.map ⟨Fin.succ, Fin.succ_injective _⟩)
    let Ec := E.map (contractEdge u v huv)
    let Tc : Finset (Fin Ec.length) := T.map ⟨Fin.cast (List.length_map _).symm, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    (isForestIdx ((u, v, w) :: E) F ↔ isForestIdx Ec Tc) ∧
    (isForestIdx Ec Tc →
      ∀ z : V → ℂ,
        ∏ C ∈ compSets (edgeSub ((u, v, w) :: E) F), (∑ x ∈ C, z x) =
        ∏ C ∈ compSets (edgeSub Ec Tc), (∑ x ∈ C, contractZ u v z x)) := by
  intro F Ec Tc
  let φ : V → {y : V // y ≠ u} := contractVert u v huv
  let H : Set (Sym2 V) := edgeSub E T
  have hEc_get (j : Fin E.length) :
      Ec.get (Fin.cast (List.length_map _).symm j) = contractEdge u v huv (E.get j) := by
    simp [Ec, List.get_eq_getElem, List.getElem_map]
  have hF_eq : edgeSub ((u, v, w) :: E) F = insert s(u, v) H := by
    ext e
    simp only [edgeSub, F, H, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl | ⟨j, hj, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, hj, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨j.succ, Or.inr ⟨j, hj, rfl⟩, rfl⟩
  have hHc_eq : edgeSub Ec Tc =
      {e | ∃ a b, s(a, b) ∈ H ∧ s(φ a, φ b) = e} := by
    ext e
    simp only [edgeSub, Ec, Tc, H, Set.mem_ofPred_eq, Finset.mem_map,
      List.get_eq_getElem, List.getElem_map]
    constructor
    · rintro ⟨i, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨(E[j]).1, (E[j]).2.1, ⟨j, hj, rfl⟩, rfl⟩
    · rintro ⟨a, b, ⟨j, hj, hab⟩, heq⟩
      refine ⟨Fin.cast (by simp) j, ⟨j, hj, rfl⟩, ?_⟩
      rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change s(φ (E[j.val]).1, φ (E[j.val]).2.1) = e
        rw [h1, h2, heq]
      · change s(φ (E[j.val]).1, φ (E[j.val]).2.1) = e
        rw [h1, h2, Sym2.eq_swap, heq]
  -- Helper: mapping `s(a, b)` under `φ` collapses iff `a = b` or `s(a, b) = s(u, v)`
  have hphi_eq_iff (a b : V) : φ a = φ b ↔ a = b ∨ s(a, b) = s(u, v) := by
    unfold φ contractVert
    by_cases ha : a = u
    · rw [ha]
      by_cases hb : b = u
      · rw [hb]; simp
      · simp only [↓reduceDIte, hb, Subtype.ext_iff, Sym2.eq_iff, huv, false_and, or_false,
          true_and, false_or]
        constructor
        · intro h; exact Or.inr h.symm
        · rintro (h | h)
          · exact (hb h.symm).elim
          · exact h.symm
    · by_cases hb : b = u
      · rw [hb]
        simp only [ha, ↓reduceDIte, Subtype.ext_iff, Sym2.eq_iff, huv, and_false, false_or,
          and_true, or_false]
      · simp only [ha, hb, ↓reduceDIte, Subtype.ext_iff, Sym2.eq_iff]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
          · exact h
          · exact False.elim h1
          · exact False.elim h2
  have hphi_pair_iff (a b c d : V)
      (h1 : s(a, b) ≠ s(u, v)) (h2 : s(c, d) ≠ s(u, v))
      (hab : a ≠ b) (hcd : c ≠ d) :
      s(φ a, φ b) = s(φ c, φ d) →
        s(a, b) = s(c, d) ∨
        (∃ p : V, (s(a, b) = s(p, u) ∧ s(c, d) = s(p, v) ∧ p ≠ u ∧ p ≠ v) ∨
                  (s(a, b) = s(p, v) ∧ s(c, d) = s(p, u) ∧ p ≠ u ∧ p ≠ v)) := by
    intro heq
    have hmem_pair (x y : V) (hxy : φ x = φ y) (hne : x ≠ y) :
        (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
      rcases (hphi_eq_iff x y).mp hxy with rfl | hp
      · exact (hne rfl).elim
      · exact Sym2.eq_iff.mp hp
    have aux (x y z w : V) (hxy : x ≠ y) (hzw : z ≠ w)
        (hn1 : s(x, y) ≠ s(u, v)) (hn2 : s(z, w) ≠ s(u, v))
        (e1 : φ x = φ z) (e2 : φ y = φ w) :
        s(x, y) = s(z, w) ∨
        ∃ p : V, (s(x, y) = s(p, u) ∧ s(z, w) = s(p, v) ∧ p ≠ u ∧ p ≠ v) ∨
                 (s(x, y) = s(p, v) ∧ s(z, w) = s(p, u) ∧ p ≠ u ∧ p ≠ v) := by
      by_cases hxz : x = z
      · by_cases hyw : y = w
        · left; rw [hxz, hyw]
        · right; refine ⟨x, ?_⟩
          rcases hmem_pair y w e2 hyw with ⟨hyu, hwv⟩ | ⟨hyv, hwu⟩
          · left; refine ⟨by rw [hyu], by rw [← hxz, hwv],
              fun h => hxy (h.trans hyu.symm),
              fun h => hzw (hxz.symm.trans (h.trans hwv.symm))⟩
          · right; refine ⟨by rw [hyv], by rw [← hxz, hwu],
              fun h => hzw (hxz.symm.trans (h.trans hwu.symm)),
              fun h => hxy (h.trans hyv.symm)⟩
      · by_cases hyw : y = w
        · right; refine ⟨y, ?_⟩
          rcases hmem_pair x z e1 hxz with ⟨hxu, hzv⟩ | ⟨hxv, hzu⟩
          · left; refine ⟨by rw [hxu, Sym2.eq_swap], by rw [← hyw, hzv, Sym2.eq_swap],
              fun h => hxy (hxu ▸ h.symm),
              fun h => hzw (hzv.trans (h.symm.trans hyw))⟩
          · right; refine ⟨by rw [hxv, Sym2.eq_swap], by rw [← hyw, hzu, Sym2.eq_swap],
              fun h => hzw (hzu.trans (h.symm.trans hyw)),
              fun h => hxy (hxv ▸ h.symm)⟩
        · exfalso
          rcases hmem_pair x z e1 hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hmem_pair y w e2 hyw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxy rfl
          · exact hn1 rfl
          · exact hn1 Sym2.eq_swap
          · exact hxy rfl
    rcases Sym2.eq_iff.mp heq with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · exact aux a b c d hab hcd h1 h2 hac hbd
    · rw [show s(c, d) = s(d, c) from Sym2.eq_swap]
      exact aux a b d c hab hcd.symm h1 (by rwa [Sym2.eq_swap]) had hbc
  have hiff : isForestIdx ((u, v, w) :: E) F ↔ isForestIdx Ec Tc := by
    constructor
    · rintro ⟨hnl, hinj, hac⟩
      rw [hF_eq] at hac
      have heq_sup : fromEdgeSet (insert s(u, v) H) = fromEdgeSet H ⊔ SimpleGraph.edge u v := by
        rw [show insert s(u, v) H = H ∪ {s(u, v)} by ext x; simp [or_comm], fromEdgeSet_union]
        rfl
      have hnot_uv : s(u, v) ∉ H := by
        rintro ⟨j, hj, hje⟩
        have := hinj 0 (Finset.mem_insert_self _ _) j.succ (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩)) hje.symm
        exact Fin.succ_ne_zero j this.symm
      have hac_sup : (fromEdgeSet H ⊔ SimpleGraph.edge u v).IsAcyclic := heq_sup ▸ hac
      rw [isAcyclic_sup_fromEdgeSet_iff] at hac_sup
      have hacH : (fromEdgeSet H).IsAcyclic := hac_sup.1
      have hsep : ¬ (fromEdgeSet H).Reachable u v := by
        intro hr
        rcases hac_sup.2 hr with h | h
        · exact huv h
        · exact hnot_uv ((fromEdgeSet_adj _).mp h).1
      have hnot_tri (p : V) (hpu : p ≠ u) (hpv : p ≠ v)
          (h1 : s(p, u) ∈ H) (h2 : s(p, v) ∈ H) : False := by
        have r1 : (fromEdgeSet H).Adj u p := (fromEdgeSet_adj _).mpr ⟨by rwa [Sym2.eq_swap], hpu.symm⟩
        have r2 : (fromEdgeSet H).Adj p v := (fromEdgeSet_adj _).mpr ⟨h2, hpv⟩
        exact hsep (r1.reachable.trans r2.reachable)
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        have hne : (E.get j).1 ≠ (E.get j).2.1 :=
          hnl j.succ (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩))
        have hne_uv : s((E.get j).1, (E.get j).2.1) ≠ s(u, v) := by
          intro eq
          exact hnot_uv ⟨j, hj, eq⟩
        intro eq
        change (Ec.get (Fin.cast (List.length_map _).symm j)).1 =
          (Ec.get (Fin.cast (List.length_map _).symm j)).2.1 at eq
        rw [hEc_get j] at eq
        exact ((hphi_eq_iff _ _).mp eq).elim hne hne_uv
      · intro i₁ h1 i₂ h2 heq
        obtain ⟨j₁, hj1, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨j₂, hj2, rfl⟩ := Finset.mem_map.mp h2
        have hne1 : (E.get j₁).1 ≠ (E.get j₁).2.1 :=
          hnl j₁.succ (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j₁, hj1, rfl⟩))
        have hne2 : (E.get j₂).1 ≠ (E.get j₂).2.1 :=
          hnl j₂.succ (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j₂, hj2, rfl⟩))
        have hnu1 : s((E.get j₁).1, (E.get j₁).2.1) ≠ s(u, v) := fun eq => hnot_uv ⟨j₁, hj1, eq⟩
        have hnu2 : s((E.get j₂).1, (E.get j₂).2.1) ≠ s(u, v) := fun eq => hnot_uv ⟨j₂, hj2, eq⟩
        have heq' : s(φ (E.get j₁).1, φ (E.get j₁).2.1) = s(φ (E.get j₂).1, φ (E.get j₂).2.1) := by
          change s((Ec.get (Fin.cast (List.length_map _).symm j₁)).1, (Ec.get (Fin.cast (List.length_map _).symm j₁)).2.1) =
            s((Ec.get (Fin.cast (List.length_map _).symm j₂)).1, (Ec.get (Fin.cast (List.length_map _).symm j₂)).2.1) at heq
          rw [hEc_get j₁, hEc_get j₂] at heq
          exact heq
        have hres := hphi_pair_iff _ _ _ _ hnu1 hnu2 hne1 hne2 heq'
        rcases hres with hpair | ⟨p, ⟨hp1, hp2, hpu, hpv⟩ | ⟨hp1, hp2, hpu, hpv⟩⟩
        · have := hinj j₁.succ (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j₁, hj1, rfl⟩))
            j₂.succ (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j₂, hj2, rfl⟩)) hpair
          have hval : j₁.val = j₂.val := by simpa using congrArg Fin.val this
          exact Fin.ext hval
        · exact (hnot_tri p hpu hpv (hp1 ▸ ⟨j₁, hj1, rfl⟩) (hp2 ▸ ⟨j₂, hj2, rfl⟩)).elim
        · exact (hnot_tri p hpu hpv (hp2 ▸ ⟨j₂, hj2, rfl⟩) (hp1 ▸ ⟨j₁, hj1, rfl⟩)).elim
      · -- Acyclicity of contracted forest: deleting any edge e' disconnects its endpoints!
        rw [isAcyclic_iff_forall_adj_isBridge]
        intro x y hxy
        obtain ⟨hmem, hne_xy⟩ := (fromEdgeSet_adj _).mp hxy
        have hmem' := hmem
        rw [hHc_eq] at hmem'
        obtain ⟨a, b, hab_H, hpair_ab⟩ := hmem'
        have hmem_pair : s(a, b) ≠ s(u, v) := by
          intro eq; apply hne_xy
          rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases Sym2.eq_iff.mp hpair_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp [φ, contractVert, huv.symm] at h1 h2 ⊢
          · exact h1.symm.trans h2
          · exact h2.symm.trans h1
          · exact h1.symm.trans h2
          · exact h2.symm.trans h1
        rw [isBridge_iff]
        intro hreach_del
        -- Deleting s(a, b) from `insert s(u, v) H` leaves `a` and `b` disconnected (since `insert s(u,v) H` is acyclic)
        have hne_ab : a ≠ b := fun eq => hne_xy (by
          subst eq
          rcases Sym2.eq_iff.mp hpair_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1.symm.trans h2
          · exact h2.symm.trans h1)
        have hadj_ab : (fromEdgeSet (insert s(u, v) H)).Adj a b :=
          (fromEdgeSet_adj _).mpr ⟨Set.mem_insert_of_mem _ hab_H, hne_ab⟩
        have hbridge_ab : (fromEdgeSet (insert s(u, v) H)).IsBridge s(a, b) :=
          isAcyclic_iff_forall_adj_isBridge.mp hac hadj_ab
        have hdisconn : ¬ ((fromEdgeSet (insert s(u, v) H)).deleteEdges {s(a, b)}).Reachable a b :=
          isBridge_iff.mp hbridge_ab
        have hdel_eq : (fromEdgeSet (insert s(u, v) H)).deleteEdges {s(a, b)} =
            fromEdgeSet (insert s(u, v) (H \ {s(a, b)})) := by
          ext p q
          simp only [deleteEdges_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
            Set.mem_insert_iff, Set.mem_diff]
          constructor
          · rintro ⟨⟨heq' | hH, hne⟩, hns⟩
            · exact ⟨Or.inl heq', hne⟩
            · exact ⟨Or.inr ⟨hH, hns⟩, hne⟩
          · rintro ⟨heq' | ⟨hH, hns⟩, hne⟩
            · exact ⟨⟨Or.inl heq', hne⟩, fun eq => hmem_pair (eq.symm.trans heq')⟩
            · exact ⟨⟨Or.inr hH, hne⟩, hns⟩
        have hHc_del : edgeSub Ec Tc \ {s(x, y)} =
            {e | ∃ c d, s(c, d) ∈ H \ {s(a, b)} ∧ s(φ c, φ d) = e} := by
          ext e
          rw [Set.mem_diff, hHc_eq]
          constructor
          · rintro ⟨⟨c, d, hcd, rfl⟩, hne_e⟩
            refine ⟨c, d, ⟨hcd, fun eq => hne_e (by
              have heq_ab : s(c, d) = s(a, b) := eq
              rw [Set.mem_singleton_iff]
              rcases Sym2.eq_iff.mp heq_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hpair_ab
              · rw [Sym2.eq_swap]; exact hpair_ab)⟩, rfl⟩
          · rintro ⟨c, d, ⟨hcd, hne_cd⟩, rfl⟩
            refine ⟨⟨c, d, hcd, rfl⟩, fun eq => ?_⟩
            obtain ⟨j₁, hj1, hje1⟩ := hab_H
            obtain ⟨j₂, hj2, hje2⟩ := hcd
            have hne1 : (E.get j₁).1 ≠ (E.get j₁).2.1 :=
              hnl j₁.succ (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j₁, hj1, rfl⟩))
            have hne2 : (E.get j₂).1 ≠ (E.get j₂).2.1 :=
              hnl j₂.succ (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j₂, hj2, rfl⟩))
            have hnu1 : s((E.get j₁).1, (E.get j₁).2.1) ≠ s(u, v) := fun e0 => hnot_uv ⟨j₁, hj1, e0⟩
            have hnu2 : s((E.get j₂).1, (E.get j₂).2.1) ≠ s(u, v) := fun e0 => hnot_uv ⟨j₂, hj2, e0⟩
            have hp_eq : s(φ (E.get j₂).1, φ (E.get j₂).2.1) = s(φ (E.get j₁).1, φ (E.get j₁).2.1) := by
              have e2 : s(φ (E.get j₂).1, φ (E.get j₂).2.1) = s(φ c, φ d) := by
                rcases Sym2.eq_iff.mp hje2 with ⟨p1, p2⟩ | ⟨p1, p2⟩
                · rw [p1, p2]
                · rw [p1, p2, Sym2.eq_swap]
              have e1 : s(φ (E.get j₁).1, φ (E.get j₁).2.1) = s(φ a, φ b) := by
                rcases Sym2.eq_iff.mp hje1 with ⟨p1, p2⟩ | ⟨p1, p2⟩
                · rw [p1, p2]
                · rw [p1, p2, Sym2.eq_swap]
              rw [e2, e1, hpair_ab]; exact eq
            rcases hphi_pair_iff _ _ _ _ hnu2 hnu1 hne2 hne1 hp_eq with hsame | ⟨p, ⟨hp1, hp2, hpu, hpv⟩ | ⟨hp1, hp2, hpu, hpv⟩⟩
            · exact hne_cd (hje2.symm.trans (hsame.trans hje1))
            · exact hnot_tri p hpu hpv (hp1 ▸ ⟨j₂, hj2, rfl⟩) (hp2 ▸ ⟨j₁, hj1, rfl⟩)
            · exact hnot_tri p hpu hpv (hp2 ▸ ⟨j₁, hj1, rfl⟩) (hp1 ▸ ⟨j₂, hj2, rfl⟩)
        have hdel_c : (fromEdgeSet (edgeSub Ec Tc)).deleteEdges {s(x, y)} =
            fromEdgeSet (edgeSub Ec Tc \ {s(x, y)}) := by
          ext p q; simp [fromEdgeSet_adj, Set.mem_diff]
        rw [hdel_c] at hreach_del
        have hsep' : ¬ (fromEdgeSet (H \ {s(a, b)})).Reachable u v :=
          fun r => hsep (r.mono (fromEdgeSet_mono Set.diff_subset))
        have hlift := (reachable_contract_iff u v huv (H \ {s(a, b)}) hsep' (edgeSub Ec Tc \ {s(x, y)}) hHc_del x y).mp hreach_del
        rw [← hdel_eq] at hlift
        have hφ_reach (p : V) : ((fromEdgeSet (insert s(u, v) H)).deleteEdges {s(a, b)}).Reachable p (φ p).val := by
          unfold φ contractVert
          by_cases hp : p = u
          · subst hp
            simp only [↓reduceDIte]
            exact Adj.reachable (by
              rw [deleteEdges_adj]
              exact ⟨(fromEdgeSet_adj _).mpr ⟨Set.mem_insert _ _, huv⟩, hmem_pair.symm⟩)
          · simp [hp]
        rcases Sym2.eq_iff.mp hpair_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hdisconn ((h1 ▸ hφ_reach a).trans (hlift.trans (h2 ▸ hφ_reach b).symm))
        · exact hdisconn ((h1 ▸ hφ_reach a).trans (hlift.symm.trans (h2 ▸ hφ_reach b).symm))
    · rintro ⟨hnlc, hinjc, hacc⟩
      have hnl : ∀ i ∈ F, ((((u, v, w) :: E).get i).1 ≠ (((u, v, w) :: E).get i).2.1) := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hmap
        · exact huv
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hmap
          have hjc : Fin.cast (List.length_map _).symm j ∈ Tc := Finset.mem_map.mpr ⟨j, hj, rfl⟩
          have hne := hnlc _ hjc
          intro eq
          apply hne
          rw [hEc_get j]
          exact congrArg φ eq
      have hinj : ∀ i₁ ∈ F, ∀ i₂ ∈ F,
          s((((u, v, w) :: E).get i₁).1, (((u, v, w) :: E).get i₁).2.1) =
          s((((u, v, w) :: E).get i₂).1, (((u, v, w) :: E).get i₂).2.1) → i₁ = i₂ := by
        intro i₁ h1 i₂ h2 heq
        rcases Finset.mem_insert.mp h1 with rfl | hm1 <;> rcases Finset.mem_insert.mp h2 with rfl | hm2
        · rfl
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hm2
          have hjc : Fin.cast (List.length_map _).symm j ∈ Tc := Finset.mem_map.mpr ⟨j, hj, rfl⟩
          have hne := hnlc _ hjc
          exfalso; apply hne
          rw [hEc_get j]
          exact (hphi_eq_iff _ _).mpr (Or.inr heq.symm)
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hm1
          have hjc : Fin.cast (List.length_map _).symm j ∈ Tc := Finset.mem_map.mpr ⟨j, hj, rfl⟩
          have hne := hnlc _ hjc
          exfalso; apply hne
          rw [hEc_get j]
          exact (hphi_eq_iff _ _).mpr (Or.inr heq)
        · obtain ⟨j₁, hj1, rfl⟩ := Finset.mem_map.mp hm1
          obtain ⟨j₂, hj2, rfl⟩ := Finset.mem_map.mp hm2
          have hc1 : Fin.cast (List.length_map _).symm j₁ ∈ Tc := Finset.mem_map.mpr ⟨j₁, hj1, rfl⟩
          have hc2 : Fin.cast (List.length_map _).symm j₂ ∈ Tc := Finset.mem_map.mpr ⟨j₂, hj2, rfl⟩
          have hpeq : s((Ec.get (Fin.cast (List.length_map _).symm j₁)).1, (Ec.get (Fin.cast (List.length_map _).symm j₁)).2.1) =
                      s((Ec.get (Fin.cast (List.length_map _).symm j₂)).1, (Ec.get (Fin.cast (List.length_map _).symm j₂)).2.1) := by
            rw [hEc_get j₁, hEc_get j₂]
            change s(φ (E.get j₁).1, φ (E.get j₁).2.1) = s(φ (E.get j₂).1, φ (E.get j₂).2.1)
            have heq' : s((E.get j₁).1, (E.get j₁).2.1) = s((E.get j₂).1, (E.get j₂).2.1) := by
              simpa [List.get_eq_getElem, List.getElem_cons_succ] using heq
            rcases Sym2.eq_iff.mp heq' with ⟨p1, p2⟩ | ⟨p1, p2⟩
            · rw [p1, p2]
            · rw [p1, p2, Sym2.eq_swap]
          have := hinjc _ hc1 _ hc2 hpeq
          exact congrArg Fin.succ (Fin.ext (by simpa using congrArg Fin.val this))
      have hac : (fromEdgeSet (edgeSub ((u, v, w) :: E) F)).IsAcyclic := by
        rw [hF_eq, isAcyclic_iff_forall_adj_isBridge]
        intro a b hab
        obtain ⟨hmem, hne_ab⟩ := (fromEdgeSet_adj _).mp hab
        rw [isBridge_iff]
        intro hreach
        rcases Set.mem_insert_iff.mp hmem with heq_uv | hmem_H
        · -- Edge `s(u, v)` cannot be bridged in `H`, since any path in `H` projects to a cycle in `Ec`!
          have hdel_uv : (fromEdgeSet (insert s(u, v) H)).deleteEdges {s(a, b)} = fromEdgeSet H := by
            ext p q; rw [deleteEdges_adj, fromEdgeSet_adj, fromEdgeSet_adj, ← heq_uv]
            constructor
            · rintro ⟨⟨heq' | hH, hne⟩, hns⟩
              · exact (hns heq').elim
              · exact ⟨hH, hne⟩
            · rintro ⟨hH, hne⟩
              refine ⟨⟨Or.inr hH, hne⟩, fun eq => ?_⟩
              rw [heq_uv] at eq
              obtain ⟨j, hj, hje⟩ := hH
              have hjc : Fin.cast (List.length_map _).symm j ∈ Tc := Finset.mem_map.mpr ⟨j, hj, rfl⟩
              exact hnlc _ hjc (by
                rw [hEc_get j]
                exact (hphi_eq_iff _ _).mpr (Or.inr (hje.trans eq)))
          rw [hdel_uv] at hreach
          have hreach_uv : (fromEdgeSet H).Reachable u v := by
            rcases Sym2.eq_iff.mp heq_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hreach
            · exact hreach.symm
          obtain ⟨p, hp⟩ := hreach_uv.exists_isPath
          -- First edge `u - z` of `p` projects to an edge `⟨v⟩ - φ z` in `Ec`, and rest connects `φ z` to `⟨v⟩`!
          cases p with
          | nil => exact huv rfl
          | @cons _ z _ huz rest =>
            have hzu : z ≠ u := huz.ne.symm
            have hzv : z ≠ v := by
              intro eq; subst eq
              obtain ⟨j, hj, hje⟩ := ((fromEdgeSet_adj _).mp huz).1
              have hjc : Fin.cast (List.length_map _).symm j ∈ Tc := Finset.mem_map.mpr ⟨j, hj, rfl⟩
              exact hnlc _ hjc (by
                rw [hEc_get j]
                exact (hphi_eq_iff _ _).mpr (Or.inr hje))
            have hadj_c : (fromEdgeSet (edgeSub Ec Tc)).Adj (φ u) (φ z) := by
              refine (fromEdgeSet_adj _).mpr ⟨?_, ?_⟩
              · rw [hHc_eq]; exact ⟨u, z, ((fromEdgeSet_adj _).mp huz).1, rfl⟩
              · intro eq; rcases (hphi_eq_iff u z).mp eq with rfl | hp'
                · exact hzu rfl
                · rcases Sym2.eq_iff.mp hp' with ⟨_, rfl⟩ | ⟨h1, _⟩
                  · exact hzv rfl
                  · exact huv h1
            have hrest_c : ((fromEdgeSet (edgeSub Ec Tc)).deleteEdges {s(φ u, φ z)}).Reachable (φ z) (φ v) := by
              have hnot_uz : s(u, z) ∉ rest.edges := by
                have := hp.edges_nodup
                rw [Walk.edges_cons, List.nodup_cons] at this
                exact this.1
              have hwalk : ∀ {x y : V} (q : (fromEdgeSet H).Walk x y),
                  s(u, z) ∉ q.edges →
                  ((fromEdgeSet (edgeSub Ec Tc)).deleteEdges {s(φ u, φ z)}).Reachable (φ x) (φ y) := by
                intro x y q hnq
                induction q with
                | nil => exact .rfl
                | @cons x₁ x₂ _ hx q' ih =>
                  rw [Walk.edges_cons, List.mem_cons, not_or] at hnq
                  have hstep : ((fromEdgeSet (edgeSub Ec Tc)).deleteEdges {s(φ u, φ z)}).Reachable (φ x₁) (φ x₂) := by
                    by_cases heq_φ : φ x₁ = φ x₂
                    · rw [heq_φ]
                    · refine Adj.reachable (deleteEdges_adj.mpr ⟨(fromEdgeSet_adj _).mpr ⟨?_, heq_φ⟩, ?_⟩)
                      · rw [hHc_eq]; exact ⟨x₁, x₂, ((fromEdgeSet_adj _).mp hx).1, rfl⟩
                      · intro heq_e
                        obtain ⟨j₁, hj1, hje1⟩ := ((fromEdgeSet_adj _).mp hx).1
                        obtain ⟨j₂, hj2, hje2⟩ := ((fromEdgeSet_adj _).mp huz).1
                        have hc1 : Fin.cast (List.length_map _).symm j₁ ∈ Tc := Finset.mem_map.mpr ⟨j₁, hj1, rfl⟩
                        have hc2 : Fin.cast (List.length_map _).symm j₂ ∈ Tc := Finset.mem_map.mpr ⟨j₂, hj2, rfl⟩
                        have hp_eq : s((Ec.get (Fin.cast (List.length_map _).symm j₁)).1, (Ec.get (Fin.cast (List.length_map _).symm j₁)).2.1) =
                                     s((Ec.get (Fin.cast (List.length_map _).symm j₂)).1, (Ec.get (Fin.cast (List.length_map _).symm j₂)).2.1) := by
                          have e1 : s(φ (E.get j₁).1, φ (E.get j₁).2.1) = s(φ x₁, φ x₂) := by
                            rcases Sym2.eq_iff.mp hje1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
                            · rw [a1, a2]
                            · rw [a1, a2, Sym2.eq_swap]
                          have e2 : s(φ (E.get j₂).1, φ (E.get j₂).2.1) = s(φ u, φ z) := by
                            rcases Sym2.eq_iff.mp hje2 with ⟨a1, a2⟩ | ⟨a1, a2⟩
                            · rw [a1, a2]
                            · rw [a1, a2, Sym2.eq_swap]
                          rw [hEc_get j₁, hEc_get j₂]
                          change s(φ (E.get j₁).1, φ (E.get j₁).2.1) = s(φ (E.get j₂).1, φ (E.get j₂).2.1)
                          rw [e1, e2, heq_e]
                        have hjeq := hinjc _ hc1 _ hc2 hp_eq
                        have : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val hjeq)
                        subst this
                        exact hnq.1 (hje2.symm.trans hje1)
                  exact hstep.trans (ih hnq.2)
              exact hwalk rest hnot_uz
            have hbr := isAcyclic_iff_forall_adj_isBridge.mp hacc hadj_c
            have : φ u = φ v := by simp [φ, contractVert, huv.symm]
            rw [this] at hbr
            rw [this] at hrest_c
            exact isBridge_iff.mp hbr hrest_c.symm
        · -- Edge `s(a, b) ∈ H` projects to a bridge in `edgeSub Ec Tc`
          have hne_uv : s(a, b) ≠ s(u, v) := by
            intro eq
            obtain ⟨j, hj, hje⟩ := hmem_H
            have hjc : Fin.cast (List.length_map _).symm j ∈ Tc := Finset.mem_map.mpr ⟨j, hj, rfl⟩
            exact hnlc _ hjc (by
              rw [hEc_get j]
              exact (hphi_eq_iff _ _).mpr (Or.inr (hje.trans eq)))
          have hφ_ne : φ a ≠ φ b := fun eq => ((hphi_eq_iff a b).mp eq).elim hne_ab hne_uv
          have hadj_c : (fromEdgeSet (edgeSub Ec Tc)).Adj (φ a) (φ b) := by
            refine (fromEdgeSet_adj _).mpr ⟨?_, hφ_ne⟩
            rw [hHc_eq]; exact ⟨a, b, hmem_H, rfl⟩
          have hbr := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hacc hadj_c)
          have hproj : ∀ {x y : V} (q : ((fromEdgeSet (insert s(u, v) H)).deleteEdges {s(a, b)}).Walk x y),
              ((fromEdgeSet (edgeSub Ec Tc)).deleteEdges {s(φ a, φ b)}).Reachable (φ x) (φ y) := by
            intro x y q
            induction q with
            | nil => exact .rfl
            | @cons x₁ x₂ _ hx q' ih =>
              rw [deleteEdges_adj, fromEdgeSet_adj] at hx
              rcases Set.mem_insert_iff.mp hx.1.1 with heq_e | hH'
              · rcases Sym2.eq_iff.mp heq_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have hφeq : φ x₁ = φ x₂ := by rw [h1, h2]; simp [φ, contractVert, huv.symm]
                  rwa [hφeq]
                · have hφeq : φ x₁ = φ x₂ := by rw [h1, h2]; simp [φ, contractVert, huv.symm]
                  rwa [hφeq]
              · by_cases heq_φ : φ x₁ = φ x₂
                · rwa [heq_φ]
                · refine (Adj.reachable (deleteEdges_adj.mpr ⟨(fromEdgeSet_adj _).mpr ⟨?_, heq_φ⟩, ?_⟩)).trans ih
                  · rw [hHc_eq]; exact ⟨x₁, x₂, hH', rfl⟩
                  · intro heq_c
                    obtain ⟨j₁, hj1, hje1⟩ := hH'
                    obtain ⟨j₂, hj2, hje2⟩ := hmem_H
                    have hc1 : Fin.cast (List.length_map _).symm j₁ ∈ Tc := Finset.mem_map.mpr ⟨j₁, hj1, rfl⟩
                    have hc2 : Fin.cast (List.length_map _).symm j₂ ∈ Tc := Finset.mem_map.mpr ⟨j₂, hj2, rfl⟩
                    have hp_eq : s((Ec.get (Fin.cast (List.length_map _).symm j₁)).1, (Ec.get (Fin.cast (List.length_map _).symm j₁)).2.1) =
                                 s((Ec.get (Fin.cast (List.length_map _).symm j₂)).1, (Ec.get (Fin.cast (List.length_map _).symm j₂)).2.1) := by
                      have e1 : s(φ (E.get j₁).1, φ (E.get j₁).2.1) = s(φ x₁, φ x₂) := by
                        rcases Sym2.eq_iff.mp hje1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
                        · rw [a1, a2]
                        · rw [a1, a2, Sym2.eq_swap]
                      have e2 : s(φ (E.get j₂).1, φ (E.get j₂).2.1) = s(φ a, φ b) := by
                        rcases Sym2.eq_iff.mp hje2 with ⟨a1, a2⟩ | ⟨a1, a2⟩
                        · rw [a1, a2]
                        · rw [a1, a2, Sym2.eq_swap]
                      rw [hEc_get j₁, hEc_get j₂]
                      change s(φ (E.get j₁).1, φ (E.get j₁).2.1) = s(φ (E.get j₂).1, φ (E.get j₂).2.1)
                      rw [e1, e2, Set.mem_singleton_iff.mp heq_c]
                    have hjeq := hinjc _ hc1 _ hc2 hp_eq
                    have : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val hjeq)
                    subst this
                    exact hx.2 (by rw [Set.mem_singleton_iff]; exact hje1.symm.trans hje2)
          obtain ⟨q⟩ := hreach
          exact hbr (hproj q)
      exact ⟨hnl, hinj, hac⟩
  refine ⟨hiff, fun hfc z => ?_⟩
  have hff : isForestIdx ((u, v, w) :: E) F := hiff.mpr hfc
  obtain ⟨_, hinj, hac⟩ := hff
  rw [hF_eq] at hac ⊢
  have heq_sup : fromEdgeSet (insert s(u, v) H) = fromEdgeSet H ⊔ SimpleGraph.edge u v := by
    rw [show insert s(u, v) H = H ∪ {s(u, v)} by ext x; simp [or_comm], fromEdgeSet_union]
    rfl
  have hnot_uv : s(u, v) ∉ H := by
    rintro ⟨j, hj, hje⟩
    exact Fin.succ_ne_zero j (hinj 0 (Finset.mem_insert_self _ _) j.succ
      (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩)) hje.symm).symm
  have hsep : ¬ (fromEdgeSet H).Reachable u v := by
    intro hr
    have hac_sup := isAcyclic_sup_fromEdgeSet_iff.mp (heq_sup ▸ hac)
    rcases hac_sup.2 hr with h | h
    · exact huv h
    · exact hnot_uv ((fromEdgeSet_adj _).mp h).1
  -- Bijection between components of `insert s(u, v) H` and components of `edgeSub Ec Tc`
  refine Finset.prod_bij (fun C _ => C.subtype (fun x => x ≠ u)) ?_ ?_ ?_ ?_
  · intro C hC
    obtain ⟨x, rfl⟩ := compSets_mem_iff.mp hC
    refine compSets_mem_iff.mpr ⟨φ x, ?_⟩
    ext y
    rw [Finset.mem_subtype, mem_compOf, mem_compOf, reachable_contract_iff u v huv H hsep _ hHc_eq]
    have hreach_x : (fromEdgeSet (insert s(u, v) H)).Reachable x (φ x).val := by
      unfold φ contractVert
      by_cases hx : x = u
      · subst hx; simp only [↓reduceDIte]
        exact Adj.reachable ((fromEdgeSet_adj _).mpr ⟨Set.mem_insert _ _, huv⟩)
      · simp [hx]
    exact ⟨fun hr => hreach_x.trans hr, fun hr => hreach_x.symm.trans hr⟩
  · intro C₁ h₁ C₂ h₂ heq
    obtain ⟨x₁, rfl⟩ := compSets_mem_iff.mp h₁
    obtain ⟨x₂, rfl⟩ := compSets_mem_iff.mp h₂
    have hv1 : (φ x₁).val ∈ compOf (insert s(u, v) H) x₁ := by
      rw [mem_compOf]; unfold φ contractVert
      by_cases hx : x₁ = u
      · subst hx; simp only [↓reduceDIte]
        exact Adj.reachable ((fromEdgeSet_adj _).mpr ⟨Set.mem_insert _ _, huv⟩)
      · simp [hx]
    have hv2 : (φ x₁).val ∈ compOf (insert s(u, v) H) x₂ := by
      have : φ x₁ ∈ (compOf (insert s(u, v) H) x₁).subtype (fun x => x ≠ u) :=
        Finset.mem_subtype.mpr hv1
      rw [heq, Finset.mem_subtype] at this
      exact this
    exact compOf_eq_iff.mpr ((mem_compOf.mp hv1).trans (mem_compOf.mp hv2).symm)
  · intro D hD
    obtain ⟨y, rfl⟩ := compSets_mem_iff.mp hD
    refine ⟨compOf (insert s(u, v) H) y.val, compSets_mem_iff.mpr ⟨y.val, rfl⟩, ?_⟩
    ext q
    rw [Finset.mem_subtype, mem_compOf, mem_compOf, reachable_contract_iff u v huv H hsep _ hHc_eq]
  · intro C hC
    have huv_iff : u ∈ C ↔ v ∈ C := by
      obtain ⟨x, rfl⟩ := compSets_mem_iff.mp hC
      simp only [mem_compOf]
      have h : (fromEdgeSet (insert s(u, v) H)).Adj u v :=
        (fromEdgeSet_adj _).mpr ⟨Set.mem_insert _ _, huv⟩
      exact ⟨fun r => r.trans h.reachable, fun r => r.trans h.symm.reachable⟩
    by_cases hv : v ∈ C
    · have hu : u ∈ C := huv_iff.mpr hv
      have hsub : C = insert u (insert v ((C.erase u).erase v)) := by
        ext x; by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp [h1, h2, hu, hv]
      have h1 : u ∉ insert v ((C.erase u).erase v) := by simp [huv]
      have h2 : v ∉ (C.erase u).erase v := by simp
      rw [hsub, Finset.sum_insert h1, Finset.sum_insert h2]
      have hsub_c : (insert u (insert v ((C.erase u).erase v))).subtype (fun x => x ≠ u) =
          insert ⟨v, huv.symm⟩ (((C.erase u).erase v).subtype (fun x => x ≠ u)) := by
        ext q; simp [Subtype.ext_iff, q.prop]
      rw [hsub_c, Finset.sum_insert (by simp)]
      have hzv : contractZ u v z ⟨v, huv.symm⟩ = z u + z v := by simp [contractZ]
      rw [hzv, ← add_assoc]
      congr 1
      refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1⟩)
        (fun x hx => Finset.mem_subtype.mpr hx)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun q hq => ⟨q.val, Finset.mem_subtype.mp hq, rfl⟩)
        (fun x hx => by
          have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
          unfold contractZ; dsimp only; rw [if_neg hxv])
    · have hu : u ∉ C := fun h => hv (huv_iff.mp h)
      refine Finset.sum_bij (fun x hx => ⟨x, fun eq => hu (eq ▸ hx)⟩)
        (fun x hx => Finset.mem_subtype.mpr hx)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun q hq => ⟨q.val, Finset.mem_subtype.mp hq, rfl⟩)
        (fun x hx => by
          have hxv : x ≠ v := fun eq => hv (eq ▸ hx)
          simp [contractZ, hxv])

universe u in
/-- Exact forest-sum formula for `eval (rootedList E) z`. -/
theorem eval_rootedList_eq_idxSum {V : Type u} [Fintype V] [DecidableEq V]
    (E : List (WEdge V)) (z : V → ℂ) :
    eval (rootedList E) z =
      ∑ F : Finset (Fin E.length),
        @ite _ (isForestIdx E F) (Classical.propDecidable _)
          ((edgeWeight E F : ℂ) * ∏ C ∈ compSets (edgeSub E F), (∑ x ∈ C, z x))
          0 := by
  classical
  have main : ∀ (n : ℕ) {V : Type u} [Fintype V] [DecidableEq V] (E : List (WEdge V)) (z : V → ℂ),
      E.length = n →
      eval (rootedList E) z =
        ∑ F : Finset (Fin E.length),
          @ite _ (isForestIdx E F) (Classical.propDecidable _)
            ((edgeWeight E F : ℂ) * ∏ C ∈ compSets (edgeSub E F), (∑ x ∈ C, z x))
            0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ E z hn
      cases E with
    | nil =>
      rw [eval_rootedList]
      simp only [lapMatrix, Matrix.det_diagonal, List.length_nil]
      rw [Finset.sum_eq_single (default : Finset (Fin 0))]
      · have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
        rw [hdef]
        have hf : isForestIdx ([] : List (WEdge V)) ∅ := by
          refine ⟨fun _ h => (Finset.notMem_empty _ h).elim,
            fun _ h => (Finset.notMem_empty _ h).elim, ?_⟩
          have he : edgeSub ([] : List (WEdge V)) ∅ = ∅ := by ext e; simp [edgeSub]
          rw [he]
          intro v p hp; cases p with
          | nil => exact absurd hp (by simp)
          | cons h _ => simp at h
        rw [if_pos hf]
        have he : edgeSub ([] : List (WEdge V)) ∅ = ∅ := by ext e; simp [edgeSub]
        rw [he, compSets_empty]
        simp only [edgeWeight, Finset.prod_empty, Complex.ofReal_one, one_mul]
        rw [Finset.prod_image (fun a _ b _ h => by simpa using h)]
        refine Finset.prod_congr rfl fun v _ => by simp
      · intro F _ hF; exact (hF (Subsingleton.elim _ _)).elim
      · simp
    | cons e E =>
      rcases e with ⟨u, v, w⟩
      have hlt : E.length < n := by simp at hn; omega
      rw [eval_rootedList]
      let s0 := Finset.univ.filter (fun F : Finset (Fin (E.length + 1)) => (0 : Fin (E.length + 1)) ∉ F)
      let s1 := Finset.univ.filter (fun F : Finset (Fin (E.length + 1)) => (0 : Fin (E.length + 1)) ∈ F)
      have hpart :
          ∑ F : Finset (Fin ((u, v, w) :: E).length),
            (if isForestIdx ((u, v, w) :: E) F then
              (edgeWeight ((u, v, w) :: E) F : ℂ) * ∏ C ∈ compSets (edgeSub ((u, v, w) :: E) F), (∑ x ∈ C, z x)
            else 0) =
          (∑ F ∈ s0,
            if isForestIdx ((u, v, w) :: E) F then
              (edgeWeight ((u, v, w) :: E) F : ℂ) * ∏ C ∈ compSets (edgeSub ((u, v, w) :: E) F), (∑ x ∈ C, z x)
            else 0) +
          (∑ F ∈ s1,
            if isForestIdx ((u, v, w) :: E) F then
              (edgeWeight ((u, v, w) :: E) F : ℂ) * ∏ C ∈ compSets (edgeSub ((u, v, w) :: E) F), (∑ x ∈ C, z x)
            else 0) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun F : Finset (Fin (E.length + 1)) => (0 : Fin (E.length + 1)) ∈ F) _).symm.trans (add_comm _ _)
      have h0eq :
          ∑ F ∈ s0,
            (if isForestIdx ((u, v, w) :: E) F then
              (edgeWeight ((u, v, w) :: E) F : ℂ) * ∏ C ∈ compSets (edgeSub ((u, v, w) :: E) F), (∑ x ∈ C, z x)
            else 0) =
          (lapMatrix E z).det := by
        rw [← eval_rootedList E z, ih E.length hlt E z rfl]
        refine Finset.sum_bij (fun F _ => F.preimage Fin.succ (Fin.succ_injective _).injOn)
          (fun _ _ => Finset.mem_univ _)
          (fun F₁ h₁ F₂ h₂ heq => by
            ext i; refine Fin.cases ?_ ?_ i
            · simp [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
            · intro j; simpa using Finset.ext_iff.mp heq j)
          (fun T _ => ⟨T.map ⟨Fin.succ, Fin.succ_injective _⟩, by simp [s0], by ext j; simp⟩)
          (fun F hF => by
            have h0 : (0 : Fin (E.length + 1)) ∉ F := (Finset.mem_filter.mp hF).2
            let T := F.preimage Fin.succ (Fin.succ_injective _).injOn
            have hmap : T.map ⟨Fin.succ, Fin.succ_injective _⟩ = F := by
              ext i; refine Fin.cases ?_ ?_ i
              · simp [T, h0]
              · intro j; simp [T]
            have hsub : edgeSub ((u, v, w) :: E) F = edgeSub E T := by
              ext x; simp only [edgeSub, Set.mem_ofPred_eq, ← hmap, Finset.mem_map,
                Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩
              · rintro ⟨j, hj, rfl⟩; exact ⟨j.succ, ⟨j, hj, rfl⟩, rfl⟩
            have hwt : edgeWeight ((u, v, w) :: E) F = edgeWeight E T := by
              rw [edgeWeight, ← hmap, Finset.prod_map]; rfl
            have hfi : isForestIdx ((u, v, w) :: E) F ↔ isForestIdx E T := by
              unfold isForestIdx
              rw [hsub, ← hmap]
              simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨a, b, c⟩
                refine ⟨fun j hj => a j.succ ⟨j, hj, rfl⟩,
                  fun j₁ h1 j₂ h2 he => Fin.succ_injective _ (b j₁.succ ⟨j₁, h1, rfl⟩ j₂.succ ⟨j₂, h2, rfl⟩ he), c⟩
              · rintro ⟨a, b, c⟩
                refine ⟨?_, ?_, c⟩
                · rintro _ ⟨j, hj, rfl⟩; exact a j hj
                · rintro _ ⟨j₁, h1, rfl⟩ _ ⟨j₂, h2, rfl⟩ he; exact congrArg Fin.succ (b j₁ h1 j₂ h2 he)
            rw [hsub, hwt, hfi])
      rw [hpart, h0eq]
      by_cases huv : u = v
      · subst huv
        rw [lapMatrix_loop]
        have hzero :
            ∑ F ∈ s1,
              (if isForestIdx ((u, u, w) :: E) F then
                (edgeWeight ((u, u, w) :: E) F : ℂ) * ∏ C ∈ compSets (edgeSub ((u, u, w) :: E) F), (∑ x ∈ C, z x)
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun F hF => ?_
          rw [if_neg]
          intro hf
          exact hf.1 0 (Finset.mem_filter.mp hF).2 rfl
        rw [hzero, add_zero]
      · rw [det_lapMatrix_cons u v huv w E z]
        congr 1
        let Ec := E.map (contractEdge u v huv)
        have hlt_c : Ec.length < n := by simpa [Ec, List.length_map] using hlt
        rw [← eval_rootedList Ec (contractZ u v z), ih Ec.length hlt_c Ec (contractZ u v z) rfl,
          Finset.mul_sum]
        let embC : Fin E.length ↪ Fin Ec.length :=
          ⟨Fin.cast (List.length_map _).symm, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        let embC' : Fin Ec.length ↪ Fin E.length :=
          ⟨Fin.cast (List.length_map _), fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        symm
        refine Finset.sum_bij
          (fun F _ => (F.preimage Fin.succ (Fin.succ_injective _).injOn).map embC)
          (fun _ _ => Finset.mem_univ _)
          (fun F₁ h₁ F₂ h₂ heq => by
            ext i; refine Fin.cases ?_ ?_ i
            · simp [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
            · intro j
              have hm := Finset.ext_iff.mp heq (embC j)
              simp only [Finset.mem_map, Finset.mem_preimage] at hm
              constructor
              · intro h1
                have := hm.mp (by exact ⟨j, h1, rfl⟩)
                obtain ⟨a, ha, hae⟩ := this
                have : a = j := embC.injective hae
                exact this ▸ ha
              · intro h2
                have := hm.mpr (by exact ⟨j, h2, rfl⟩)
                obtain ⟨a, ha, hae⟩ := this
                have : a = j := embC.injective hae
                exact this ▸ ha)
          (fun Tc _ => by
            let T : Finset (Fin E.length) := Tc.map embC'
            refine ⟨insert 0 (T.map ⟨Fin.succ, Fin.succ_injective _⟩), by simp [s1], ?_⟩
            ext i
            have hmem (j : Fin Ec.length) :
                j ∈ ((insert (0 : Fin (E.length + 1)) (T.map ⟨Fin.succ, Fin.succ_injective _⟩)).preimage
                  Fin.succ (Fin.succ_injective _).injOn).map embC ↔ j ∈ Tc := by
              simp only [T, Finset.mem_map, Finset.mem_preimage, Finset.mem_insert,
                Function.Embedding.coeFn_mk, Fin.succ_ne_zero, false_or]
              constructor
              · rintro ⟨a, ⟨b, ⟨c, hc, hcb⟩, hba⟩, haj⟩
                have h1 : c.val = b.val := congrArg Fin.val hcb
                have h2 : b.val = a.val := by simpa using congrArg Fin.val hba
                have h3 : a.val = j.val := congrArg Fin.val haj
                have hci : c = j := Fin.ext (by omega)
                exact hci ▸ hc
              · intro hj
                refine ⟨embC' j, ⟨embC' j, ⟨j, hj, rfl⟩, rfl⟩, ?_⟩
                exact Fin.ext rfl
            exact hmem i)
          (fun F hF => by
            have h0 : (0 : Fin (E.length + 1)) ∈ F := (Finset.mem_filter.mp hF).2
            let T := F.preimage Fin.succ (Fin.succ_injective _).injOn
            have hmap : insert 0 (T.map ⟨Fin.succ, Fin.succ_injective _⟩) = F := by
              ext i; refine Fin.cases ?_ ?_ i
              · simp [T, h0]
              · intro j; simp [T]
            have hstep := contract_forest_step u v huv w E T
            dsimp only at hstep
            rw [hmap] at hstep
            have hwt : edgeWeight ((u, v, w) :: E) F = w * edgeWeight Ec (T.map embC) := by
              have h0not : (0 : Fin (E.length + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective _⟩ := by simp
              unfold edgeWeight
              rw [← hmap]
              have hins := Finset.prod_insert (f := fun i : Fin (E.length + 1) => (((u, v, w) :: E).get i).2.2) h0not
              refine hins.trans ?_
              rw [Finset.prod_map]
              congr 1
              rw [Finset.prod_map]
              refine Finset.prod_congr rfl fun j _ => ?_
              simp only [Ec, embC, contractEdge, Function.Embedding.coeFn_mk,
                List.get_eq_getElem, List.getElem_map, Fin.val_succ,
                List.getElem_cons_succ]
              rfl
            by_cases hf : isForestIdx Ec (T.map embC)
            · rw [if_pos (hstep.1.mpr hf), if_pos hf, hwt, hstep.2 hf z]
              push_cast; ring
            · rw [if_neg (fun h => hf (hstep.1.mp h)), if_neg hf, mul_zero])
  exact main E.length E z rfl

end ForestCorrespondence

end ForestStability
