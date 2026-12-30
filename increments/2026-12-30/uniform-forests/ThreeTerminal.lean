import ForestPoly

/-!
# Spanning-forest partition stability and the universal 3-terminal inequality

Completes the chain:
1. `rootedList_eq_forestSum`: `rootedList E` equals the explicit sum over
   index-forests of `E` of `(∏_{i ∈ F} w_i) · ∏_{C ∈ cc(F)} (∑_{v ∈ C} z_v)`.
2. `isStable_forestPoly`: for any loop-free, duplicate-free weighted edge list `E`
   with nonnegative weights,
     `P_E(z) = ∑_{F ∈ forests E} (∏_{e ∈ F} w_e) · ∏_{C ∈ cc(F)} (1 + ∑_{v ∈ C} z_v)`
   is real stable (`IsStable`).
3. `threeTerminal_ineq`: for any three distinct terminals `a, b, h : V` and
   normalized partition masses `1, A, l₁, l₂, T` (`L = l₁ + l₂`, `g = T - A*L - l₁*l₂`),
     `g^2 + (A*L + l₁*l₂)*g ≤ A*l₁*l₂`.

Prepared by Liuning Peng (@Magicalliuning) with Antigravity.
Method follows the optional-mark real-stability proof credited in
D. Titov (physics-commons #1068) and S. Schubr (Zenodo 25646400).
-/

namespace ForestStability

open SimpleGraph

section OperatorIdentities
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma pderiv_comm (i j : V) (P : MPoly V) : pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  funext S
  simp only [pderiv]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · by_cases hij : i = j
    · subst hij; simp [hi]
    · have hj' : j ∉ insert i S := by simp [Ne.symm hij, hj]
      have hi' : i ∉ insert j S := by simp [hij, hi]
      simp [hi, hj, hi', hj', Finset.insert_comm i j]

omit [Fintype V] in
lemma pderiv_self (i : V) (P : MPoly V) : pderiv i (pderiv i P) = 0 := by
  funext S
  simp only [pderiv, Pi.zero_apply]
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi]

omit [Fintype V] in
lemma pderiv_zero (i : V) : pderiv i (0 : MPoly V) = 0 := by
  funext S; simp [pderiv]

omit [Fintype V] in
lemma pderiv_add (i : V) (P Q : MPoly V) :
    pderiv i (fun S => P S + Q S) = fun S => pderiv i P S + pderiv i Q S := by
  funext S; by_cases hi : i ∈ S <;> simp [pderiv, hi]

omit [Fintype V] in
lemma pderiv_smul (i : V) (c : ℝ) (P : MPoly V) :
    pderiv i (fun S => c * P S) = fun S => c * pderiv i P S := by
  funext S; by_cases hi : i ∈ S <;> simp [pderiv, hi]

omit [Fintype V] in
lemma pderiv_sum {ι : Type*} (s : Finset ι) (i : V) (f : ι → MPoly V) :
    pderiv i (fun S => ∑ k ∈ s, f k S) = fun S => ∑ k ∈ s, pderiv i (f k) S := by
  funext S
  by_cases hi : i ∈ S
  · simp [pderiv, hi]
  · simp [pderiv, hi]

omit [Fintype V] in
lemma bond_add (w : ℝ) (i j : V) (P Q : MPoly V) :
    bond w i j (fun S => P S + Q S) = fun S => bond w i j P S + bond w i j Q S := by
  funext S; simp [bond, pderiv_add]; ring

omit [Fintype V] in
lemma bond_smul (w c : ℝ) (i j : V) (P : MPoly V) :
    bond w i j (fun S => c * P S) = fun S => c * bond w i j P S := by
  funext S; simp [bond, pderiv_smul]; ring

omit [Fintype V] in
lemma bondAll_sum {ι : Type*} (s : Finset ι) (E : List (WEdge V)) (f : ι → MPoly V) :
    bondAll E (fun S => ∑ k ∈ s, f k S) = fun S => ∑ k ∈ s, bondAll E (f k) S := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change bond e.2.2 e.1 e.2.1 (bondAll E (fun S => ∑ k ∈ s, f k S)) =
      fun S => ∑ k ∈ s, bond e.2.2 e.1 e.2.1 (bondAll E (f k)) S
    rw [ih]
    funext S
    simp only [bond, pderiv_sum, Finset.mul_sum, Finset.sum_sub_distrib]

omit [Fintype V] in
lemma bondAll_smul (E : List (WEdge V)) (c : ℝ) (P : MPoly V) :
    bondAll E (fun S => c * P S) = fun S => c * bondAll E P S := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change bond e.2.2 e.1 e.2.1 (bondAll E (fun S => c * P S)) =
      fun S => c * bond e.2.2 e.1 e.2.1 (bondAll E P) S
    rw [ih, bond_smul]

/-- Apply `∂_u ∂_v` to a single `compMPoly c cs` when `cs` covers `u` and `v`. -/
lemma pderiv_edge_compMPoly (c : Finset V → ℝ) {cs : Finset (Finset V)}
    (hdisj : (cs : Set (Finset V)).Pairwise Disjoint)
    {u v : V} {Cu Cv : Finset V} (hCu : Cu ∈ cs) (hCv : Cv ∈ cs)
    (hu : u ∈ Cu) (hv : v ∈ Cv) :
    pderiv u (pderiv v (compMPoly c cs)) =
      if Cu = Cv then 0 else compMPoly c ((cs.erase Cu).erase Cv) := by
  classical
  have mem_unique {w : V} {Cw C : Finset V} (hCw : Cw ∈ cs) (hC : C ∈ cs)
      (hw1 : w ∈ Cw) (hw2 : w ∈ C) : C = Cw := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hC hCw hne) hw2 hw1
  funext S
  by_cases hsame : Cu = Cv
  · subst hsame
    rw [if_pos rfl, Pi.zero_apply]
    simp only [pderiv]
    by_cases huS : u ∈ S
    · simp [huS]
    · simp only [huS, ↓reduceIte]
      by_cases hvS : v ∈ insert u S
      · simp [hvS]
      · simp only [hvS, ↓reduceIte]
        have huv : u ≠ v := fun eq => hvS (eq ▸ Finset.mem_insert_self u S)
        have hvS' : v ∉ S := fun hm => hvS (Finset.mem_insert_of_mem hm)
        have h2 : 2 ≤ (insert v (insert u S) ∩ Cu).card := by
          refine Finset.one_lt_card.mpr ⟨u, ?_, v, ?_, huv⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hu⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hv⟩
        unfold compMPoly
        rw [if_neg (by intro hg; have := hg.1 Cu hCu; omega)]
  · rw [if_neg hsame]
    have huv : u ≠ v := fun eq => hsame (by
      exact (mem_unique hCu hCv hu (eq.symm ▸ hv)).symm)
    have hdj : Disjoint Cu Cv := hdisj hCu hCv hsame
    have hu_not_Cv : u ∉ Cv := Finset.disjoint_left.mp hdj hu
    have hv_not_Cu : v ∉ Cu := Finset.disjoint_left.mp hdj.symm hv
    let cs' := (cs.erase Cu).erase Cv
    have hCv' : Cv ∈ cs.erase Cu := Finset.mem_erase.mpr ⟨Ne.symm hsame, hCv⟩
    have hmem_cs' (C : Finset V) : C ∈ cs' ↔ C ∈ cs ∧ C ≠ Cu ∧ C ≠ Cv := by
      simp only [cs', Finset.mem_erase]; tauto
    by_cases huS : u ∈ S
    · simp only [pderiv, huS, ↓reduceIte]
      unfold compMPoly
      rw [if_neg]
      intro ⟨_, hsub⟩
      have hmem := hsub huS
      obtain ⟨C, hC, huC⟩ := Finset.mem_biUnion.mp hmem
      have hCeq : C = Cu := mem_unique hCu (hmem_cs' C |>.mp hC).1 hu huC
      exact (hmem_cs' C |>.mp hC).2.1 hCeq
    · by_cases hvS : v ∈ S
      · have hv_ins : v ∈ insert u S := Finset.mem_insert_of_mem hvS
        simp only [pderiv, huS, ↓reduceIte, hv_ins]
        unfold compMPoly
        rw [if_neg]
        intro ⟨_, hsub⟩
        have hmem := hsub hvS
        obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hmem
        have hCeq : C = Cv := mem_unique hCv (hmem_cs' C |>.mp hC).1 hv hvC
        exact (hmem_cs' C |>.mp hC).2.2 hCeq
      · have hv_ins : v ∉ insert u S := by simp [Ne.symm huv, hvS]
        simp only [pderiv, huS, ↓reduceIte, hv_ins]
        let T := insert v (insert u S)
        have hTu : T ∩ Cu = insert u (S ∩ Cu) := by
          ext x; simp only [T, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | hx, hC⟩
            · exact (hv_not_Cu hC).elim
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hC⟩
          · rintro (rfl | ⟨hx, hC⟩)
            · exact ⟨Or.inr (Or.inl rfl), hu⟩
            · exact ⟨Or.inr (Or.inr hx), hC⟩
        have hTv : T ∩ Cv = insert v (S ∩ Cv) := by
          ext x; simp only [T, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | hx, hC⟩
            · exact Or.inl rfl
            · exact (hu_not_Cv hC).elim
            · exact Or.inr ⟨hx, hC⟩
          · rintro (rfl | ⟨hx, hC⟩)
            · exact ⟨Or.inl rfl, hv⟩
            · exact ⟨Or.inr (Or.inr hx), hC⟩
        have hTC (C : Finset V) (hC : C ∈ cs') : T ∩ C = S ∩ C := by
          have ⟨hCcs, hneCu, hneCv⟩ := (hmem_cs' C).mp hC
          have huC : u ∉ C := fun hm => hneCu (mem_unique hCu hCcs hu hm)
          have hvC : v ∉ C := fun hm => hneCv (mem_unique hCv hCcs hv hm)
          ext x; simp only [T, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | hx, hxC⟩
            · exact (hvC hxC).elim
            · exact (huC hxC).elim
            · exact ⟨hx, hxC⟩
          · rintro ⟨hx, hxC⟩; exact ⟨Or.inr (Or.inr hx), hxC⟩
        have hgood_iff :
            ((∀ C ∈ cs, (T ∩ C).card ≤ 1) ∧ T ⊆ cs.biUnion id) ↔
            ((∀ C ∈ cs', (S ∩ C).card ≤ 1) ∧ S ⊆ cs'.biUnion id) := by
          constructor
          · rintro ⟨hcard, hsub⟩
            refine ⟨fun C hC => by rw [← hTC C hC]; exact hcard C (hmem_cs' C |>.mp hC).1, ?_⟩
            intro x hx
            have hxT : x ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
            obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp (hsub hxT)
            have hneCu : C ≠ Cu := by
              intro hCeq; subst C
              have h1 := hcard Cu hCu
              rw [hTu, Finset.card_insert_of_notMem (by simp [huS])] at h1
              have hpos : 0 < (S ∩ Cu).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxC⟩⟩
              omega
            have hneCv : C ≠ Cv := by
              intro hCeq; subst C
              have h1 := hcard Cv hCv
              rw [hTv, Finset.card_insert_of_notMem (by simp [hvS])] at h1
              have hpos : 0 < (S ∩ Cv).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxC⟩⟩
              omega
            exact Finset.mem_biUnion.mpr ⟨C, (hmem_cs' C).mpr ⟨hC, hneCu, hneCv⟩, hxC⟩
          · rintro ⟨hcard, hsub⟩
            have hSu : S ∩ Cu = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
              obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp (hsub (Finset.mem_inter.mp hx).1)
              have hCeq : C = Cu := mem_unique hCu (hmem_cs' C |>.mp hC).1 (Finset.mem_inter.mp hx).2 hxC
              exact (hmem_cs' C |>.mp hC).2.1 hCeq
            have hSv : S ∩ Cv = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
              obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp (hsub (Finset.mem_inter.mp hx).1)
              have hCeq : C = Cv := mem_unique hCv (hmem_cs' C |>.mp hC).1 (Finset.mem_inter.mp hx).2 hxC
              exact (hmem_cs' C |>.mp hC).2.2 hCeq
            refine ⟨?_, ?_⟩
            · intro C hC
              by_cases h1 : C = Cu
              · rw [h1, hTu, hSu]; simp
              by_cases h2 : C = Cv
              · rw [h2, hTv, hSv]; simp
              rw [hTC C ((hmem_cs' C).mpr ⟨hC, h1, h2⟩)]
              exact hcard C ((hmem_cs' C).mpr ⟨hC, h1, h2⟩)
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact Finset.mem_biUnion.mpr ⟨Cv, hCv, hv⟩
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact Finset.mem_biUnion.mpr ⟨Cu, hCu, hu⟩
              obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp (hsub hx)
              exact Finset.mem_biUnion.mpr ⟨C, (hmem_cs' C).mp hC |>.1, hxC⟩
        unfold compMPoly
        by_cases hg : (∀ C ∈ cs', (S ∩ C).card ≤ 1) ∧ S ⊆ cs'.biUnion id
        · rw [if_pos (hgood_iff.mpr hg), if_pos hg]
          have hSu : S ∩ Cu = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
            obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp (hg.2 (Finset.mem_inter.mp hx).1)
            exact (hmem_cs' C |>.mp hC).2.1 (mem_unique hCu (hmem_cs' C |>.mp hC).1 (Finset.mem_inter.mp hx).2 hxC)
          have hSv : S ∩ Cv = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
            obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp (hg.2 (Finset.mem_inter.mp hx).1)
            exact (hmem_cs' C |>.mp hC).2.2 (mem_unique hCv (hmem_cs' C |>.mp hC).1 (Finset.mem_inter.mp hx).2 hxC)
          rw [← Finset.mul_prod_erase cs _ hCu, if_neg (by rw [hTu]; exact Finset.insert_ne_empty u _), one_mul,
            ← Finset.mul_prod_erase (cs.erase Cu) _ hCv', if_neg (by rw [hTv]; exact Finset.insert_ne_empty v _), one_mul]
          refine Finset.prod_congr rfl fun C hC => ?_
          rw [hTC C hC]
        · rw [if_neg (fun h => hg (hgood_iff.mp h)), if_neg hg]

/-- Apply a list of edge derivatives `∂_u ∂_v` to `P`. -/
def pderivEdges (L : List (WEdge V)) (P : MPoly V) : MPoly V :=
  L.foldr (fun e Q => pderiv e.1 (pderiv e.2.1 Q)) P

omit [Fintype V] in
lemma pderivEdges_zero (L : List (WEdge V)) : pderivEdges L (0 : MPoly V) = 0 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [pderivEdges, List.foldr_cons]
    change pderiv e.1 (pderiv e.2.1 (pderivEdges L 0)) = 0
    rw [ih, pderiv_zero, pderiv_zero]

/-- Expansion of `bondAll E P` as a signed sum over all sublists/subsets `T` of `E`. -/
lemma bondAll_eq_sum (E : List (WEdge V)) (P : MPoly V) :
    bondAll E P = fun S =>
      ∑ T : Finset (Fin E.length),
        (-1 : ℝ) ^ T.card * (∏ i ∈ T, (E.get i).2.2) *
          pderivEdges ((List.finRange E.length).filter (· ∈ T) |>.map E.get) P S := by
  induction E generalizing P with
  | nil =>
    funext S
    simp only [bondAll, List.foldr_nil, pderivEdges, List.length_nil, List.finRange_zero,
      List.filter_nil, List.map_nil]
    rw [Finset.sum_eq_single default]
    · simp [show (default : Finset (Fin 0)) = ∅ from Subsingleton.elim _ _]
    · intro T _ hT; exact (hT (Subsingleton.elim _ _)).elim
    · simp
  | cons e E ih =>
    have hsplit :
        ∀ S : Finset V,
          ∑ T : Finset (Fin (E.length + 1)),
            (-1 : ℝ) ^ T.card * (∏ i ∈ T, ((e :: E).get i).2.2) *
              pderivEdges (((List.finRange (E.length + 1)).filter (· ∈ T)).map (e :: E).get) P S =
          (∑ T : Finset (Fin E.length),
            (-1 : ℝ) ^ T.card * (∏ i ∈ T, (E.get i).2.2) *
              pderivEdges (((List.finRange E.length).filter (· ∈ T)).map E.get) P S) -
          e.2.2 * pderiv e.1 (pderiv e.2.1 (fun S' =>
            ∑ T : Finset (Fin E.length),
              (-1 : ℝ) ^ T.card * (∏ i ∈ T, (E.get i).2.2) *
                pderivEdges (((List.finRange E.length).filter (· ∈ T)).map E.get) P S')) S := by
      intro S
      let s0 := Finset.univ.filter (fun T : Finset (Fin (E.length + 1)) => (0 : Fin (E.length + 1)) ∉ T)
      let s1 := Finset.univ.filter (fun T : Finset (Fin (E.length + 1)) => (0 : Fin (E.length + 1)) ∈ T)
      have hpart :
          ∑ T : Finset (Fin (E.length + 1)),
            (-1 : ℝ) ^ T.card * (∏ i ∈ T, ((e :: E).get i).2.2) *
              pderivEdges (((List.finRange (E.length + 1)).filter (· ∈ T)).map (e :: E).get) P S =
          (∑ T ∈ s0, (-1 : ℝ) ^ T.card * (∏ i ∈ T, ((e :: E).get i).2.2) *
              pderivEdges (((List.finRange (E.length + 1)).filter (· ∈ T)).map (e :: E).get) P S) +
          (∑ T ∈ s1, (-1 : ℝ) ^ T.card * (∏ i ∈ T, ((e :: E).get i).2.2) *
              pderivEdges (((List.finRange (E.length + 1)).filter (· ∈ T)).map (e :: E).get) P S) := by
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun T : Finset (Fin (E.length + 1)) => (0 : Fin (E.length + 1)) ∈ T) _).symm.trans (add_comm _ _)
      have hfilter_tail (T : Finset (Fin (E.length + 1))) (h0 : (0 : Fin (E.length + 1)) ∉ T) :
          ((List.finRange (E.length + 1)).filter (· ∈ T)).map (e :: E).get =
          ((List.finRange E.length).filter (· ∈ T.preimage Fin.succ (Fin.succ_injective _).injOn)).map E.get := by
        rw [List.finRange_succ, List.filter_cons, if_neg (by simpa using h0)]
        simp [List.filter_map, List.map_map, Function.comp_def]
      have hfilter_head (T : Finset (Fin (E.length + 1))) (h0 : (0 : Fin (E.length + 1)) ∈ T) :
          ((List.finRange (E.length + 1)).filter (· ∈ T)).map (e :: E).get =
          e :: ((List.finRange E.length).filter (· ∈ T.preimage Fin.succ (Fin.succ_injective _).injOn)).map E.get := by
        rw [List.finRange_succ, List.filter_cons, if_pos (by simpa using h0), List.map_cons]
        simp [List.filter_map, List.map_map, Function.comp_def]
      have h0eq :
          ∑ T ∈ s0, (-1 : ℝ) ^ T.card * (∏ i ∈ T, ((e :: E).get i).2.2) *
              pderivEdges (((List.finRange (E.length + 1)).filter (· ∈ T)).map (e :: E).get) P S =
          ∑ T' : Finset (Fin E.length),
            (-1 : ℝ) ^ T'.card * (∏ i ∈ T', (E.get i).2.2) *
              pderivEdges (((List.finRange E.length).filter (· ∈ T')).map E.get) P S := by
        refine Finset.sum_bij (fun T _ => T.preimage Fin.succ (Fin.succ_injective _).injOn)
          (fun _ _ => Finset.mem_univ _)
          (fun T₁ h₁ T₂ h₂ heq => by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
            · intro j
              have := Finset.ext_iff.mp heq j
              simpa using this)
          (fun T' _ => by
            refine ⟨T'.map ⟨Fin.succ, Fin.succ_injective _⟩, by simp [s0], ?_⟩
            ext j; simp)
          (fun T hT => by
            have h0 : (0 : Fin (E.length + 1)) ∉ T := (Finset.mem_filter.mp hT).2
            let T' := T.preimage Fin.succ (Fin.succ_injective _).injOn
            have hmap : T'.map ⟨Fin.succ, Fin.succ_injective _⟩ = T := by
              ext i
              refine Fin.cases ?_ ?_ i
              · simp [T', h0]
              · intro j; simp [T']
            have hcard : T.card = T'.card := by rw [← hmap, Finset.card_map]
            have hprod : ∏ i ∈ T, ((e :: E).get i).2.2 = ∏ j ∈ T', (E.get j).2.2 := by
              rw [← hmap, Finset.prod_map]; rfl
            rw [hcard, hprod, hfilter_tail T h0])
      have h1eq :
          ∑ T ∈ s1, (-1 : ℝ) ^ T.card * (∏ i ∈ T, ((e :: E).get i).2.2) *
              pderivEdges (((List.finRange (E.length + 1)).filter (· ∈ T)).map (e :: E).get) P S =
          -(e.2.2 * pderiv e.1 (pderiv e.2.1 (fun S' =>
            ∑ T' : Finset (Fin E.length),
              (-1 : ℝ) ^ T'.card * (∏ i ∈ T', (E.get i).2.2) *
                pderivEdges (((List.finRange E.length).filter (· ∈ T')).map E.get) P S')) S) := by
        rw [pderiv_sum, pderiv_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun T _ => T.preimage Fin.succ (Fin.succ_injective _).injOn)
          (fun _ _ => Finset.mem_univ _)
          (fun T₁ h₁ T₂ h₂ heq => by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
            · intro j
              have := Finset.ext_iff.mp heq j
              simpa using this)
          (fun T' _ => by
            refine ⟨insert 0 (T'.map ⟨Fin.succ, Fin.succ_injective _⟩), by simp [s1], ?_⟩
            ext j; simp)
          (fun T hT => by
            have h0 : (0 : Fin (E.length + 1)) ∈ T := (Finset.mem_filter.mp hT).2
            let T' := T.preimage Fin.succ (Fin.succ_injective _).injOn
            have hmap : insert 0 (T'.map ⟨Fin.succ, Fin.succ_injective _⟩) = T := by
              ext i
              refine Fin.cases ?_ ?_ i
              · simp [T', h0]
              · intro j; simp [T']
            have h0not : (0 : Fin (E.length + 1)) ∉ T'.map ⟨Fin.succ, Fin.succ_injective _⟩ := by simp
            have hcard : T.card = T'.card + 1 := by
              rw [← hmap, Finset.card_insert_of_notMem h0not, Finset.card_map]
            have hprod : ∏ i ∈ T, ((e :: E).get i).2.2 = e.2.2 * ∏ j ∈ T', (E.get j).2.2 := by
              rw [← hmap, Finset.prod_insert h0not, Finset.prod_map]; rfl
            rw [hcard, hprod, hfilter_head T h0, pow_succ]
            simp only [pderivEdges, List.foldr_cons, pderiv_smul]
            ring)
      rw [hpart, h0eq, h1eq, sub_eq_add_neg]
    change bond e.2.2 e.1 e.2.1 (bondAll E P) = _
    rw [ih]
    funext S
    simp only [bond]
    exact (hsplit S).symm

/-- Euler characteristic of a forest: on each connected component `C`, `|E(C)| + 1 = |C|`. -/
lemma forest_component_edges_card (F : Finset (Sym2 V))
    (hloop : ∀ e ∈ F, ¬ e.IsDiag) (hac : (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic)
    {C : Finset V} (hC : C ∈ compSets (F : Set (Sym2 V))) :
    (F.filter fun e => ∀ x ∈ e, x ∈ C).card + 1 = C.card := by
  classical
  induction F using Finset.induction_on generalizing C with
  | empty =>
    rw [Finset.coe_empty, compSets_empty] at hC
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC
    simp
  | @insert e F he ih =>
    have hloopF : ∀ e' ∈ F, ¬ e'.IsDiag := fun e' h => hloop e' (Finset.mem_insert_of_mem h)
    have hsub : (F : Set (Sym2 V)) ⊆ (insert e F : Finset (Sym2 V)) := by
      intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)
    have hacF : (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic := hac.anti (fromEdgeSet_mono hsub)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa using hloop s(u, v) (Finset.mem_insert_self _ _)
      have hsep : ¬ (fromEdgeSet (F : Set (Sym2 V))).Reachable u v := by
        intro hr
        have hF_le : fromEdgeSet (F : Set (Sym2 V)) ≤ fromEdgeSet (insert s(u, v) F : Finset (Sym2 V)) :=
          fromEdgeSet_mono hsub
        have hnot_mem : s(u, v) ∉ (F : Set (Sym2 V)) := he
        have heq_sup : fromEdgeSet (insert s(u, v) F : Finset (Sym2 V)) =
            fromEdgeSet (F : Set (Sym2 V)) ⊔ SimpleGraph.edge u v := by
          rw [Finset.coe_insert, show insert s(u, v) (F : Set (Sym2 V)) = (F : Set (Sym2 V)) ∪ {s(u, v)}
            by ext x; simp [or_comm], fromEdgeSet_union]
          rfl
        have hac' : (fromEdgeSet (F : Set (Sym2 V)) ⊔ SimpleGraph.edge u v).IsAcyclic :=
          heq_sup ▸ hac
        rw [isAcyclic_sup_fromEdgeSet_iff] at hac'
        have hna : ¬ (fromEdgeSet (F : Set (Sym2 V))).Adj u v := by
          simp [fromEdgeSet_adj, hnot_mem]
        rcases hac'.2 hr with rfl | hadj
        · exact huv rfl
        · exact hna hadj
      have hcs : compSets (insert s(u, v) F : Finset (Sym2 V)) =
          insert (compOf (F : Set (Sym2 V)) u ∪ compOf (F : Set (Sym2 V)) v)
            (((compSets (F : Set (Sym2 V))).erase (compOf (F : Set (Sym2 V)) u)).erase
              (compOf (F : Set (Sym2 V)) v)) := by
        rw [Finset.coe_insert]
        exact compSets_insert_disjoint (F : Set (Sym2 V)) huv hsep
      rw [hcs] at hC
      let Cu := compOf (F : Set (Sym2 V)) u
      let Cv := compOf (F : Set (Sym2 V)) v
      have hCu_ne_Cv : Cu ≠ Cv := fun eq => hsep (compOf_eq_iff.mp eq)
      have hdj : Disjoint Cu Cv :=
        compSets_pairwise_disjoint _ (compSets_mem_iff.mpr ⟨u, rfl⟩)
          (compSets_mem_iff.mpr ⟨v, rfl⟩) hCu_ne_Cv
      rcases Finset.mem_insert.mp hC with rfl | hC'
      · have hiu := ih hloopF hacF (compSets_mem_iff.mpr ⟨u, rfl⟩)
        have hiv := ih hloopF hacF (compSets_mem_iff.mpr ⟨v, rfl⟩)
        have hfilt_eq :
            (insert s(u, v) F).filter (fun e' => ∀ x ∈ e', x ∈ Cu ∪ Cv) =
            insert s(u, v) ((F.filter fun e' => ∀ x ∈ e', x ∈ Cu) ∪ (F.filter fun e' => ∀ x ∈ e', x ∈ Cv)) := by
          ext e'
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro ⟨rfl | hF', hall⟩
            · exact Or.inl rfl
            · right
              induction e' using Sym2.ind with
              | _ a b =>
                have ha := hall a (Sym2.mem_mk_left _ _)
                have hb := hall b (Sym2.mem_mk_right _ _)
                have hab : a ≠ b := by simpa using hloopF s(a, b) hF'
                have hadj : (fromEdgeSet (F : Set (Sym2 V))).Adj a b :=
                  (fromEdgeSet_adj _).mpr ⟨hF', hab⟩
                rcases ha with hau | hav
                · left; refine ⟨hF', fun x hx => ?_⟩
                  rcases Sym2.mem_iff.mp hx with rfl | rfl
                  · exact hau
                  · exact mem_compOf.mpr ((mem_compOf.mp hau).trans hadj.reachable)
                · right; refine ⟨hF', fun x hx => ?_⟩
                  rcases Sym2.mem_iff.mp hx with rfl | rfl
                  · exact hav
                  · exact mem_compOf.mpr ((mem_compOf.mp hav).trans hadj.reachable)
          · rintro (rfl | ⟨hF', hall⟩ | ⟨hF', hall⟩)
            · refine ⟨Or.inl rfl, fun x hx => ?_⟩
              rcases Sym2.mem_iff.mp hx with rfl | rfl
              · exact Or.inl (self_mem_compOf _ _)
              · exact Or.inr (self_mem_compOf _ _)
            · exact ⟨Or.inr hF', fun x hx => Or.inl (hall x hx)⟩
            · exact ⟨Or.inr hF', fun x hx => Or.inr (hall x hx)⟩
        have hdjE : Disjoint (F.filter fun e' => ∀ x ∈ e', x ∈ Cu) (F.filter fun e' => ∀ x ∈ e', x ∈ Cv) := by
          refine Finset.disjoint_left.mpr fun e' h1 h2 => ?_
          induction e' using Sym2.ind with
          | _ a b =>
            exact Finset.disjoint_left.mp hdj
              ((Finset.mem_filter.mp h1).2 a (Sym2.mem_mk_left _ _))
              ((Finset.mem_filter.mp h2).2 a (Sym2.mem_mk_left _ _))
        have hnotmem_e : s(u, v) ∉ (F.filter fun e' => ∀ x ∈ e', x ∈ Cu) ∪ (F.filter fun e' => ∀ x ∈ e', x ∈ Cv) := by
          simp [he]
        rw [hfilt_eq, Finset.card_insert_of_notMem hnotmem_e, Finset.card_union_of_disjoint hdjE,
          Finset.card_union_of_disjoint hdj]
        dsimp only [Cu, Cv] at hiu hiv ⊢
        omega
      · have ⟨hCneCv, hC'⟩ := Finset.mem_erase.mp hC'
        have ⟨hCneCu, hCmem⟩ := Finset.mem_erase.mp hC'
        have hfilt_eq :
            (insert s(u, v) F).filter (fun e' => ∀ x ∈ e', x ∈ C) =
            F.filter (fun e' => ∀ x ∈ e', x ∈ C) := by
          ext e'
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hF', hall⟩
            · have huC : u ∈ C := hall u (Sym2.mem_mk_left _ _)
              exact (hCneCu (compSets_eq_of_mem hCmem huC).symm).elim
            · exact ⟨hF', hall⟩
          · rintro ⟨hF', hall⟩; exact ⟨Or.inr hF', hall⟩
        rw [hfilt_eq]
        exact ih hloopF hacF hCmem

end OperatorIdentities

end ForestStability
