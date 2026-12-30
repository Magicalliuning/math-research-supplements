import ForestStable
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Real stability of the spanning-forest partition polynomial

Given a finite graph with nonnegative edge weights (no loops, no duplicate
unordered pairs), proves that

  `P_G(z) = ∑_{F forest} (∏_{e ∈ F} w_e) · ∏_{C ∈ cc(F)} (1 + ∑_{v ∈ C} z_v)`

is real stable (`IsStable`), i.e., nonvanishing whenever every `Im(z_v) > 0`.

Also proves the unconditional three-terminal forest Rayleigh/discriminant
inequality: for any three distinct terminals `a, b, h` with normalized masses
`1, A, l₁, l₂, T` (`L = l₁ + l₂`, `g = T - A·L - l₁·l₂`),

  `g^2 + (A·L + l₁·l₂)·g ≤ A·l₁·l₂`.

Prepared by Liuning Peng (@Magicalliuning) with Antigravity.
Method follows the optional-mark real-stability proof credited in
D. Titov (physics-commons #1068) and S. Schubr (Zenodo 25646400).
-/

namespace ForestStability

open SimpleGraph

section ForestHelpers
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Connected component of `v` in `fromEdgeSet F` as a `Finset V`. -/
noncomputable def compOf (F : Set (Sym2 V)) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => (fromEdgeSet F).Reachable v x

/-- Set of connected components of `fromEdgeSet F`. -/
noncomputable def compSets (F : Set (Sym2 V)) : Finset (Finset V) := by
  classical
  exact Finset.univ.image (compOf F)

omit [DecidableEq V] in
lemma mem_compOf {F : Set (Sym2 V)} {v x : V} :
    x ∈ compOf F v ↔ (fromEdgeSet F).Reachable v x := by
  classical
  simp [compOf]

omit [DecidableEq V] in
lemma self_mem_compOf (F : Set (Sym2 V)) (v : V) : v ∈ compOf F v :=
  mem_compOf.mpr .rfl

omit [DecidableEq V] in
lemma compOf_eq_iff {F : Set (Sym2 V)} {u v : V} :
    compOf F u = compOf F v ↔ (fromEdgeSet F).Reachable u v := by
  constructor
  · intro h
    exact mem_compOf.mp (h ▸ self_mem_compOf F v)
  · intro h
    ext x
    simp only [mem_compOf]
    exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

lemma compSets_mem_iff {F : Set (Sym2 V)} {C : Finset V} :
    C ∈ compSets F ↔ ∃ v : V, compOf F v = C := by
  classical
  simp [compSets]

lemma compSets_nonempty {F : Set (Sym2 V)} {C : Finset V} (hC : C ∈ compSets F) :
    C.Nonempty := by
  obtain ⟨v, rfl⟩ := compSets_mem_iff.mp hC
  exact ⟨v, self_mem_compOf F v⟩

lemma compSets_pairwise_disjoint (F : Set (Sym2 V)) :
    (compSets F : Set (Finset V)).Pairwise Disjoint := by
  intro C₁ h₁ C₂ h₂ hne
  obtain ⟨u, rfl⟩ := compSets_mem_iff.mp h₁
  obtain ⟨v, rfl⟩ := compSets_mem_iff.mp h₂
  refine Finset.disjoint_left.mpr fun x hx1 hx2 => hne ?_
  exact compOf_eq_iff.mpr ((mem_compOf.mp hx1).trans (mem_compOf.mp hx2).symm)

lemma compSets_cover (F : Set (Sym2 V)) (v : V) : ∃ C ∈ compSets F, v ∈ C :=
  ⟨compOf F v, compSets_mem_iff.mpr ⟨v, rfl⟩, self_mem_compOf F v⟩

lemma compSets_eq_of_mem {F : Set (Sym2 V)} {C : Finset V} (hC : C ∈ compSets F) {v : V} (hv : v ∈ C) :
    compOf F v = C := by
  obtain ⟨u, rfl⟩ := compSets_mem_iff.mp hC
  exact compOf_eq_iff.mpr (mem_compOf.mp hv).symm

omit [DecidableEq V] in
lemma compOf_empty (v : V) : compOf (∅ : Set (Sym2 V)) v = {v} := by
  ext x
  simp only [mem_compOf, Finset.mem_singleton]
  constructor
  · intro hr
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => rfl
    | @tail a b _ hab _ =>
      simp at hab
  · rintro rfl; exact .rfl

lemma compSets_empty : compSets (∅ : Set (Sym2 V)) = Finset.univ.image (fun v : V => ({v} : Finset V)) := by
  unfold compSets
  refine Finset.image_congr fun v _ => compOf_empty v

omit [Fintype V] [DecidableEq V] in
/-- Adding an edge `s(u, v)` (`u ≠ v`) merges `compOf F u` and `compOf F v` and leaves others unchanged. -/
lemma via_new_edge' (H : SimpleGraph V) (a b c d : V) (hab : a ≠ b) :
    (H ⊔ SimpleGraph.edge a b).Reachable c d ↔
      H.Reachable c d ∨
      H.Reachable c a ∧ H.Reachable b d ∨
      H.Reachable c b ∧ H.Reachable a d := by
  constructor
  · intro hr
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact Or.inl .rfl
    | @tail i j _ hij ih =>
      rw [sup_adj] at hij
      rcases hij with h | h
      · rcases ih with v | ⟨v, w⟩ | ⟨v, w⟩
        · exact Or.inl (v.trans h.reachable)
        · exact Or.inr (Or.inl ⟨v, w.trans h.reachable⟩)
        · exact Or.inr (Or.inr ⟨v, w.trans h.reachable⟩)
      · rcases ((SimpleGraph.edge_adj _ _ _ _).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with v | ⟨v, _⟩ | ⟨v, _⟩
          · exact Or.inr (Or.inl ⟨v, .rfl⟩)
          · exact Or.inr (Or.inl ⟨v, .rfl⟩)
          · exact Or.inl v
        · rcases ih with v | ⟨v, _⟩ | ⟨v, _⟩
          · exact Or.inr (Or.inr ⟨v, .rfl⟩)
          · exact Or.inl v
          · exact Or.inr (Or.inr ⟨v, .rfl⟩)
  · have he : (H ⊔ SimpleGraph.edge a b).Reachable a b :=
      Adj.reachable ((sup_adj _ _ _ _).mpr (Or.inr (by simp [SimpleGraph.edge_adj, hab])))
    rintro (v | ⟨v, w⟩ | ⟨v, w⟩)
    · exact v.mono le_sup_left
    · exact (v.mono le_sup_left).trans (he.trans (w.mono le_sup_left))
    · exact (v.mono le_sup_left).trans (he.symm.trans (w.mono le_sup_left))

lemma compOf_insert (F : Set (Sym2 V)) {u v : V} (huv : u ≠ v) (x : V) :
    compOf (insert s(u, v) F) x =
      @ite _ ((fromEdgeSet F).Reachable x u ∨ (fromEdgeSet F).Reachable x v) (Classical.propDecidable _)
        (compOf F u ∪ compOf F v) (compOf F x) := by
  classical
  have heq : fromEdgeSet (insert s(u, v) F) = fromEdgeSet F ⊔ SimpleGraph.edge u v := by
    rw [show insert s(u, v) F = F ∪ {s(u, v)} by ext e; simp [or_comm], fromEdgeSet_union]
    rfl
  ext y
  rw [mem_compOf, heq, via_new_edge' _ u v x y huv]
  by_cases hxu : (fromEdgeSet F).Reachable x u ∨ (fromEdgeSet F).Reachable x v
  · rw [if_pos hxu, Finset.mem_union, mem_compOf, mem_compOf]
    rcases hxu with h1 | h1
    · constructor
      · rintro (r | ⟨_, r⟩ | ⟨_, r⟩)
        · exact Or.inl (h1.symm.trans r)
        · exact Or.inr r
        · exact Or.inl r
      · rintro (r | r)
        · exact Or.inl (h1.trans r)
        · exact Or.inr (Or.inl ⟨h1, r⟩)
    · constructor
      · rintro (r | ⟨_, r⟩ | ⟨_, r⟩)
        · exact Or.inr (h1.symm.trans r)
        · exact Or.inr r
        · exact Or.inl r
      · rintro (r | r)
        · exact Or.inr (Or.inr ⟨h1, r⟩)
        · exact Or.inl (h1.trans r)
  · rw [if_neg hxu, mem_compOf]
    push Not at hxu
    simp [hxu.1, hxu.2]

lemma compSets_insert_disjoint (F : Set (Sym2 V)) {u v : V} (huv : u ≠ v)
    (hsep : ¬ (fromEdgeSet F).Reachable u v) :
    compSets (insert s(u, v) F) =
      insert (compOf F u ∪ compOf F v) ((compSets F).erase (compOf F u) |>.erase (compOf F v)) := by
  have hCu_ne_Cv : compOf F u ≠ compOf F v := fun eq => hsep (compOf_eq_iff.mp eq)
  ext C
  rw [compSets_mem_iff, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase, compSets_mem_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rw [compOf_insert F huv x]
    by_cases hx : (fromEdgeSet F).Reachable x u ∨ (fromEdgeSet F).Reachable x v
    · left; rw [if_pos hx]
    · right
      rw [if_neg hx]
      push Not at hx
      refine ⟨fun eq => hx.2 (compOf_eq_iff.mp eq), fun eq => hx.1 (compOf_eq_iff.mp eq), x, rfl⟩
  · rintro (rfl | ⟨hCv, hCu, x, rfl⟩)
    · refine ⟨u, ?_⟩
      rw [compOf_insert F huv u, if_pos (Or.inl (SimpleGraph.Reachable.refl u))]
    · refine ⟨x, ?_⟩
      have h1 : ¬ (fromEdgeSet F).Reachable x u := fun r => hCu (compOf_eq_iff.mpr r)
      have h2 : ¬ (fromEdgeSet F).Reachable x v := fun r => hCv (compOf_eq_iff.mpr r)
      rw [compOf_insert F huv x, if_neg (not_or.mpr ⟨h1, h2⟩)]

/-- Linear-factor component polynomial: `∏_{C ∈ cs} (c C + ∑_{v ∈ C} z_v)`. -/
noncomputable def compMPoly (c : Finset V → ℝ) (cs : Finset (Finset V)) : MPoly V := by
  classical
  exact fun S =>
    if (∀ C ∈ cs, (S ∩ C).card ≤ 1) ∧ S ⊆ cs.biUnion id then
      ∏ C ∈ cs, (if S ∩ C = ∅ then c C else 1)
    else 0

lemma eval_compMPoly (c : Finset V → ℝ) {cs : Finset (Finset V)}
    (hdisj : (cs : Set (Finset V)).Pairwise Disjoint) (z : V → ℂ) :
    eval (compMPoly c cs) z = ∏ C ∈ cs, ((c C : ℂ) + ∑ v ∈ C, z v) := by
  classical
  induction cs using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, eval]
    rw [Finset.sum_eq_single ∅]
    · simp [compMPoly]
    · intro S _ hS
      simp [compMPoly, hS]
    · simp
  | @insert C₀ cs hC₀ ih =>
    have hdisj' : (cs : Set (Finset V)).Pairwise Disjoint :=
      hdisj.mono (by simp)
    have hdj₀ : ∀ C ∈ cs, Disjoint C₀ C := fun C hC =>
      hdisj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hC) (fun eq => hC₀ (eq ▸ hC))
    have hdj_union : Disjoint C₀ (cs.biUnion id) :=
      Finset.disjoint_left.mpr fun x hx0 hxu => by
        obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hxu
        exact Finset.disjoint_left.mp (hdj₀ C hC) hx0 hxC
    rw [Finset.prod_insert hC₀, ← ih hdisj']
    -- Expand eval (compMPoly c (insert C₀ cs)) by splitting S into (S ∩ C₀) and (S ∩ biUnion cs)
    let good (cs' : Finset (Finset V)) (S : Finset V) : Prop :=
      (∀ C ∈ cs', (S ∩ C).card ≤ 1) ∧ S ⊆ cs'.biUnion id
    have heval (cs' : Finset (Finset V)) :
        eval (compMPoly c cs') z =
          ∑ S ∈ Finset.univ.filter (good cs'),
            (∏ C ∈ cs', (if S ∩ C = ∅ then (c C : ℂ) else 1)) * ∏ v ∈ S, z v := by
      rw [eval, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hg : good cs' S
      · have hg' : (∀ C ∈ cs', (S ∩ C).card ≤ 1) ∧ S ⊆ cs'.biUnion id := hg
        unfold compMPoly
        rw [if_pos hg', if_pos hg', Complex.ofReal_prod]
        congr 1; refine Finset.prod_congr rfl fun C _ => by split_ifs <;> simp
      · have hg' : ¬((∀ C ∈ cs', (S ∩ C).card ≤ 1) ∧ S ⊆ cs'.biUnion id) := hg
        unfold compMPoly
        rw [if_neg hg', if_neg hg']; simp
    rw [heval (insert C₀ cs), heval cs]
    -- Split (insert C₀ cs) terms into S ∩ C₀ = ∅ and S ∩ C₀ = {v} for v ∈ C₀
    let fTerm (S : Finset V) : ℂ :=
      (∏ C ∈ cs, (if S ∩ C = ∅ then (c C : ℂ) else 1)) * ∏ v ∈ S, z v
    rw [add_mul, Finset.mul_sum, Finset.sum_mul]
    have hpart :
        ∑ S ∈ Finset.univ.filter (good (insert C₀ cs)),
          (∏ C ∈ insert C₀ cs, (if S ∩ C = ∅ then (c C : ℂ) else 1)) * ∏ v ∈ S, z v =
        (∑ S ∈ Finset.univ.filter (good cs), (c C₀ : ℂ) * fTerm S) +
        (∑ v ∈ C₀, ∑ S ∈ Finset.univ.filter (good cs), z v * fTerm S) := by
      have hsplit0 :
          ∑ S ∈ Finset.univ.filter (good (insert C₀ cs)),
            (∏ C ∈ insert C₀ cs, (if S ∩ C = ∅ then (c C : ℂ) else 1)) * ∏ v ∈ S, z v =
          (∑ S ∈ Finset.univ.filter (fun S => good (insert C₀ cs) S ∧ S ∩ C₀ = ∅),
            (∏ C ∈ insert C₀ cs, (if S ∩ C = ∅ then (c C : ℂ) else 1)) * ∏ v ∈ S, z v) +
          (∑ S ∈ Finset.univ.filter (fun S => good (insert C₀ cs) S ∧ S ∩ C₀ ≠ ∅),
            (∏ C ∈ insert C₀ cs, (if S ∩ C = ∅ then (c C : ℂ) else 1)) * ∏ v ∈ S, z v) := by
        rw [← Finset.sum_union]
        · congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; tauto
        · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
      rw [hsplit0]
      congr 1
      · refine Finset.sum_bij (fun S _ => S) ?_ (fun _ _ _ _ h => h) ?_ ?_
        · intro S hS
          obtain ⟨⟨hcard, hsub⟩, hemp⟩ := (Finset.mem_filter.mp hS).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨fun C hC => hcard C (Finset.mem_insert_of_mem hC), ?_⟩⟩
          intro x hx
          have hx' := hsub hx
          rw [Finset.biUnion_insert, Finset.mem_union] at hx'
          rcases hx' with h0 | h1
          · exact (Finset.notMem_empty x (hemp ▸ Finset.mem_inter.mpr ⟨hx, h0⟩)).elim
          · exact h1
        · intro S hS
          obtain ⟨hcard, hsub⟩ := (Finset.mem_filter.mp hS).2
          have hemp : S ∩ C₀ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
            (Finset.disjoint_of_subset_left hsub hdj_union.symm)
          refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨?_, ?_⟩, hemp⟩⟩, rfl⟩
          · intro C hC
            rcases Finset.mem_insert.mp hC with rfl | hC
            · simp [hemp]
            · exact hcard C hC
          · exact hsub.trans (by rw [Finset.biUnion_insert]; exact Finset.subset_union_right)
        · intro S hS
          have hemp := (Finset.mem_filter.mp hS).2.2
          rw [Finset.prod_insert hC₀, if_pos hemp]
          dsimp only [fTerm]; ring
      · rw [Finset.sum_sigma']
        refine Finset.sum_bij
          (fun S hS =>
            let hv := (Finset.mem_filter.mp hS).2
            let hne := Finset.nonempty_iff_ne_empty.mpr hv.2
            ⟨hne.choose, S.erase hne.choose⟩)
          ?_ ?_ ?_ ?_
        · intro S hS
          obtain ⟨⟨hcard, hsub⟩, hne⟩ := (Finset.mem_filter.mp hS).2
          set v := (Finset.nonempty_iff_ne_empty.mpr hne).choose
          have hv : v ∈ S ∩ C₀ := (Finset.nonempty_iff_ne_empty.mpr hne).choose_spec
          have hvS : v ∈ S := (Finset.mem_inter.mp hv).1
          have hvC : v ∈ C₀ := (Finset.mem_inter.mp hv).2
          have hcard1 : (S ∩ C₀).card = 1 :=
            le_antisymm (hcard C₀ (Finset.mem_insert_self _ _)) (Finset.card_pos.mpr ⟨v, hv⟩)
          have huniq : S ∩ C₀ = {v} := Finset.card_eq_one.mp hcard1 |> fun ⟨w, hw⟩ => by
            have : v = w := Finset.mem_singleton.mp (hw ▸ hv)
            simpa [this] using hw
          refine Finset.mem_sigma.mpr ⟨hvC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
          · intro C hC
            exact (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset v S))).trans
              (hcard C (Finset.mem_insert_of_mem hC))
          · intro x hx
            have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
            have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
            have hx' := hsub hxS
            rw [Finset.biUnion_insert, Finset.mem_union] at hx'
            rcases hx' with h0 | h1
            · have : x ∈ ({v} : Finset V) := huniq ▸ Finset.mem_inter.mpr ⟨hxS, h0⟩
              exact (hxv (Finset.mem_singleton.mp this)).elim
            · exact h1
        · intro S₁ h₁ S₂ h₂ heq
          obtain ⟨⟨hcard1, _⟩, hne1⟩ := (Finset.mem_filter.mp h₁).2
          obtain ⟨⟨hcard2, _⟩, hne2⟩ := (Finset.mem_filter.mp h₂).2
          set v₁ := (Finset.nonempty_iff_ne_empty.mpr hne1).choose
          set v₂ := (Finset.nonempty_iff_ne_empty.mpr hne2).choose
          have hv1 : v₁ ∈ S₁ := (Finset.mem_inter.mp (Finset.nonempty_iff_ne_empty.mpr hne1).choose_spec).1
          have hv2 : v₂ ∈ S₂ := (Finset.mem_inter.mp (Finset.nonempty_iff_ne_empty.mpr hne2).choose_spec).1
          have hveq : v₁ = v₂ := congrArg Sigma.fst heq
          have hseq : S₁.erase v₁ = S₂.erase v₂ := by
            have := congrArg Sigma.snd heq
            exact this
          have hv2_1 : v₂ ∈ S₁ := hveq ▸ hv1
          rw [← Finset.insert_erase hv2_1, ← Finset.insert_erase hv2]
          exact congrArg (insert v₂) (by rw [← hveq, hseq, hveq])
        · intro p hp
          obtain ⟨hvC, hS'⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hcard, hsub⟩ := (Finset.mem_filter.mp hS').2
          have hv_not : p.1 ∉ p.2 := fun hm =>
            Finset.disjoint_left.mp hdj_union hvC (hsub hm)
          let S := insert p.1 p.2
          have hinter : S ∩ C₀ = {p.1} := by
            ext x
            simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hx2, hxC⟩
              · rfl
              · exact (Finset.disjoint_left.mp hdj_union hxC (hsub hx2)).elim
            · rintro rfl; exact ⟨Or.inl rfl, hvC⟩
          have hne : S ∩ C₀ ≠ ∅ := by simp [hinter]
          refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨?_, ?_⟩, hne⟩⟩, ?_⟩
          · intro C hC
            rcases Finset.mem_insert.mp hC with rfl | hC
            · simp [hinter]
            · have hpC : p.1 ∉ C := fun hm => Finset.disjoint_left.mp (hdj₀ C hC) hvC hm
              have heqC : S ∩ C = p.2 ∩ C := by
                ext x; simp only [S, Finset.mem_inter, Finset.mem_insert]; constructor
                · rintro ⟨rfl | h2, h3⟩
                  · exact (hpC h3).elim
                  · exact ⟨h2, h3⟩
                · rintro ⟨h2, h3⟩; exact ⟨Or.inr h2, h3⟩
              rw [heqC]; exact hcard C hC
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | h2
            · rw [Finset.biUnion_insert]; exact Finset.mem_union_left _ hvC
            · rw [Finset.biUnion_insert]; exact Finset.mem_union_right _ (hsub h2)
          · have hch : (Finset.nonempty_iff_ne_empty.mpr hne).choose = p.1 := by
              have hm : (Finset.nonempty_iff_ne_empty.mpr hne).choose ∈ S ∩ C₀ :=
                (Finset.nonempty_iff_ne_empty.mpr hne).choose_spec
              have hm' : (Finset.nonempty_iff_ne_empty.mpr hne).choose ∈ ({p.1} : Finset V) :=
                hinter ▸ hm
              exact Finset.mem_singleton.mp hm'
            refine Sigma.ext hch ?_
            simp [hch, S, hv_not]
        · intro S hS
          obtain ⟨⟨hcard, _⟩, hne⟩ := (Finset.mem_filter.mp hS).2
          set v := (Finset.nonempty_iff_ne_empty.mpr hne).choose
          have hv : v ∈ S ∩ C₀ := (Finset.nonempty_iff_ne_empty.mpr hne).choose_spec
          have hvS : v ∈ S := (Finset.mem_inter.mp hv).1
          have hvC : v ∈ C₀ := (Finset.mem_inter.mp hv).2
          rw [Finset.prod_insert hC₀, if_neg hne, one_mul]
          have hprodS : ∏ w ∈ S, z w = z v * ∏ w ∈ S.erase v, z w :=
            (Finset.mul_prod_erase S z hvS).symm
          have hprodC :
              ∏ C ∈ cs, (if S ∩ C = ∅ then (c C : ℂ) else 1) =
              ∏ C ∈ cs, (if S.erase v ∩ C = ∅ then (c C : ℂ) else 1) := by
            refine Finset.prod_congr rfl fun C hC => ?_
            have hvC' : v ∉ C := fun hm => Finset.disjoint_left.mp (hdj₀ C hC) hvC hm
            have heq : S ∩ C = S.erase v ∩ C := by
              ext x; simp only [Finset.mem_inter, Finset.mem_erase]
              exact ⟨fun ⟨h1, h2⟩ => ⟨⟨fun eq => hvC' (eq ▸ h2), h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
            rw [heq]
          dsimp only [fTerm]
          rw [hprodS, hprodC]; ring
    rw [hpart]
    simp only [fTerm, Finset.mul_sum]

/-- Shift all variables in a list `L` by `+1`. -/
def shiftAll (L : List V) (P : MPoly V) : MPoly V :=
  L.foldr shift1 P

lemma eval_shiftAll (L : List V) (P : MPoly V) (z : V → ℂ) :
    eval (shiftAll L P) z = eval P (fun v => z v + (L.count v : ℂ)) := by
  induction L generalizing z with
  | nil => simp [shiftAll]
  | cons a L ih =>
    simp only [shiftAll, List.foldr_cons]
    rw [eval_shift1]
    change eval (shiftAll L P) (Function.update z a (z a + 1)) = _
    rw [ih]
    congr 1
    funext v
    by_cases hv : v = a
    · subst hv; simp [Function.update, List.count_cons_self]; ring
    · simp [Function.update, hv, List.count_cons_of_ne (Ne.symm hv)]

lemma IsStable.shiftAll {P : MPoly V} (hP : IsStable P) (L : List V) :
    IsStable (shiftAll L P) := by
  induction L with
  | nil => exact hP
  | cons a L ih => exact ih.shift1 a

/-- Apply `1 - w_e ∂_u ∂_v` for every edge in `E`. -/
def bondAll (E : List (WEdge V)) (P : MPoly V) : MPoly V :=
  E.foldr (fun e Q => bond e.2.2 e.1 e.2.1 Q) P

lemma IsStable.bondAll {P : MPoly V} (hP : IsStable P) (E : List (WEdge V))
    (hE : ∀ e ∈ E, 0 ≤ e.2.2 ∧ e.1 ≠ e.2.1) : IsStable (bondAll E P) := by
  induction E with
  | nil => exact hP
  | cons e E ih =>
    have he := hE e (List.mem_cons_self ..)
    have hrest : ∀ e' ∈ E, 0 ≤ e'.2.2 ∧ e'.1 ≠ e'.2.1 :=
      fun e' h => hE e' (List.mem_cons_of_mem _ h)
    exact (ih hrest).bond he.1 he.2

end ForestHelpers

end ForestStability
