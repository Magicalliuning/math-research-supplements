import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

namespace TournamentonTreeSymmetry

open scoped Classical
open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

private def automorphisms : Subgroup (Equiv.Perm V) where
  carrier := {f | ∀ u v, G.Adj (f u) (f v) ↔ G.Adj u v}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' {f g} hf hg u v := (hf (g u) (g v)).trans (hg u v)
  inv_mem' {f} hf u v := by simpa using (hf (f.symm u) (f.symm v)).symm

private def asIso (f : automorphisms G) : G ≃g G where
  toEquiv := f.val
  map_rel_iff' := f.property _ _

private def edgeAction : automorphisms G →* Equiv.Perm G.edgeSet where
  toFun f := (asIso G f).mapEdgeSet
  map_one' := by
    ext ⟨e,he⟩
    induction e using Sym2.inductionOn with | _ u v => rfl
  map_mul' f g := by
    ext ⟨e,he⟩
    induction e using Sym2.inductionOn with | _ u v => rfl

private theorem dvd_of_no_fixed {A : Type*} [Fintype A] (f : Equiv.Perm A) {p : ℕ}
    [Fact p.Prime] (hf : f^p = 1) (hn : ∀ a, f a ≠ a) : p ∣ Fintype.card A := by
  classical
  have hs : f.support = Finset.univ := Finset.eq_univ_of_forall (fun a => Equiv.Perm.mem_support.mpr (hn a))
  have hm := Equiv.Perm.card_compl_support_modEq (p := p) (n := 1) (σ := f) (by simpa using hf)
  simpa [hs, Nat.modEq_zero_iff_dvd] using hm.symm

/-- Some nonidentity automorphism fixes a vertex or preserves an unordered edge. -/
theorem fixed_vertex_or_edge [Fintype V] (ht : G.IsTree) (h : ¬ ∀ σ : G ≃g G, ∀ v, σ v = v) :
    ∃ σ : G ≃g G, (∃ v, σ v ≠ v) ∧ ((∃ u, σ u = u) ∨ (∃ e : G.edgeSet, σ.mapEdgeSet e = e)) := by
  classical
  push Not at h
  obtain ⟨τ, w, hw⟩ := h
  let g : automorphisms G := ⟨τ.toEquiv, fun _ _ => τ.map_rel_iff⟩
  have hne : g ≠ 1 := fun he => hw (congrArg (fun f : automorphisms G => f.val w) he)
  let : Fintype (automorphisms G) := Fintype.ofFinite _
  have hc := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial (automorphisms G) from ⟨g,1,hne⟩)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hc.ne'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨f,hf⟩ := exists_prime_orderOf_dvd_card (G := automorphisms G) p hd
  have hn : f ≠ 1 := fun he => hp.ne_one (hf.symm.trans (he ▸ orderOf_one))
  have hpow : f ^ p = 1 := hf ▸ pow_orderOf_eq_one f
  refine ⟨asIso G f, ?_, ?_⟩
  · by_contra! hall
    apply hn
    exact Subtype.ext (Equiv.ext hall)
  · by_contra! hfix
    have hv := dvd_of_no_fixed f.val (p := p) (by simpa using congrArg (automorphisms G).subtype hpow) hfix.1
    have he := dvd_of_no_fixed (edgeAction G f) (p := p) (by simpa using congrArg (edgeAction G) hpow) hfix.2
    have hc := ht.card_edgeFinset
    rw [SimpleGraph.edgeFinset_card] at hc
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right he).mpr (hc ▸ hv))

/-- A fixed vertex yields an adjacent fixed/moved pair. An invariant edge with
no fixed vertex exchanges its endpoints. -/
theorem symmetry_edge [Fintype V] (ht : G.IsTree) (h : ¬ ∀ σ : G ≃g G, ∀ v, σ v = v) :
    ∃ (σ : G ≃g G) (a b : V), G.Adj a b ∧ ((σ a = a ∧ σ b ≠ b) ∨ (σ a = b ∧ σ b = a)) := by
  classical
  obtain ⟨σ, ⟨w,hw⟩, hfix⟩ := fixed_vertex_or_edge G ht h
  by_cases hv : ∃ u, σ u = u
  · obtain ⟨u,hu⟩ := hv
    obtain ⟨walk⟩ := ht.connected.preconnected u w
    have cut {i j : V} (path : G.Walk i j) : σ i = i → σ j ≠ j →
        ∃ a b, G.Adj a b ∧ σ a = a ∧ σ b ≠ b := by
      induction path with
      | nil => exact fun hi hj => (hj hi).elim
      | @cons i v j adj path ih =>
        intro hi hj
        by_cases hv' : σ v = v
        · exact ih hv' hj
        · exact ⟨i,v,adj,hi,hv'⟩
    obtain ⟨a,b,hab,ha,hb⟩ := cut walk hu hw
    exact ⟨σ,a,b,hab,Or.inl ⟨ha,hb⟩⟩
  · obtain ⟨⟨e,he⟩,hs⟩ := hfix.resolve_left hv
    induction e using Sym2.inductionOn with
    | _ a b =>
      have eq : s(σ a,σ b) = s(a,b) := congrArg Subtype.val hs
      rcases Sym2.eq_iff.mp eq with ⟨ha,_⟩ | swap
      · exact (hv ⟨a,ha⟩).elim
      · exact ⟨σ,a,b,he,Or.inr swap⟩

private theorem propagate {P : V → Prop} (step : ∀ {u v}, G.Adj u v → P u → P v)
    {u v : V} (h : G.Reachable u v) (hu : P u) : P v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hu
  | cons adj _ ih => exact ih (step adj hu)

/-- The vertices reachable from the far root after cutting the edge `ab`. -/
def side (a b : V) : Set V := {v | (G.deleteEdges {s(a,b)}).Reachable b v}

theorem root_mem_side (a b : V) : b ∈ side G a b := .refl _

theorem root_notMem_side (ht : G.IsTree) {a b : V} (hab : G.Adj a b) : a ∉ side G a b :=
  fun h => isBridge_iff.mp ((isAcyclic_iff_forall_isBridge.mp ht.isAcyclic) hab) h.symm

theorem crossing_side (ht : G.IsTree) {a b i j : V} (hab : G.Adj a b)
    (hij : G.Adj i j) (hi : i ∉ side G a b) (hj : j ∈ side G a b) : i = a ∧ j = b := by
  by_cases he : s(i,j) = s(a,b)
  · rcases Sym2.eq_iff.mp he with h | ⟨rfl,rfl⟩
    · exact h
    · exact (root_notMem_side G ht hab hj).elim
  · have e : (G.deleteEdges {s(a,b)}).Adj i j := deleteEdges_adj.mpr ⟨hij,he⟩
    exact (hi (hj.trans e.symm.reachable)).elim

theorem side_partition (ht : G.IsTree) {a b : V} (hab : G.Adj a b) (v : V) :
    v ∈ side G b a ↔ v ∉ side G a b := by
  let H := G.deleteEdges {s(a,b)}
  have hs : v ∈ side G b a ↔ H.Reachable a v := by
    change (G.deleteEdges {s(b,a)}).Reachable a v ↔ _
    rw [Sym2.eq_swap (a := b) (b := a)]
  rw [hs]
  have hsep := root_notMem_side G ht hab
  constructor
  · exact fun h₁ h₂ => hsep (h₂.trans h₁.symm)
  · intro hv
    have cover : H.Reachable a v ∨ H.Reachable b v := by
      apply propagate G (P := fun i => H.Reachable a i ∨ H.Reachable b i) _ (ht.connected.preconnected a v) (Or.inl (.refl _))
      intro i j hij hi
      by_cases he : s(i,j) = s(a,b)
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inr (.refl _)
        · exact Or.inl (.refl _)
      · have adj : H.Adj i j := deleteEdges_adj.mpr ⟨hij,he⟩
        exact hi.imp (·.trans adj.reachable) (·.trans adj.reachable)
    exact cover.resolve_right hv

theorem different_sides (ht : G.IsTree) {a b c : V} (hb : G.Adj a b) (hc : G.Adj a c)
    (hne : b ≠ c) {v : V} (hv : v ∈ side G a b) : v ∉ side G a c := by
  have ha := root_notMem_side G ht hc
  have hbc : b ∉ side G a c := fun h => hne (crossing_side G ht hc hb ha h).2
  have result : v ∈ side G a b ∧ v ∉ side G a c := by
    apply propagate (G.deleteEdges {s(a,b)}) (P := fun i => i ∈ side G a b ∧ i ∉ side G a c) _ hv
      ⟨root_mem_side G a b,hbc⟩
    intro i j hij hi
    refine ⟨hi.1.trans hij.reachable, fun hj => ?_⟩
    have he := crossing_side G ht hc (deleteEdges_adj.mp hij).1 hi.2 hj
    exact root_notMem_side G ht hb (he.1 ▸ hi.1)
  exact result.2

theorem side_under_iso (σ : G ≃g G) (a b v : V) : v ∈ side G a b ↔ σ v ∈ side G (σ a) (σ b) := by
  have forward (f : G ≃g G) (i j k : V) (hk : k ∈ side G i j) : f k ∈ side G (f i) (f j) := by
    let hom : G.deleteEdges {s(i,j)} →g G.deleteEdges {s(f i,f j)} := {
      toFun := f
      map_rel' := by
        intro u v huv
        rw [deleteEdges_adj] at huv ⊢
        refine ⟨f.map_rel_iff.mpr huv.1, fun h => huv.2 ?_⟩
        simpa only [Set.mem_singleton_iff, Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq] using h }
    exact hk.map hom
  exact ⟨forward σ a b v, fun hv => by simpa using forward σ.symm _ _ _ hv⟩

/-- In a connected tree, a set whose entering edges share an endpoint induces a tree. -/
theorem portal_tree (ht : G.IsTree) (U : Set V) (a : U)
    (portal : ∀ i j, i ∉ U → j ∈ U → G.Adj i j → j = a.val) : (G.induce U).IsTree := by
  classical
  let proj (v : V) : U := if hv : v ∈ U then ⟨v,hv⟩ else a
  have edge {i j : V} (hij : G.Adj i j) : (G.induce U).Reachable (proj i) (proj j) := by
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
    · simpa only [proj, dif_pos hi, dif_pos hj] using
        (show (G.induce U).Adj ⟨i,hi⟩ ⟨j,hj⟩ from hij).reachable
    · have he : (⟨i,hi⟩ : U) = a := Subtype.ext (portal _ _ hj hi hij.symm)
      simp [proj, hi, hj, he]
    · have he : (⟨j,hj⟩ : U) = a := Subtype.ext (portal _ _ hi hj hij)
      simp [proj, hi, hj, he]
    · simp [proj, hi, hj]
  let : Nonempty U := ⟨a⟩
  refine ⟨⟨?_⟩, ht.isAcyclic.induce _⟩
  intro u v
  have result := propagate G (P := fun x => (G.induce U).Reachable (proj u.val) (proj x))
    (fun hadj h => h.trans (edge hadj)) (ht.connected.preconnected u.val v.val) (.refl _)
  simpa [proj, u.property, v.property] using result

private abbrev glued {I J : Type*} (S : SimpleGraph I) (T : SimpleGraph J) (i : I) (j : J) :=
  S.sum T ⊔ SimpleGraph.edge (.inl i) (.inr j)

/-- Build an isomorphism by exhibiting the two vertex embeddings and the only cross edge. -/
private def gluedIso {I J : Type*} {S : SimpleGraph I} {T : SimpleGraph J} (a : I) (b : J)
    (e : I ⊕ J ≃ V) (ll : ∀ i j, G.Adj (e (.inl i)) (e (.inl j)) ↔ S.Adj i j)
    (rr : ∀ i j, G.Adj (e (.inr i)) (e (.inr j)) ↔ T.Adj i j)
    (lr : ∀ i j, G.Adj (e (.inl i)) (e (.inr j)) ↔ i = a ∧ j = b) : glued S T a b ≃g G where
  toEquiv := e
  map_rel_iff' := by
    rintro (i|i) (j|j)
    · simpa [glued, SimpleGraph.edge_adj] using ll i j
    · simpa [glued, SimpleGraph.edge_adj] using lr i j
    · rw [G.adj_comm]
      simpa [glued, SimpleGraph.edge_adj, and_comm] using lr j i
    · simpa [glued, SimpleGraph.edge_adj] using rr i j

/-- An automorphism interchanging the endpoints of an edge gives two isomorphic rooted halves. -/
theorem swapped_halves [Fintype V] (ht : G.IsTree) (σ : G ≃g G) {a b : V}
    (hab : G.Adj a b) (ha : σ a = b) (hb : σ b = a) :
    ∃ (U : Set V) (r : U), (G.induce U).IsTree ∧ Fintype.card U < Fintype.card V ∧
      Nonempty (glued (G.induce U) (G.induce U) r r ≃g G) := by
  classical
  let U := side G a b
  let r : U := ⟨b,root_mem_side G a b⟩
  have hmap (v : V) : v ∈ U ↔ σ v ∉ U := by
    rw [← side_partition G ht hab]
    simpa [U,ha,hb] using side_under_iso G σ a b v
  let f : U ≃ {v // v ∉ U} := σ.toEquiv.subtypeEquiv hmap
  let e : U ⊕ U ≃ V := ((Equiv.refl U).sumCongr f).trans (Equiv.sumCompl (· ∈ U))
  have portal (i j : V) (hi : i ∉ U) (hj : j ∈ U) (hij : G.Adj i j) : j = r.val :=
    (crossing_side G ht hab hij hi hj).2
  refine ⟨U,r,portal_tree G ht U r portal,Fintype.card_subtype_lt (root_notMem_side G ht hab),⟨?_⟩⟩
  apply gluedIso G r r e
  · exact fun _ _ => Iff.rfl
  · exact fun _ _ => σ.map_rel_iff
  · intro i j
    change G.Adj i.val (σ j.val) ↔ i = r ∧ j = r
    constructor
    · intro hij
      obtain ⟨h₁,h₂⟩ := crossing_side G ht hab hij.symm ((hmap j.val).mp j.property) i.property
      exact ⟨Subtype.ext h₂, Subtype.ext (σ.injective (h₁.trans hb.symm))⟩
    · rintro ⟨rfl,rfl⟩
      change G.Adj b (σ b)
      rwa [hb, G.adj_comm]

/-- A fixed vertex and a moved neighbor give two interchangeable branches and a nonempty remainder. -/
theorem two_branches [Fintype V] (ht : G.IsTree) (σ : G ≃g G) {a b : V}
    (hab : G.Adj a b) (ha : σ a = a) (hb : σ b ≠ b) :
    ∃ (U R : Set V) (u : U) (r : R),
      (G.induce U).IsTree ∧ (G.induce R).IsTree ∧ Fintype.card U < Fintype.card V ∧
      Fintype.card R < Fintype.card V ∧
      Nonempty (glued (G.induce U) (glued (G.induce R) (G.induce U) r u) u (.inl r) ≃g G) := by
  classical
  let c := σ b
  have hc : G.Adj a c := ha ▸ σ.map_rel_iff.mpr hab
  let U := side G a b
  let K := side G a c
  let R : Set V := {i | i ∉ U ∧ i ∉ K}
  let C : Set V := Uᶜ
  let u : U := ⟨b,root_mem_side G a b⟩
  let r : R := ⟨a,root_notMem_side G ht hab,root_notMem_side G ht hc⟩
  have hmap (v : V) : v ∈ U ↔ σ v ∈ K := by simpa [U,K,c,ha] using side_under_iso G σ a b v
  have dis {v : V} (hv : v ∈ K) : v ∉ U := different_sides G ht hc hab hb hv
  have pu (i j : V) (hi : i ∉ U) (hj : j ∈ U) (hij : G.Adj i j) : j = u.val :=
    (crossing_side G ht hab hij hi hj).2
  have pr (i j : V) (hi : i ∉ R) (hj : j ∈ R) (hij : G.Adj i j) : j = r.val := by
    by_cases h : i ∈ U
    · exact (crossing_side G ht hab hij.symm hj.1 h).1
    · exact (crossing_side G ht hc hij.symm hj.2 (by by_contra hn; exact hi ⟨h,hn⟩)).1
  have hsize (S : Set V) (i : V) (hi : i ∉ S) : Fintype.card S < Fintype.card V :=
    Fintype.card_subtype_lt hi
  refine ⟨U,R,u,r,portal_tree G ht U u pu,portal_tree G ht R r pr,
    Fintype.card_subtype_lt (root_notMem_side G ht hab),hsize R b (fun h => h.1 u.property),?_⟩
  let left (z : R) : C := ⟨z.val,z.property.1⟩
  let right (z : U) : C := ⟨σ z.val,dis ((hmap z.val).mp z.property)⟩
  let f : R ⊕ U → C := Sum.elim left right
  have finj : Function.Injective f := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : C => z.val) h))
    · exact (i.property.2 ((congrArg (fun z : C => z.val) h).symm ▸ (hmap j.val).mp j.property)).elim
    · exact (j.property.2 ((congrArg (fun z : C => z.val) h) ▸ (hmap i.val).mp i.property)).elim
    · exact congrArg Sum.inr (Subtype.ext (σ.injective (congrArg (fun z : C => z.val) h)))
  have fsur : Function.Surjective f := by
    intro z
    by_cases h : z.val ∈ K
    · have hu : σ.symm z.val ∈ U := (hmap _).mpr (by simpa using h)
      exact ⟨.inr ⟨_,hu⟩,Subtype.ext (σ.apply_symm_apply _)⟩
    · exact ⟨.inl ⟨z.val,z.property,h⟩,rfl⟩
  let e₂ := Equiv.ofBijective f ⟨finj,fsur⟩
  let inner : glued (G.induce R) (G.induce U) r u ≃g G.induce C := gluedIso _ r u e₂
    (fun _ _ => Iff.rfl) (fun _ _ => σ.map_rel_iff) (by
      intro i j
      change G.Adj i.val (σ j.val) ↔ i = r ∧ j = u
      constructor
      · intro h
        obtain ⟨h₁,h₂⟩ := crossing_side G ht hc h i.property.2 ((hmap j.val).mp j.property)
        exact ⟨Subtype.ext h₁,Subtype.ext (σ.injective h₂)⟩
      · rintro ⟨rfl,rfl⟩
        exact hc)
  let e := ((Equiv.refl U).sumCongr e₂).trans (Equiv.sumCompl (· ∈ U))
  refine ⟨gluedIso G u (.inl r) e (fun _ _ => Iff.rfl) (fun _ _ => inner.map_rel_iff) ?_⟩
  intro i j
  change G.Adj i.val (e₂ j).val ↔ i = u ∧ j = .inl r
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := crossing_side G ht hab h.symm (e₂ j).property i.property
    exact ⟨Subtype.ext h₂,e₂.injective (Subtype.ext h₁)⟩
  · rintro ⟨rfl,rfl⟩
    exact hab.symm

end TournamentonTreeSymmetry
