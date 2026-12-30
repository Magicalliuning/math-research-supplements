import RootLabels
import DyadicTune

/-! A product upper bound with a correction for closing the entire
boundary. U is the set of vertices not yet designated as roots.
The usual non-isolation product has an orientation interpretation.
Here the proof uses the undirected root expansion directly. -/
namespace OMA.S_half_connected_spanning_subgraphs.Frontier
open SimpleGraph Join Join.Rails Finset Tune
open scoped Classical
variable {n : ℕ} {x y : Fin n} {G H : SimpleGraph (Fin n)} {U : Finset (Fin n)}

def interior (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ i ∈ U ∧ j ∈ U
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

noncomputable def val (G : SimpleGraph (Fin n)) (v : Fin n) := G.degree v

lemma val_eq (G : SimpleGraph (Fin n)) (v : Fin n) [f : Fintype (G.neighborSet v)] :
    val G v=G.degree v := by
  unfold val
  congr 1
  exact Subsingleton.elim _ _

noncomputable def load (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :=
  ∏ i ∈ U, keep (val G i)

noncomputable def cap (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :=
  (2:ℝ)^G.edgeSet.ncard * load G U

noncomputable def correction (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :=
  if U.Nonempty then cap (interior G U) U else 0

lemma load_nn (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : 0 ≤ load G U :=
  prod_nonneg (fun _ _ => keep_ge _)

lemma correction_nn (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) : 0 ≤ correction G U := by
  unfold correction cap
  split
  · exact mul_nonneg (by positivity) (load_nn _ _)
  exact le_rfl

lemma trim (e : G.Adj x y) :
    ∃ H : SimpleGraph (Fin n), ¬H.Adj x y ∧ H ⊔ link x y=G ∧ H.edgeSet.ncard < G.edgeSet.ncard := by
  let H := G ⊓ (link x y)ᶜ
  have ha : ¬H.Adj x y := fun h => h.2.2 (link_edge e.ne)
  have hl : link x y ≤ G := by
    intro i j h
    have hh : (i=x ∧ j=y) ∨ (j=x ∧ i=y) := h.2
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    exact e.symm
  refine ⟨H,ha,?_,?_⟩
  · unfold H
    rw [sup_inf_right,sup_eq_left.mpr hl]
    simp
  exact Set.ncard_lt_ncard ⟨edgeSet_mono inf_le_left,
    fun h => ha (edgeSet_subset_edgeSet.mp h e)⟩ (Set.toFinite _)

lemma inc_degree (hne : x ≠ y) (h : ¬H.Adj x y) :
    (H ⊔ link x y).degree y = H.degree y + 1 := by
  have he : (H ⊔ link x y).neighborFinset y = insert x (H.neighborFinset y) := by
    ext i
    rw [mem_neighborFinset,mem_insert,mem_neighborFinset,sup_adj]
    constructor
    · rintro (e|e)
      · exact .inr e
      have hh : (y=x ∧ i=y) ∨ (i=x ∧ y=y) := e.2
      exact .inl ((hh.resolve_left (fun ha => hne ha.1.symm)).1)
    rintro (rfl|e)
    · exact .inr (link_edge hne).symm
    exact .inl e
  rw [← card_neighborFinset_eq_degree,he,card_insert_of_notMem,card_neighborFinset_eq_degree]
  exact fun hh => h ((mem_neighborFinset _ _ _).mp hh).symm

lemma same_inside (hx : x∉U) (y : Fin n) (H : SimpleGraph (Fin n)) :
    interior (H ⊔ link x y) U=interior H U := by
  ext i j
  constructor
  · rintro ⟨e|e,h1,h2⟩
    · exact ⟨e,h1,h2⟩
    have hh : (i=x ∧ j=y) ∨ (j=x ∧ i=y) := e.2
    exact (hh.elim (fun h => hx (h.1 ▸ h1)) (fun h => hx (h.1 ▸ h2))).elim
  exact fun e => ⟨.inl e.1,e.2⟩

lemma same_degree (H : SimpleGraph (Fin n)) {i : Fin n} (hx : i ≠ x) (hy : i ≠ y) :
    (H ⊔ link x y).degree i=H.degree i := by
  have he : (H ⊔ link x y).neighborFinset i = H.neighborFinset i := by
    ext j
    rw [mem_neighborFinset,mem_neighborFinset,sup_adj]
    refine ⟨?_,Or.inl⟩
    rintro (e|e)
    · exact e
    have hh : (i=x ∧ j=y) ∨ (j=x ∧ i=y) := e.2
    exact (hh.elim (fun h => hx h.1) (fun h => hy h.2)).elim
  rw [← card_neighborFinset_eq_degree,he,card_neighborFinset_eq_degree]

lemma frontier_step (hx : x∉U) (hy : y∈U) (h : ¬H.Adj x y) :
    cap (H ⊔ link x y) U = cap H (U.erase y) + cap H U := by
  have hne : x ≠ y := fun hh => hx (hh.symm ▸ hy)
  have he : (2:ℝ)^(H ⊔ link x y).edgeSet.ncard = 2 * 2^H.edgeSet.ncard := by
    exact_mod_cast twice_total H hne h
  have hs : load (H ⊔ link x y) (U.erase y)=load H (U.erase y) := by
    apply prod_congr rfl
    intro i hi
    have h0 := mem_erase.mp hi
    rw [val_eq (H ⊔ link x y) i,val_eq H i,same_degree (i:=i) (x:=x) H (fun h => hx (h ▸ h0.2)) h0.1]
  have hh (F : SimpleGraph (Fin n)) : load F U=load F (U.erase y)*keep (val F y) :=
    (prod_erase_mul _ _ hy).symm
  unfold cap
  rw [he,hh (H ⊔ link x y),hh H,hs]
  rw [val_eq (H ⊔ link x y) y,val_eq H y,inc_degree hne h]
  unfold keep
  rw [step_succ];ring

#print axioms trim
#print axioms frontier_step
end OMA.S_half_connected_spanning_subgraphs.Frontier
