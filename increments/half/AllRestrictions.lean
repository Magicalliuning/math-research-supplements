import ProjectStates

/-! Under the uniform coupling, connectivity after removing vertices
is tested on the smaller simple graph with its own edge count. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dom
open SimpleGraph Finset Cuts Decompose Stars FairStates Retain
open scoped Classical
variable {n k j N : ℕ} {F : SimpleGraph (Fin N)} {J : Finset (Fin N)}

def outside (a : Fin n ↪ Fin N) := univ.filter (fun v => v ∉ Set.range a)

lemma not_outside (a : Fin n ↪ Fin N) (v : Fin n) : a v ∉ outside a :=
  fun hh => (mem_filter.mp hh).2 ⟨v,rfl⟩

lemma within (a : Fin n ↪ Fin N) {x : Fin N} (hx : x ∉ outside a) : ∃ v, a v=x :=
  by_contra fun hh => hx (mem_filter.mpr ⟨mem_univ _,hh⟩)

lemma view_joined (o : Fin n) (a : Fin n ↪ Fin N) (F : SimpleGraph (Fin N)) :
    (F.comap a).Connected ↔ Joined F (outside a) := by
  constructor
  · intro h x hx y hy
    obtain ⟨i,rfl⟩ := within a hx
    obtain ⟨j,rfl⟩ := within a hy
    let φ : F.comap a →g rest F (outside a) :=
      ⟨a,fun {_ _} e => ⟨e,not_outside a _,not_outside a _⟩⟩
    exact (h i j).map φ
  intro h
  rw [connected_iff_exists_forall_reachable]
  refine ⟨o,?_⟩
  intro y
  let P := fun z => ∃ i, a i=z ∧ (F.comap a).Reachable o i
  have step (i j) (e : (rest F (outside a)).Adj i j) : P i → P j := by
    rintro ⟨v,rfl,hv⟩
    obtain ⟨w,rfl⟩ := within a e.2.2
    exact ⟨w,rfl,hv.trans (Adj.reachable (show (F.comap a).Adj v w from e.1))⟩
  have hh := stable_reach (rest F (outside a)) P (fun i j e =>
    ⟨step i j e,step j i e.symm⟩) (h _ (not_outside a o) _ (not_outside a y))
  obtain ⟨i,he,hw⟩ := hh.mp ⟨o,rfl,Reachable.refl _⟩
  exact a.injective he ▸ hw

theorem view_prob (o : Fin n) (a : Fin n ↪ Fin N) (G : SimpleGraph (Fin N)) :
    pr G (fun F => Joined F (outside a)) = rel (G.comap a) := by
  rw [← projection]
  exact pr_congr (fun F _ => (view_joined o a F).symm)

def submap (n : ℕ) (f : Fin j ↪ Fin k) : Fin (n+j) ↪ Fin (n+k) :=
  (finSumFinEquiv (m:=n) (n:=j)).symm.toEmbedding.trans
    (((Function.Embedding.refl (Fin n)).sumMap f).trans finSumFinEquiv.toEmbedding)

lemma sub_old (f : Fin j ↪ Fin k) (x : Fin n) :
    submap n f (old n j x)=old n k x := by
  change finSumFinEquiv (Sum.map id f (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl x :
    Fin n ⊕ Fin j))))=_
  rw [Equiv.symm_apply_apply];rfl

lemma sub_tip (n : ℕ) (f : Fin j ↪ Fin k) (i : Fin j) :
    submap n f (tip n j i)=tip n k (f i) := by
  change finSumFinEquiv (Sum.map id f (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i :
    Fin n ⊕ Fin j))))=_
  rw [Equiv.symm_apply_apply];rfl

theorem restrict_attach (G : SimpleGraph (Fin n)) (T : Fans n k) (f : Fin j ↪ Fin k) :
    (Stars.attach G T).comap (submap n f) = Stars.attach G (T ∘ f) := by
  let H := (Stars.attach G T).comap (submap n f)
  have hi (x y : Fin j) : ¬H.Adj (tip n j x) (tip n j y) := by
    unfold H
    rw [comap_adj,sub_tip,sub_tip,adj_tip]
    rintro ⟨v,_,e⟩
    exact apart v _ e
  have ht : rows H = T ∘ f := by
    funext i
    ext v
    simp only [rows,H,mem_filter,mem_univ,true_and,comap_adj,sub_tip,sub_old,adj_tip,Function.comp_apply]
    exact ⟨fun ⟨_,h,e⟩ => (old n k).injective e ▸ h,fun h => ⟨_,h,rfl⟩⟩
  have hc : Decompose.core H=G := by
    ext x y
    change (Stars.attach G T).Adj (submap n f (old n j x)) (submap n f (old n j y)) ↔ G.Adj x y
    rw [sub_old,sub_old]
    refine ⟨?_,fun he => Or.inl (SimpleGraph.map_adj_apply.mpr he)⟩
    rintro (he|he)
    · exact SimpleGraph.map_adj_apply.mp he
    obtain ⟨z,_,he|he⟩ := Bundle.at_link he
    · exact (apart _ z.1 he.2).elim
    exact (apart _ z.1 he.2).elim
  exact (reconstruct H hi).symm.trans (by rw [ht,hc])

theorem sub_event (o : Fin n) (G : SimpleGraph (Fin N)) (e : Fin (n+k) ≃ Fin N)
    (he : ∀ i, e (tip n k i) ∈ J) (hg : IsHalfConnected G)
    (H : SimpleGraph (Fin n)) (T : Fans n k)
    (ha : Stars.attach H T=G.comap e) (f : Fin j ↪ Fin k) :
    |rel (Stars.attach H (T ∘ f)) - 1/2| ≤ pr G (changes J) := by
  let a := (submap n f).trans e.toEmbedding
  have hs : outside a ⊆ J := by
    intro y hy
    obtain ⟨v,rfl⟩ := e.surjective y
    obtain ⟨x|i,rfl⟩ := (finSumFinEquiv (m:=n) (n:=k)).surjective v
    · have hx : a (old n j x)=e (old n k x) := congrArg e (sub_old f x)
      exact ((mem_filter.mp hy).2 ⟨_,hx⟩).elim
    exact he i
  have hh := all_subsets hg hs
  rw [view_prob (old n j o) a G] at hh
  rw [← restrict_attach,ha]
  exact hh

#print axioms view_joined
#print axioms view_prob
#print axioms restrict_attach
#print axioms sub_event
end OMA.S_half_connected_spanning_subgraphs.Dom
