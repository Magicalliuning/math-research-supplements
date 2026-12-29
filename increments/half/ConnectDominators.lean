import ThinDominators

/-! Join a dominating set by adding at most two vertices per component
merge. Express the cost using separated representatives in the old set. -/
namespace OMA.S_half_connected_spanning_subgraphs.Dom
open SimpleGraph Finset Cuts Retain
open scoped Classical
variable {n : ℕ} {F : SimpleGraph (Fin n)} {R S U : Finset (Fin n)}

structure Projection (F : SimpleGraph (Fin n)) (R : Finset (Fin n))
    (p : Fin n → Fin n) : Prop where
  image : ∀ x, p x ∉ R
  fixed : ∀ x, x ∉ R → p x=x
  edge : ∀ x, x ∈ R → F.Adj x (p x)

lemma project (h : Dominates F R) : ∃ p, Projection F R p := by
  let p := fun x => if hx : x∈R then (h x hx).choose else x
  refine ⟨p,?_,?_,?_⟩
  · intro x;unfold p;split
    next hx => exact (h _ hx).choose_spec.1
    next hx => exact hx
  · intro x hx;unfold p;rw [dif_neg hx]
  intro x hx;unfold p;rw [dif_pos hx];exact (h _ hx).choose_spec.2

variable {p : Fin n → Fin n}

lemma project_path (h : Projection F R p) (hs : S ⊆ R) {x : Fin n} (hx : x∉S) :
    (rest F S).Reachable x (p x) := by
  by_cases he : x∈R
  · exact Adj.reachable (show (rest F S).Adj x (p x)
      from ⟨h.edge _ he,hx,fun hh => h.image _ (hs hh)⟩)
  rw [h.fixed x he]

lemma find_edge (hg : F.Connected) (h : Projection F R p) (hn : ¬Joined F R) :
    ∃ x y, F.Adj x y ∧ ¬(rest F R).Reachable (p x) (p y) := by
  by_contra! he
  apply hn
  intro i hi j hj
  let Q := fun v => (rest F R).Reachable i (p v)
  have ht : ∀ x y, F.Adj x y → (Q x ↔ Q y) :=
    fun x y e => ⟨fun u => u.trans (he x y e),fun u => u.trans (he x y e).symm⟩
  have h0 : Q i := by unfold Q;rw [h.fixed _ hi]
  have hh := (stable_reach F Q ht (hg i j)).mp h0
  unfold Q at hh
  rwa [h.fixed _ hj] at hh

lemma move_reps (h : Projection F R p) (hs : S ⊆ R) (hu : Spread F S S U) :
    Spread F R S (U.image p) ∧ (U.image p).card=U.card := by
  have key (i) (hi : i∈U) (j) (hj : j∈U)
      (e : (rest F S).Reachable (p i) (p j)) : i=j :=
    hu.2 _ hi _ hj ((project_path h hs (hu.1 _ hi)).trans
      (e.trans (project_path h hs (hu.1 _ hj)).symm))
  refine ⟨⟨?_,?_⟩,card_image_of_injOn ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h.image i
  · intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact congrArg p (key _ hi _ hj he)
  intro i hi j hj e
  exact key _ hi _ hj (by rw [e])

lemma more_reps (hs : S ⊆ R) (hu : Spread F R S U) {i j : Fin n}
    (hi : i∉R) (hj : j∉R)
    (hnew : (rest F S).Reachable i j) (hold : ¬(rest F R).Reachable i j) :
    ∃ V, Spread F R R V ∧ V.card=U.card+1 := by
  have h : Spread F R R U := ⟨hu.1,fun _ hx _ hy e =>
    hu.2 _ hx _ hy (e.mono (rest_anti F hs))⟩
  by_cases hh : ∀ x ∈ U, ¬(rest F R).Reachable i x
  · exact ⟨_,add_rep h hi hh⟩
  push Not at hh
  obtain ⟨x,hx,he⟩ := hh
  have h' : ∀ y ∈ U, ¬(rest F R).Reachable j y := by
    intro y hy hv
    have ha := rest_anti F hs
    have hxy := hu.2 _ hx _ hy ((he.symm.mono ha).trans (hnew.trans (hv.mono ha)))
    subst y
    exact hold (he.trans hv.symm)
  exact ⟨_,add_rep h hj h'⟩

lemma dom_sub (h : Dominates F R) (hs : S ⊆ R) : Dominates F S := by
  intro x hx
  obtain ⟨w,hw,he⟩ := h _ (hs hx)
  exact ⟨w,fun hh => hw (hs hh),he⟩

theorem join (hg : F.Connected) (R : Finset (Fin n)) (hd : Dominates F R) :
    ∃ T ⊆ R, Joined F T ∧ ∃ U, Spread F R R U ∧ (R \ T).card ≤ 2*U.card := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hj : Joined F R
    · exact ⟨R,Subset.refl _,hj,∅,by simp [Spread],by simp⟩
    obtain ⟨p,hp⟩ := project hd
    obtain ⟨x,y,e,hno⟩ := find_edge hg hp hj
    let S := R \ {x,y}
    have hs : S ⊆ R := sdiff_subset
    have hx : x ∉ S := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
    have hy : y ∉ S := fun h => (mem_sdiff.mp h).2 (by simp)
    have hpath : (rest F S).Reachable (p x) (p y) :=
      (project_path hp hs hx).symm.trans
        ((Adj.reachable (show (rest F S).Adj x y from ⟨e,hx,hy⟩)).trans (project_path hp hs hy))
    have hss : S ⊂ R := ⟨hs,fun hh => hno (hpath.mono (rest_anti F hh))⟩
    obtain ⟨T,ht,hc,U,hu,hh⟩ := ih S hss (dom_sub hd hs)
    obtain ⟨hU,hsz⟩ := move_reps hp hs hu
    obtain ⟨V,hv,hsize⟩ := more_reps hs hU (hp.image x) (hp.image y) hpath hno
    refine ⟨T,ht.trans hs,hc,V,hv,?_⟩
    have h₁ := card_sdiff_add_card_eq_card ht
    have h₂ := card_sdiff_add_card_eq_card (ht.trans hs)
    have h₃ : R.card ≤ S.card+2 := by
      have ha := card_le_card_sdiff_add_card (s:=R) (t:={x,y})
      rw [card_pair e.ne] at ha
      exact ha
    omega

#print axioms move_reps
#print axioms more_reps
#print axioms join
end OMA.S_half_connected_spanning_subgraphs.Dom
