import MarkedBonds

/-! Canonical pointed bridge deletion. Discard the edges from u to
the component of v after temporarily isolating u. -/
noncomputable section
open SimpleGraph Finset
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ} {X Y F D : Edges n} {u v : Fin n} {S : Set (Fin n)}

def pocket (u v : Fin n) (X : Edges n) := remSide v X {u}
def detach (u v : Fin n) (X : Edges n) := avoid X (pocket u v X)
def removed (u v : Fin n) (X : Edges n) := cut X (pocket u v X)
def fan (F : Edges n) (u v : Fin n) (Y : Edges n) :=
  cut F (side v (g Y)) ∩ allcross {u}

lemma stable.clear (h : stable X S) : avoid X S = X :=
  Subset.antisymm (avoid_sub _ _) (keep h Subset.rfl)

lemma side_empty (u : Fin n) : side u (g ∅) = {u} := by
  have h : stable (∅ : Edges n) {u} := stable_of_away (by simp)
  ext v
  exact ⟨fun r => (h.reach r).mp (Set.mem_singleton u),
    fun hv => (Set.mem_singleton_iff.mp hv).symm ▸ side_self _ _⟩

lemma pocket_out (hne : u ≠ v) (X : Edges n) : u ∉ pocket u v X := fun h =>
  Set.disjoint_left.mp (rem_out X (show v ∉ ({u} : Set (Fin n)) from hne.symm)) h
    (Set.mem_singleton u)

lemma pocket_back (u v : Fin n) (X : Edges n) :
    side v (g (detach u v X)) = pocket u v X := by
  ext t
  exact ⟨fun h => ((avoid_ok _ _).reach h).mp (side_self _ _),rem_reach⟩

lemma detach_sep (hne : u ≠ v) (hc : (g X).Connected) : sep u v (detach u v X) := by
  have h := other_side (v := u) (s := v) hc (empty_subset X) (by
    rw [side_empty]; exact hne.symm)
  rw [side_empty] at h
  constructor
  · intro t
    by_cases ht : t ∈ pocket u v X
    · exact Or.inr (rem_reach ht)
    exact Or.inl (h t ht)
  exact fun r => pocket_out hne X ((pocket_back u v X) ▸
    (show u ∈ side v (g (detach u v X)) from r.symm))

lemma removed_fan (hx : X ⊆ F) (u v : Fin n) :
    removed u v X ⊆ fan F u v (detach u v X) := by
  rw [fan,pocket_back]
  intro e he
  obtain ⟨ha,hb⟩ := mem_inter.mp he
  refine mem_inter.mpr ⟨mem_inter.mpr ⟨hx ha,hb⟩,?_⟩
  by_contra hn
  exact Finset.disjoint_left.mp (side_ok (avoid X {u}) v).away (mem_sdiff.mpr ⟨ha,hn⟩) hb

lemma removed_nonempty (hne : u ≠ v) (hc : (g X).Connected) :
    (removed u v X).Nonempty :=
  some_cross (cross_iff.mpr ⟨hne,fun h => pocket_out hne X (h.mpr (side_self _ _))⟩) hc

lemma fan_joins (hs : sep u v Y) (hd : D ⊆ fan F u v Y) (hp : D.Nonempty) :
    (g (Y ∪ D)).Connected := by
  obtain ⟨e,he⟩ := hp
  have hh : e ∈ allcross (side v (g Y)) := (mem_inter.mp (mem_inter.mp (hd he)).1).2
  have ht : touches (g Y) v u := fun i => (hs.1 i).symm
  have hf : (g (insert e Y)).Connected := by
    revert hh
    clear he
    refine Sym2.inductionOn e ?_
    intro i j h
    exact reach_when_insert h (move_touch ht (cross_iff.mp h).2)
  exact hf.mono (grow (insert_subset (mem_union_right _ he) subset_union_left))

lemma fan_pocket (hs : sep u v Y) (hd : D ⊆ fan F u v Y) :
    pocket u v (Y ∪ D) = side v (g Y) := by
  have he : avoid (Y ∪ D) {u} = avoid Y {u} := by
    ext e
    simp only [avoid,mem_sdiff,mem_union]
    exact ⟨fun h => ⟨h.1.resolve_right (fun he => h.2 (mem_inter.mp (hd he)).2),h.2⟩,
      fun h => ⟨Or.inl h.1,h.2⟩⟩
  unfold pocket remSide
  rw [he]
  ext w
  refine ⟨Reachable.mono (grow (avoid_sub _ _)),?_⟩
  intro hw
  have hn : w ∉ side u (g Y) := fun hu => hs.2
    ((show (g Y).Reachable u w from hu).trans (show (g Y).Reachable v w from hw).symm)
  apply weaken_avoid (Set.singleton_subset_iff.mpr (side_self Y u)) hn
  rw [(side_ok Y u).clear]
  exact hw

lemma fan_inverse (hs : sep u v Y) (hd : D ⊆ fan F u v Y) :
    detach u v (Y ∪ D) = Y ∧ removed u v (Y ∪ D) = D := by
  rw [detach,removed,fan_pocket hs hd]
  have hd' : D ⊆ allcross (side v (g Y)) :=
    fun _ he => (mem_inter.mp (mem_inter.mp (hd he)).1).2
  have hy := Finset.disjoint_left.mp (side_ok Y v).away
  constructor <;> ext e <;> simp only [avoid,cut,mem_sdiff,mem_inter,mem_union]
  · exact ⟨fun h => h.1.resolve_right (fun h' => h.2 (hd' h')),
      fun h => ⟨Or.inl h,hy h⟩⟩
  exact ⟨fun h => h.1.resolve_left (fun h' => hy h' h.2),
    fun h => ⟨Or.inr h,hd' h⟩⟩

#print axioms detach_sep
#print axioms fan_inverse
end OMA.S_half_connected_spanning_subgraphs.CutFlower
