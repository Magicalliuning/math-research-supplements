import RootStep

namespace ForestRoots
open SimpleGraph
variable {V : Type}

/-- Count background choices by adjoining the fixed edges. -/
lemma forestCount (P B T : Edges V) (hd : Disjoint P B) (X : Set (Edges V))
    (eq : ∀ F : Edges V, P ⊆ F → F ⊆ P ∪ B →
      ((fromEdgeSet (T ∪ F)).IsAcyclic ↔ F ∈ X))
    (sub : ∀ F ∈ X, P ⊆ F ∧ F ⊆ P ∪ B) :
    {F : Edges V | F ⊆ B ∧ (fromEdgeSet (T ∪ P ∪ F)).IsAcyclic}.ncard = X.ncard := by
  apply Set.ncard_congr (fun F _ => P ∪ F)
  · intro F hF
    apply (eq _ Set.subset_union_left (Set.union_subset_union_right _ hF.1)).mp
    rw [← Set.union_assoc]
    exact hF.2
  · intro F H hF hH h
    ext x
    by_cases hx : x ∈ P
    · exact iff_of_false (fun k => Set.disjoint_left.mp hd hx (hF.1 k))
        (fun k => Set.disjoint_left.mp hd hx (hH.1 k))
    have : x ∈ P ∪ F ↔ x ∈ P ∪ H := by rw [h]
    simpa [hx] using this
  · intro F hF
    obtain ⟨hp,hb⟩ := sub F hF
    have u : P ∪ (F \ P) = F := Set.union_sdiff_cancel hp
    refine ⟨F \ P,⟨fun _ h => (hb h.1).resolve_left h.2,?_⟩,u⟩
    rw [Set.union_assoc,u]
    exact (eq F hp hb).mpr hF

lemma singleSep (F : Edges V) (z : V) : sep F {z} := by
  intro x hx y hy _
  exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm

lemma avOne (F : Edges V) (z i : V) :
    avoids F {z} i ↔ ¬ (fromEdgeSet F).Reachable z i := by
  simp only [avoids,Finset.mem_singleton,forall_eq]
  exact not_congr reachable_comm

lemma extendOne (F : Edges V) (z x i : V)
    (hx : (fromEdgeSet F).Reachable x z) (hne : x ≠ i) (hm : s(x,i) ∉ F) :
    (fromEdgeSet (insert s(x,i) F)).IsAcyclic ↔
      (fromEdgeSet F).IsAcyclic ∧ avoids F {z} i := by
  rw [insert_iff F x i hne hm,avOne]
  exact and_congr_right fun _ => not_congr
    ⟨fun h => hx.symm.trans h,fun h => hx.trans h⟩

variable [DecidableEq V]
lemma avoidsAfter (F : Edges V) (z x i j : V)
    (hx : (fromEdgeSet F).Reachable x z) (hne : z ≠ j) :
    ¬ (fromEdgeSet (insert s(z,j) F)).Reachable x i ↔ avoids F (insert j {z}) i := by
  rw [reachAdd _ _ _ _ _ hne]
  constructor
  · intro h w hw r
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact h (Or.inr (Or.inl ⟨hx,r.symm⟩))
    · obtain rfl := Finset.mem_singleton.mp hw
      exact h (Or.inl (hx.trans r.symm))
  · intro h r
    rcases r with r|⟨_,r⟩|⟨_,r⟩
    · exact h z (by simp) (r.symm.trans hx)
    · exact h j (by simp) r.symm
    · exact h z (by simp) r.symm

variable [Fintype V]
/-- Both marked edges have an end in the same pinned tree. This also
covers equal ends, different parallel labels after pinning, and zero counts. -/
theorem incident (P B : Edges V) (x i z j : V) (hd : Disjoint P B)
    (hi : x ≠ i) (hj : z ≠ j) (h : s(x,i) ≠ s(z,j))
    (he : s(x,i) ∉ P ∪ B) (hf : s(z,j) ∉ P ∪ B)
    (hx : (fromEdgeSet P).Reachable x z) :
    let Z := fun Q : Edges V =>
      {F : Edges V | F ⊆ B ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard
    Z P * Z (insert s(x,i) (insert s(z,j) P)) ≤ Z (insert s(x,i) P) * Z (insert s(z,j) P) := by
  let Z := fun Q : Edges V =>
      {F : Edges V | F ⊆ B ∧ (fromEdgeSet (Q ∪ F)).IsAcyclic}.ncard
  have jm : j ∉ ({z} : Finset V) := by simp [hj.symm]
  have n : Z P = (pool P B {z}).ncard := by
    have t := forestCount P B ∅ hd (pool P B {z}) (by
      intro F hp hb
      rw [Set.empty_union]
      exact ⟨fun g => ⟨hp,hb,g,singleSep _ _⟩,fun g => g.2.2.1⟩)
      (fun _ g => ⟨g.1,g.2.1⟩)
    rw [Set.empty_union] at t
    exact t
  have first (u v : V) (hn : u ≠ v) (nm : s(u,v) ∉ P ∪ B)
      (r : (fromEdgeSet P).Reachable u z) :
      Z (insert s(u,v) P) = (free P B {z} v).ncard := by
    have t := forestCount P B {s(u,v)} hd (free P B {z} v) (by
      intro F hp hb
      rw [Set.singleton_union, extendOne F z u v (r.mono (fromEdgeSet_mono hp)) hn
        (fun g => nm (hb g))]
      exact ⟨fun g => ⟨⟨hp,hb,g.1,singleSep _ _⟩,g.2⟩,fun g => ⟨g.1.2.2.1,g.2⟩⟩)
      (fun _ g => ⟨g.1.1,g.1.2.1⟩)
    rw [Set.singleton_union] at t
    exact t
  have pair : Z (insert s(x,i) (insert s(z,j) P)) =
      (free P B (insert j {z}) i).ncard := by
    have t := forestCount P B {s(x,i),s(z,j)} hd (free P B (insert j {z}) i) (by
      intro F hp hb
      have hn : s(x,i) ∉ insert s(z,j) F :=
        fun a => he (hb ((Set.mem_insert_iff.mp a).resolve_left h))
      rw [Set.insert_union, Set.singleton_union,insert_iff _ _ _ hi hn,
        avoidsAfter F z x i j (hx.mono (fromEdgeSet_mono hp)) hj,
        extendOne F z z j .rfl hj (fun k => hf (hb k))]
      change _ ↔ F ∈ pool P B (insert j {z}) ∧ avoids F (insert j {z}) i
      rw [poolInsert _ _ _ _ jm]
      exact ⟨fun g => ⟨⟨⟨hp,hb,g.1.1,singleSep _ _⟩,g.1.2⟩,g.2⟩,
        fun g => ⟨⟨g.1.1.2.2.1,g.1.2⟩,g.2⟩⟩)
      (fun _ g => ⟨g.1.1,g.1.2.1⟩)
    rw [Set.insert_union,Set.singleton_union] at t
    exact t
  change Z P * Z _ ≤ Z _ * Z _
  rw [n,pair,first x i hi he hx, first z j hj hf .rfl,mul_comm (free P B {z} i).ncard]
  have k := (rootComparison P B {z} j jm).1 i
  rw [poolInsert _ _ _ _ jm] at k
  exact k

end ForestRoots
