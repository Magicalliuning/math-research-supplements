import FirstBundle
import BundleBits

/-! Exact two-state recursion under removal of the first bundle.
The all-closed choice contributes to separation exactly when the
contracted network is connected. -/
noncomputable section
open SimpleGraph Finset BitEntropy
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ} {W R X D : Edges n} {s t i j v : Fin n}

lemma Bundle.same (h : Bundle W D s v) (hw : W ⊆ X) (ho : (X ∩ D).Nonempty)
    (i j : Fin n) :
    (g X).Reachable i j ↔ (g (X ∪ D)).Reachable i j := by
  refine ⟨Reachable.mono (grow subset_union_left),?_⟩
  intro hr
  have hv := h.link hw ho
  have he : (g X).Reachable i s ↔ (g X).Reachable i v :=
    ⟨fun a => a.trans hv,fun a => a.trans hv.symm⟩
  exact (reach_prop _ (h.propagate hw _ (fun _ _ ha => reach_iff i ha) he) hr).mp
    (Reachable.refl _)

lemma Bundle.opened (h : Bundle W D s v) (hw : W ⊆ X) (ho : (X ∩ D).Nonempty)
    (t : Fin n) :
    (joins X ↔ joins (X ∪ D)) ∧ (sep s t X ↔ sep s t (X ∪ D)) := by
  have hm := grow (show X ⊆ X ∪ D from subset_union_left)
  refine ⟨⟨Connected.mono hm,fun hc => finish_touch (h.covers hw hc) (h.link hw ho)⟩,?_⟩
  exact ⟨fun a => ⟨touches_mono hm a.1,fun b => a.2 ((h.same hw ho _ _).mpr b)⟩,
    fun a => ⟨fun j => (a.1 j).imp (h.same hw ho _ _).mpr (h.same hw ho _ _).mpr,
      fun b => a.2 (b.mono hm)⟩⟩

lemma Bundle.nonempty_states (h : Bundle W D s v) {Y : Edges n} (hy : Y ⊆ D)
    (hn : Y.Nonempty) (x : Edges n) (t : Fin n) :
    (joins (W ∪ Y ∪ x) ↔ joins (W ∪ D ∪ x)) ∧
    (sep s t (W ∪ Y ∪ x) ↔ sep s t (W ∪ D ∪ x)) := by
  obtain ⟨e,he⟩ := hn
  have ho : ((W ∪ Y ∪ x) ∩ D).Nonempty :=
    ⟨e,mem_inter.mpr ⟨mem_union_left _ (mem_union_right _ he),hy he⟩⟩
  have hh := h.opened (subset_union_left.trans subset_union_left) ho t
  have heq : W ∪ Y ∪ x ∪ D = W ∪ D ∪ x := by
    rw [union_right_comm,union_assoc W,union_eq_right.mpr hy]
  rwa [heq] at hh

lemma closed_side (s : Fin n) {x : Edges n} (hx : x ⊆ R \ cut R (side s (g W))) :
    side s (g (W ∪ x)) = side s (g W) := by
  have hs : stable (W ∪ x) (side s (g W)) := by
    apply stable_of_away
    rw [Finset.disjoint_union_left]
    refine ⟨(side_ok W s).away,Finset.disjoint_left.mpr ?_⟩
    intro e he h
    obtain ⟨hm,hn⟩ := mem_sdiff.mp (hx he)
    exact hn (mem_inter.mpr ⟨hm,h⟩)
  ext i
  exact ⟨fun h => (hs.reach (i := s) (j := i) h).mp (side_self _ _),
    fun h => Reachable.mono (grow subset_union_left) h⟩

lemma Bundle.closed (h : Bundle W (cut R (side s (g W))) s v) (hn : ¬(g W).Reachable s t)
    {x : Edges n} (hx : x ⊆ R \ cut R (side s (g W))) :
    ¬joins (W ∪ x) ∧ (sep s t (W ∪ x) ↔ joins (W ∪ cut R (side s (g W)) ∪ x)) := by
  have heq := closed_side s hx
  have hr : ¬(g (W ∪ x)).Reachable s t := by
    change t ∉ side s (g (W ∪ x))
    rw [heq]
    exact hn
  have h₀ : ¬(g (W ∪ x)).Connected := fun hc => hr (hc s t)
  rw [union_right_comm W (cut R _)]
  refine ⟨h₀,?_,?_⟩
  · intro ha
    obtain ⟨e,he⟩ := h.nonempty
    have hb : bond s (side s (g W)) (g (W ∪ x)) :=
      ⟨⟨h₀,t,ha.1⟩,heq⟩
    have hc := ((cut_rules s).hit (mem_inter.mp he).2 hb).2
    exact Connected.mono (grow (insert_subset (mem_union_right _ he) subset_union_left)) hc
  intro hc
  exact ⟨two_split ⟨h₀,v,h.covers subset_union_left hc⟩ hr,hr⟩

theorem bundle_counts (h : Bundle W (cut R (side s (g W))) s v)
    (hn : ¬(g W).Reachable s t) :
    let D := cut R (side s (g W))
    let C := cnt (R \ D) (W ∪ D) joins
    let B := cnt (R \ D) (W ∪ D) (sep s t)
    cnt R W joins = (2^D.card-1)*C ∧
    cnt R W (sep s t) = C + (2^D.card-1)*B := by
  dsimp only
  have hd : cut R (side s (g W)) ⊆ R := inter_subset_left
  constructor
  · rw [collapse hd, cnt_zero (fun x hx => (h.closed hn hx).1),zero_add]
    exact fun _ hy hne => cnt_congr fun x _ => (h.nonempty_states hy hne x t).1
  · rw [collapse hd,cnt_congr (fun _ hx => (h.closed hn hx).2)]
    exact fun _ hy hne => cnt_congr fun x _ => (h.nonempty_states hy hne x t).2

#print axioms bundle_counts
end OMA.S_half_connected_spanning_subgraphs.CutFlower
