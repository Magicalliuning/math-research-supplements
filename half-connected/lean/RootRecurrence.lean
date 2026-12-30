import DegreeBound

/-!
Rooted connected-subgraph recurrence using the exact upstream definitions.
A subset of vertices is represented by a Finset. Its graph keeps the
original vertex type, with all vertices off the subset isolated.
-/

open SimpleGraph Finset
open scoped Classical

namespace OMA.S_half_connected_spanning_subgraphs

namespace RootDP
noncomputable section

variable {n : ℕ} {G H A B : SimpleGraph (Fin n)} {S T : Finset (Fin n)} {r : Fin n}

def inside (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ i ∈ S ∧ j ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def count (G : SimpleGraph (Fin n)) (r : Fin n) (S : Finset (Fin n)) : ℕ :=
  {H : SimpleGraph (Fin n) | H ≤ inside G S ∧ ∀ i ∈ S, H.Reachable r i}.ncard

def part (H : SimpleGraph (Fin n)) (r : Fin n) : Finset (Fin n) :=
  univ.filter fun i => H.Reachable r i

lemma part_iff {i : Fin n} : i ∈ part H r ↔ H.Reachable r i := by simp [part]

lemma root_mem (H : SimpleGraph (Fin n)) (r : Fin n) : r ∈ part H r :=
  part_iff.mpr (Reachable.refl _)

lemma inside_le (h : H ≤ inside G S) : H ≤ G := fun _ _ e => (h e).1

lemma inside_mono (h : T ⊆ S) : inside G T ≤ inside G S :=
  fun _ _ e => ⟨e.1, h e.2.1, h e.2.2⟩

private lemma trace_back
    (h : ∀ i j, H.Adj i j → i ∈ T → j ∈ T ∧ A.Adj i j)
    {i j : Fin n} (w : H.Walk i j) (hj : j ∈ T) : i ∈ T ∧ A.Reachable j i := by
  induction w with
  | nil => exact ⟨hj, Reachable.refl _⟩
  | cons e _ ih =>
    obtain ⟨hv, hr⟩ := ih hj
    obtain ⟨hu, ha⟩ := h _ _ e.symm hv
    exact ⟨hu, hr.trans ha.reachable⟩

private lemma in_component (hr : r ∈ S) (h : H ≤ inside G S) :
    part H r ⊆ S := by
  intro i hi
  obtain ⟨w⟩ := (part_iff.mp hi).symm
  exact (trace_back (A := G) (fun _ _ e _ => ⟨(h e).2.2, (h e).1⟩) w hr).1

private lemma rooted_in_component (he : part H r = T) (i : Fin n) (hi : i ∈ T) :
    (inside H T).Reachable r i := by
  subst T
  have hs : ∀ x y, H.Adj x y → x ∈ part H r →
      y ∈ part H r ∧ (inside H (part H r)).Adj x y := by
    intro x y e hx
    have hy := part_iff.mpr ((part_iff.mp hx).trans e.reachable)
    exact ⟨hy, e, hx, hy⟩
  obtain ⟨w⟩ := (part_iff.mp hi).symm
  exact (trace_back hs w (root_mem H r)).2

private lemma restore (h : H ≤ inside G S) (he : part H r = T) :
    inside H T ⊔ inside H (S \ T) = H := by
  apply le_antisymm
  · exact sup_le (fun _ _ e => e.1) (fun _ _ e => e.1)
  · intro i j e
    have hi : i ∈ T ↔ j ∈ T := by
      rw [← he, part_iff, part_iff]
      exact ⟨fun hr => hr.trans e.reachable, fun hr => hr.trans e.symm.reachable⟩
    by_cases ht : i ∈ T
    · exact Or.inl ⟨e, ht, hi.mp ht⟩
    · exact Or.inr ⟨e, mem_sdiff.mpr ⟨(h e).2.1, ht⟩,
        mem_sdiff.mpr ⟨(h e).2.2, mt hi.mpr ht⟩⟩

private lemma left_inside (ha : A ≤ inside G T) (hb : B ≤ inside G (S \ T)) :
    inside (A ⊔ B) T = A := by
  apply le_antisymm
  · intro i j e
    rcases e.1 with ea | eb
    · exact ea
    · exact False.elim ((mem_sdiff.mp (hb eb).2.1).2 e.2.1)
  · intro i j e
    exact ⟨Or.inl e, (ha e).2⟩

private lemma right_inside (ha : A ≤ inside G T) (hb : B ≤ inside G (S \ T)) :
    inside (A ⊔ B) (S \ T) = B := by
  apply le_antisymm
  · intro i j e
    rcases e.1 with ea | eb
    · exact False.elim ((mem_sdiff.mp e.2.1).2 (ha ea).2.1)
    · exact eb
  · intro i j e
    exact ⟨Or.inr e, (hb e).2⟩

private lemma part_join (hr : r ∈ T) (ha : A ≤ inside G T)
    (hc : ∀ i ∈ T, A.Reachable r i) (hb : B ≤ inside G (S \ T)) :
    part (A ⊔ B) r = T := by
  have hs : ∀ i j, (A ⊔ B).Adj i j → i ∈ T → j ∈ T ∧ A.Adj i j := by
    intro i j e hi
    rcases e with ea | eb
    · exact ⟨(ha ea).2.2, ea⟩
    · exact False.elim ((mem_sdiff.mp (hb eb).2.1).2 hi)
  ext i
  rw [part_iff]
  constructor
  · intro hi
    obtain ⟨w⟩ := hi.symm
    exact (trace_back hs w hr).1
  · intro hi
    exact (hc i hi).mono le_sup_left

/-- The graph in the root component and the residual graph may be chosen
    independently once the vertex set of the component is fixed. -/
theorem fiber (G : SimpleGraph (Fin n)) (hr : r ∈ T) (ht : T ⊆ S) :
    {H : SimpleGraph (Fin n) | H ≤ inside G S ∧ part H r = T}.ncard =
    count G r T * 2 ^ (inside G (S \ T)).edgeSet.ncard := by
  unfold count
  rw [← all_count, ← Set.ncard_prod]
  refine Set.ncard_congr (fun H _ => (inside H T, inside H (S \ T))) ?_ ?_ ?_
  · rintro H ⟨h, he⟩
    refine ⟨⟨?_, rooted_in_component he⟩, ?_⟩
    · exact fun _ _ e => ⟨inside_le h e.1, e.2⟩
    · exact fun _ _ e => ⟨inside_le h e.1, e.2⟩
  · intro H K h k he
    have hh := congrArg (fun p : SimpleGraph (Fin n) × SimpleGraph (Fin n) =>
      p.1 ⊔ p.2) he
    exact (restore h.1 h.2).symm.trans (hh.trans (restore k.1 k.2))
  · rintro ⟨A, B⟩ ⟨⟨ha, hc⟩, hb⟩
    have h1 := ha.trans (inside_mono ht)
    have h2 := hb.trans (inside_mono Finset.sdiff_subset)
    exact ⟨A ⊔ B, ⟨sup_le h1 h2, part_join hr ha hc hb⟩,
      Prod.ext (left_inside ha hb) (right_inside ha hb)⟩

def subs (S : Finset (Fin n)) (r : Fin n) :=
  S.powerset.filter fun T => r ∈ T

theorem recurrence (G : SimpleGraph (Fin n)) (hr : r ∈ S) :
    2 ^ (inside G S).edgeSet.ncard =
      ∑ T ∈ subs S r, count G r T * 2 ^ (inside G (S \ T)).edgeSet.ncard := by
  let D := {H : SimpleGraph (Fin n) | H ≤ inside G S}
  let s := (Set.toFinite D).toFinset
  have hs (H : SimpleGraph (Fin n)) : H ∈ s ↔ H ≤ inside G S :=
    (Set.toFinite D).mem_toFinset
  have ht : (s : Set (SimpleGraph (Fin n))).MapsTo (fun H => part H r) (subs S r) := by
    intro H h
    exact mem_filter.mpr ⟨mem_powerset.mpr (in_component hr ((hs H).mp h)), root_mem _ _⟩
  have hc : s.card = 2 ^ (inside G S).edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, ← all_count]
    exact congrArg Set.ncard (Set.ext hs)
  rw [← hc, Finset.card_eq_sum_card_fiberwise ht]
  refine Finset.sum_congr rfl ?_
  intro T hT
  obtain ⟨hps, hrt⟩ := mem_filter.mp hT
  rw [← fiber G hrt (mem_powerset.mp hps), ← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  apply Set.ext
  intro H
  exact Finset.mem_filter.trans (and_congr (hs H) Iff.rfl)

lemma inside_full (G : SimpleGraph (Fin n)) : inside G univ = G := by
  apply le_antisymm
  · exact fun _ _ e => e.1
  · exact fun _ _ e => ⟨e, mem_univ _, mem_univ _⟩

theorem count_full (G : SimpleGraph (Fin n)) (r : Fin n) :
    count G r univ = connectingCount G := by
  unfold count connectingCount
  rw [inside_full]
  apply congrArg Set.ncard
  ext H
  refine and_congr Iff.rfl ⟨?_, fun hc i _ => hc.preconnected r i⟩
  intro h
  rw [connected_iff_exists_forall_reachable]
  exact ⟨r, fun i => h i (mem_univ i)⟩

#print axioms fiber
#print axioms recurrence
#print axioms count_full

end
end RootDP
end OMA.S_half_connected_spanning_subgraphs
