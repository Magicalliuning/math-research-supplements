import JoinCounting
import CubeFlower

/-! A sunflower of connected graphs and their two-component refinements.
The common state is connected. A petal has exactly two components and is
labeled by the entire source-side vertex set, not just a separating edge. -/
noncomputable section
open SimpleGraph Finset CubeFlower
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
open Join
variable {n : ℕ}
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
abbrev Edges (n : ℕ) := Finset (Sym2 (Fin n))

def g (x : Edges n) : Graph n := fromEdgeSet ↑x
def side (s : Fin n) (H : Graph n) : Set (Fin n) := {v | H.Reachable s v}
def piece (G : Graph n) (s t : Fin n) (S : Set (Fin n)) : Set (Graph n) :=
  {H | H ≤ G ∧ ¬H.Connected ∧ touches H s t ∧ side s H = S}

theorem mass_graph (G : Graph n) (P : Graph n → Prop) :
    mass (G.edgeSet.toFinset) (fun x => P (g x)) =
      ({H : Graph n | H ≤ G ∧ P H}.ncard : ℚ) := by
  rw [mass_count, ← Set.ncard_coe_finset]
  congr 1
  symm
  refine Set.ncard_congr (fun H _ => H.edgeSet.toFinset) ?_ ?_ ?_
  · rintro H ⟨hle,hp⟩
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (Set.toFinset_subset_toFinset.mpr (edgeSet_mono hle)), ?_⟩
    simpa only [g, Set.coe_toFinset, fromEdgeSet_edgeSet] using hp
  · intro H K _ _ h
    exact edgeSet_injective (Set.toFinset_inj.mp h)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    have hs : (x : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
      rw [← Set.coe_toFinset G.edgeSet, Finset.coe_subset]
      exact mem_powerset.mp h₁
    have he : (g x).edgeSet = ↑x := by
      rw [g, edgeSet_fromEdgeSet]
      exact Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, G.not_isDiag_of_mem_edgeSet (hs h)⟩⟩
    refine ⟨g x, ⟨edgeSet_subset_edgeSet.mp (he.symm ▸ hs), h₂⟩, ?_⟩
    apply Finset.coe_injective
    rw [Set.coe_toFinset, he]

lemma same_side {H K : Graph n} {s t : Fin n}
    (hm : H ≤ K) (hw : touches H s t) (hn : ¬K.Connected) :
    side s H = side s K := by
  ext i
  refine ⟨fun h => Reachable.mono hm h, fun hi => ?_⟩
  rcases hw i with h|h
  · exact h
  have hst := (show K.Reachable s i from hi).trans (h.mono hm).symm
  exfalso
  apply hn
  rw [connected_iff_exists_forall_reachable]
  exact ⟨s, fun v => (hw v).elim (fun h => h.mono hm) (fun h => hst.trans (h.mono hm))⟩

lemma touches_mono {H K : Graph n} {s t : Fin n} (h : H ≤ K) (hw : touches H s t) :
    touches K s t := fun v => (hw v).imp (Reachable.mono h) (Reachable.mono h)

lemma mono_above (s t : Fin n) (L : Finset (Set (Fin n))) :
    Monotone (above (fun x : Edges n => (g x).Connected)
      (fun x => touches (g x) s t) (fun x => side s (g x)) L) := by
  intro x y hxy
  have hm : g x ≤ g y := fromEdgeSet_mono (Finset.coe_subset.mpr hxy)
  rintro (h|⟨hw,hl⟩)
  · exact Or.inl (Connected.mono hm h)
  by_cases hc : (g y).Connected
  · exact Or.inl hc
  · refine Or.inr ⟨touches_mono hm hw, ?_⟩
    change side s (g y) ∈ L
    rw [← same_side hm hw hc]
    exact hl

def parts (G : Graph n) (s t : Fin n) (S : Set (Fin n)) : ℚ :=
  (piece G s t S).ncard

lemma split_mass (G : Graph n) (s t : Fin n) :
    ∑ S, parts G s t S = ((splitSet G s t).ncard : ℚ) := by
  let A := fun x : Edges n => (g x).Connected
  let U := fun x : Edges n => touches (g x) s t
  let f := fun x : Edges n => side s (g x)
  have hp (S) : mass (G.edgeSet.toFinset) (petal A U f S) = parts G s t S :=
    mass_graph G (fun H => ¬H.Connected ∧ touches H s t ∧ side s H = S)
  have hu : above A U f univ = U := by
    funext x
    apply propext
    exact ⟨fun h => h.elim (fun hc v => Or.inl (hc s v)) (fun h => h.1),
      fun h => Or.inr ⟨h, mem_univ _⟩⟩
  have hh := upper_mass G.edgeSet.toFinset A U f univ
  rw [hu, show mass _ U = ((wired G s t).ncard : ℚ) from
    mass_graph G (fun H => touches H s t),
    show mass _ A = (connectingCount G : ℚ) from mass_graph G (fun H => H.Connected)] at hh
  simp_rw [hp] at hh
  rw [← split_plus_connected, Nat.cast_add] at hh
  linarith

theorem cut_flower (G : Graph n) (s t : Fin n) :
    Good (2^G.edgeSet.ncard) (connectingCount G) (parts G s t) := by
  have h := strong G.edgeSet.toFinset _ _ _ (mono_above s t)
  have hp (S : Set (Fin n)) :
      mass G.edgeSet.toFinset (petal (fun x => (g x).Connected)
        (fun x => touches (g x) s t) (fun x => side s (g x)) S) = parts G s t S :=
    mass_graph G (fun H => ¬H.Connected ∧ touches H s t ∧ side s H = S)
  rw [Set.ncard_eq_toFinset_card']
  simp_rw [hp] at h
  rw [mass_graph G (fun H => H.Connected)] at h
  exact h

#print axioms cut_flower
#print axioms split_mass
end OMA.S_half_connected_spanning_subgraphs.CutFlower
