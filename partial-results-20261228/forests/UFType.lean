import Mathlib

/-
This file contains only the definitions needed by the proof under investigation.
The statements of numForests and H2 are transcribed from the OMA repository
(commit c49983b336943f05d9fb75cf317c9decd76736a1, Apache-2.0). No appeal is made
to the unproved main declaration in the upstream statement.
-/

namespace OMA.S_opg_negative_association_in_uniform_forests

noncomputable def numForests {V : Type*} (G : SimpleGraph V) (S : Set (Sym2 V)) : ℕ :=
  {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsAcyclic ∧ S ⊆ F}.ncard

end OMA.S_opg_negative_association_in_uniform_forests

namespace OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f → ¬ G.IsBridge e → ¬ G.IsBridge f →
    (∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ e ∈ p.edges ∧ f ∈ p.edges) →
    numForests G {e, f} *
      {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧
        (∅ : Set (Sym2 V)) ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}.ncard ≤
    numForests G {f} *
      {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧
        ({e} : Set (Sym2 V)) ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}.ncard

end OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1
