import Positions
import GraphModel
import Mathlib.Data.ENat.Lattice

/-! The list formulation of ordinary word representation.
Definitions follow the statement of wp-bipartite-graph at
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wp-bipartite-graph.lean
The statements about the even incidence graphs and the fixed-side minimum
are separate from that problem about crown graphs. -/

namespace Words6.ListWord
variable {V : Type} [DecidableEq V]

def IsRepresentedBy (G : SimpleGraph V) (k : ℕ) (w : List V) : Prop :=
  (∀ v : V, w.count v = k) ∧
    ∀ a b : V, a ≠ b → (G.Adj a b ↔ Alternate w a b)

noncomputable def representationNumber (G : SimpleGraph V) : ℕ∞ :=
  sInf {r : ℕ∞ | ∃ k : ℕ, 0 < k ∧ r = k ∧ ∃ w : List V, IsRepresentedBy G k w}

variable [Fintype V]

theorem packed_iff (G : SimpleGraph V) (k : ℕ) :
    Packed G.Adj k ↔ ∃ w : List V, IsRepresentedBy G k w := by
  constructor
  · rintro ⟨p,mono,edge⟩
    have h := fun a => read_chart p a (mono a)
    refine ⟨read p,fun a => (h a).size,fun a b ne => ?_⟩
    have comp : ∀ (a b : V) (i j : Fin k),
        p (a,i) < p (b,j) ↔ column p a i.val < column p b j.val := by
      intro a b i j
      rw [column_val,column_val]
      rfl
    exact (edge _ _ ne).trans ((or_congr (starts_iff comp a b).symm
        (starts_iff comp b a).symm).trans
      (charts_alt (h a) (h b) ne ((h a).apart (h b) ne)))
  · rintro ⟨w,m,e⟩
    choose X hX using (fun a => from_counts (m a))
    apply Together.pack (B := w.length) (Z := X)
    refine ⟨fun a => (hX a).runs,fun a b ne => ?_⟩
    have d := (hX a).apart (hX b) ne
    exact ⟨d,(e a b ne).trans (charts_alt (hX a) (hX b) ne d).symm⟩

theorem le_of_packed {G : SimpleGraph V} {k : ℕ} (p : 0 < k) (h : Packed G.Adj k) :
    representationNumber G ≤ (k : ℕ∞) :=
  sInf_le ⟨k,p,rfl,(packed_iff G k).mp h⟩

theorem exact_number {G : SimpleGraph V} {k : ℕ} (h : graphNumber G k) :
    representationNumber G = (k : ℕ∞) := by
  apply le_antisymm (le_of_packed h.1 h.2.1)
  apply le_sInf
  rintro _ ⟨j,hj,rfl,v⟩
  apply ENat.natCast_le_natCast.mpr
  by_contra! lt
  exact h.2.2 j hj lt ((packed_iff G j).mpr v)

theorem of_relation {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {E : L → R → Prop} {k : ℕ} (h : Number E k) :
    representationNumber (graph E) = (k : ℕ∞) :=
  exact_number ((graph_number _ _).mpr h)

#print axioms packed_iff
#print axioms exact_number
end Words6.ListWord
