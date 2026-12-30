import UFMeasure
import UFQuadratic

namespace ForestStep
open SimpleGraph
noncomputable section

variable {V : Type} (G : SimpleGraph V) (a b c d : V)

def records : Table :=
  let W := unmarked G s(a,b) s(c,d)
  { n := W.ncard
    p := linked W a b
    q := linked W c d
    a := linked W a c
    b := linked W b c
    c := linked W a d
    d := linked W b d
    tc := triple W a b c
    td := triple W a b d
    ta := triple W c d a
    tb := triple W c d b
    u := (pass W a b c d).ncard
    v := (pass W b a c d).ncard
    w := paired W a b c d
    z := shared W a b c d }

variable [Fintype V]

theorem gap_eq_response (hab : a ≠ b) :
    (records G a b c d).gap = response G s(a,b) s(c,d) c d := by
  rw [response_as_mass a b c d G hab]
  simp only [records, Table.gap, decompose_overlap]
  ring

theorem gap_eq_slack (he : s(a,b) ∈ G.edgeSet) (hf : s(c,d) ∈ G.edgeSet)
    (hne : s(a,b) ≠ s(c,d)) :
    (records G a b c d).gap = slack G s(a,b) s(c,d) := by
  rw [gap_eq_response G a b c d (show G.Adj a b from he).ne,slack_response G _ c d he hf hne]

theorem negative_requires_witness
    (he : s(a,b) ∈ G.edgeSet) (hf : s(c,d) ∈ G.edgeSet)
    (hne : s(a,b) ≠ s(c,d)) (hneg : slack G s(a,b) s(c,d) < 0) :
    0 < (records G a b c d).p ∧ ∃ x y : ℤ, (records G a b c d).second x y < 0 := by
  let W := unmarked G s(a,b) s(c,d)
  let m := records G a b c d
  have h : m.gap < 0 := by rw [show m.gap = _ from gap_eq_slack G a b c d he hf hne]; exact hneg
  have hn : 0 ≤ m.n := Int.natCast_nonneg _
  have hp : 0 < m.p := by
    have h0 : 0 ≤ m.p := mass_nat _ _
    rcases h0.eq_or_lt with h0|hp
    · have hb : m.w + m.z ≤ m.p := by
        change paired W a b c d + shared W a b c d ≤ linked W a b
        rw [add_comm, ← decompose_overlap]
        exact overlap_bound W a b c d
      exact False.elim ((not_le_of_gt h) (m.sign_when_disconnected hn h0.symm
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) hb))
    · exact hp
  refine ⟨hp,?_⟩
  by_contra! hpos
  exact (not_le_of_gt h) (m.sign_of_second hn hp
    (mass_nat _ _) (mass_nat _ _) (mass_nat _ _) (mass_nat _ _) hpos)

theorem failure_iff_negative_gap :
    ¬ OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.H2 ↔
    ∃ (A : Type) (_ : Fintype A) (H : SimpleGraph A) (i j k l : A),
      admissible H s(i,j) s(k,l) ∧ (records H i j k l).gap < 0 := by
  rw [response_iff]
  push Not
  constructor
  · rintro ⟨A,hA,H,i,j,k,l,hp,hg⟩
    let _ : Fintype A := hA
    refine ⟨A,hA,H,i,j,k,l,hp,?_⟩
    rw [gap_eq_response H i j k l (show H.Adj i j from hp.1).ne]
    exact hg
  · rintro ⟨A,hA,H,i,j,k,l,hp,hg⟩
    let _ : Fintype A := hA
    refine ⟨A,hA,H,i,j,k,l,hp,?_⟩
    rw [← gap_eq_response H i j k l (show H.Adj i j from hp.1).ne]
    exact hg

theorem failure_requires_signed_marks
    (h : ¬ OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.H2) :
    ∃ (A : Type) (_ : Fintype A) (H : SimpleGraph A) (i j k l : A),
      admissible H s(i,j) s(k,l) ∧ 0 < (records H i j k l).p ∧
      ∃ x y : ℤ, (records H i j k l).second x y < 0 := by
  obtain ⟨A,hA,H,i,j,k,l,hp,hg⟩ := failure_iff_negative_gap.mp h
  let _ : Fintype A := hA
  rw [gap_eq_slack H i j k l hp.1 hp.2.1 hp.2.2.1] at hg
  exact ⟨A,hA,H,i,j,k,l,hp,negative_requires_witness H i j k l hp.1 hp.2.1 hp.2.2.1 hg⟩

end
end ForestStep
