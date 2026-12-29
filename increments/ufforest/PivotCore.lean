import PivotFull
namespace ForestPivot
open SimpleGraph

/-- The residual on the four distinct pinned components. -/
def Core : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (P B : Set (Sym2 V)) (e f : Sym2 V),
    (P ⊆ G.edgeSet ∧ B ⊆ G.edgeSet ∧ Disjoint P B ∧
      e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ e ≠ f ∧
      e ∉ P ∧ f ∉ P ∧ e ∉ B ∧ f ∉ B) →
    ¬ (∃ i ∈ e, ∃ j ∈ f, (fromEdgeSet P).Reachable i j) →
    let n := Z P B
    let a := Z (insert e P) B
    let b := Z (insert f P) B
    let u := Z (insert e (insert f P)) B
    0 < u → (∀ g ∈ B,
      let C := B \ {g}
      let r := Z (insert g P) C
      let s := Z (insert e (insert g P)) C
      let t := Z (insert f (insert g P)) C
      let h := Z (insert e (insert f (insert g P))) C
      let D := n * (a*b/n+1) - a*b
      let x := a*r-n*s
      let y := b*r-n*t
      let l := s*u-a*h
      let m := t*u-b*h
      0 < r ∧ 2*r < n ∧ 0 < s ∧ 2*s < a ∧ 0 < t ∧ 2*t < b ∧ 2*h < u ∧
      u+2*r ≤ n+s+t ∧ (n-a)*(n-b) < n*((n-r-(a-s))+(n-r-(b-t))) ∧
      0 < x ∧ 0 < y ∧ 0 < l ∧ 0 < m ∧
      r*(n-r)*D ≤ x*y ∧ s*(a-s)*D ≤ x*l ∧
      t*(b-t)*D ≤ y*m ∧ h*(u-h)*D ≤ l*m) →
    n*u ≤ a*b


set_option maxHeartbeats 600000 in
theorem reduce (h : Core) : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro V _ G P B e f w separate
  obtain ⟨hp,hB,hd,he,hf,hne,hep,hfp,heb,hfb⟩ := w
  dsimp only
  intro hu conditions
  by_contra! fail
  change 0 < Z (insert e (insert f P)) B at hu
  change Z (insert e P) B * Z (insert f P) B <
      Z P B * Z (insert e (insert f P)) B at fail
  apply (not_le_of_gt fail)
  apply h V G P B e f ⟨hp,hB,hd,he,hf,hne,hep,hfp,heb,hfb⟩ separate hu
  intro g hg
  obtain ⟨hr,hr2,_,_,_,hx,hy,hl,hm,h1,h2,h3,h4⟩ := conditions g hg
  have em : e ∉ P ∪ B := fun k => k.elim hep heb
  have fm : f ∉ P ∪ B := fun k => k.elim hfp hfb
  obtain ⟨hr',tri,lb⟩ := strictPivot he hf hB hne hd em fm hg fail hr hr2 hx hy
  have hs := firstPositive he hB hne hd em fm hg hu fail hr hy
  have ht := firstPositive hf hB hne.symm hd fm em hg
    (by rw [Set.insert_comm f e]; exact hu)
    (by rw [Set.insert_comm f e,mul_comm (Z (insert f P) B)]; exact fail) hr hx
  let C := B \ {g}
  let r := Z (insert g P) C
  let s := Z (insert e (insert g P)) C
  let t := Z (insert f (insert g P)) C
  let u := Z (insert e (insert f P)) B
  let n := Z P B
  let a := Z (insert e P) B
  let b := Z (insert f P) B
  let z := Z (insert e (insert f (insert g P))) C
  obtain ⟨hs',hz',hl'⟩ := corner n a u r s z (a*b) hu hr hr' hs hx hl h2
  obtain ⟨ht',_,hm'⟩ := corner n b u r t z (a*b) hu hr hr' ht hy hm h3
  exact ⟨hr,hr',hs,hs',ht,ht',hz',tri,lb,hx,hy,hl',hm',h1,h2,h3,h4⟩

theorem original (h : Core) : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.H2 :=
  ForestRoots.sameCycleOfRemaining (reduce h)

end ForestPivot
