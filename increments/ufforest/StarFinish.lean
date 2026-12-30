import StarTest
namespace ForestStar
open SimpleGraph ForestRoots ForestPivot

def Residual : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (P B : Set (Sym2 V)) (e f : Sym2 V),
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
    side P B e f → side P B f e → n*u ≤ a*b



set_option maxHeartbeats 500000 in
theorem coreOfResidual (r : Residual) : Core := by
  classical
  intro V _ G P B e f w separate
  obtain ⟨hp,hB,hd,he,hf,hne,hep,hfp,heb,hfb⟩ := w
  dsimp only
  intro hu tests
  by_contra! fail
  have em : e ∉ P ∪ B := fun k => k.elim hep heb
  have fm : f ∉ P ∪ B := fun k => k.elim hfp hfb
  have le : side P B e f := by
    apply required he hf hne hd em fm separate hu fail
    intro g hg
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,l,_⟩ := tests g hg
    exact sub_pos.mp l
  have lf : side P B f e := by
    have sp : ¬ ∃ x ∈ f, ∃ y ∈ e, (fromEdgeSet P).Reachable x y := by
      rintro ⟨x,hx,y,hy,hxy⟩
      exact separate ⟨y,hy,x,hx,hxy.symm⟩
    apply required hf he hne.symm hd fm em sp
      (by rw [Set.insert_comm f e]; exact hu)
      (by rw [Set.insert_comm f e,mul_comm (Z (insert f P) B)]; exact fail)
    intro g hg
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,m,_⟩ := tests g hg
    dsimp only
    simp only [Set.insert_comm f e]
    exact sub_pos.mp m
  exact not_le_of_gt fail (r V G P B e f ⟨hp,hB,hd,he,hf,hne,hep,hfp,heb,hfb⟩
    separate hu tests le lf)

theorem original (h : Residual) :
    OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1.H2 :=
  ForestPivot.original (coreOfResidual h)

end ForestStar
