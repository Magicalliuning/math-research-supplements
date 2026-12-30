import PivotParallel
namespace ForestPivot
open SimpleGraph
open OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P B : ForestRoots.Edges V} {e f g : Sym2 V}

lemma firstPositive (he : e ∈ G.edgeSet) (hB : B ⊆ G.edgeSet)
    (hne : e ≠ f) (hd : Disjoint P B)
    (em : e ∉ P ∪ B) (fm : f ∉ P ∪ B) (hg : g ∈ B) :
    let n := Z P B
    let a := Z (insert e P) B
    let b := Z (insert f P) B
    let u := Z (insert e (insert f P)) B
    let C := B \ {g}
    let r := Z (insert g P) C
    let t := Z (insert f (insert g P)) C
    0 < u → a*b < n*u → 0 < r → 0 < b*r-n*t →
    0 < Z (insert e (insert g P)) C := by
  dsimp only
  intro hp fail hr hy
  obtain ⟨n,a,b,u⟩ := splitPivot P B e f g hg
  have sub : P ∪ (B \ {g}) ⊆ P ∪ B := Set.union_subset_union_right _ Set.sdiff_subset
  rw [n,a,b,u] at fail
  rw [u] at hp
  rw [n,b] at hy
  exact noParallel he (hB hg) (fun h => em (Or.inr (h.symm ▸ hg))) hne
    (fun h => fm (Or.inr (h ▸ hg))) (fun k => em (sub k))
    (fun t => t.elim (fun k => Set.disjoint_left.mp hd k hg) (fun k => k.2 rfl))
    hr hp fail (sub_pos.mp hy)

lemma corner (n a u r s h v : ℤ)
    (hu : 0 < u) (hr : 0 < r) (hr2 : 2*r < n)
    (hs : 0 < s) (hx : 0 < a*r-n*s) (hl : 0 ≤ s*u-a*h)
    (q : s*(a-s)*(n*(v/n+1)-v) ≤ (a*r-n*s)*(s*u-a*h)) :
    2*s < a ∧ 2*h < u ∧ 0 < s*u-a*h := by
  have hn : 0 < n := by omega
  have sa : 2*s < a := by
    apply lt_of_mul_lt_mul_right _ hr.le
    linarith only [hx,mul_lt_mul_of_pos_right hr2 hs]
  have ha : 0 < a := by omega
  have uh : 2*h < u := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [hl,mul_lt_mul_of_pos_right sa hu]
  have d : 0 < n*(v/n+1)-v := by
    apply sub_pos.mpr
    rw [mul_comm n]
    exact (Int.ediv_lt_iff_lt_mul hn).mp (by omega)
  exact ⟨sa,uh,pos_of_mul_pos_right
    ((mul_pos (mul_pos hs (sub_pos.mpr (show s < a by omega))) d).trans_le q) hx.le⟩

end ForestPivot
