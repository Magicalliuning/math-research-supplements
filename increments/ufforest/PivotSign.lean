import PivotCut
namespace ForestPivot
open SimpleGraph ForestRoots
open OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1_H2_R1_H2_R1

variable {V : Type} [Fintype V] {G : SimpleGraph V} {P B : Edges V} {e f g : Sym2 V}

lemma splitPivot (P B : Edges V) (i j g : Sym2 V) (hg : g ∈ B) :
    let C := B \ {g}
    Z P B = Z P C + Z (insert g P) C ∧
    Z (insert i P) B = Z (insert i P) C + Z (insert i (insert g P)) C ∧
    Z (insert j P) B = Z (insert j P) C + Z (insert j (insert g P)) C ∧
    Z (insert i (insert j P)) B =
      Z (insert i (insert j P)) C + Z (insert i (insert j (insert g P))) C := by
  have hi := splitCount (insert i P) B g hg
  have hj := splitCount (insert j P) B g hg
  have hk := splitCount (insert i (insert j P)) B g hg
  dsimp only at hi hj hk
  rw [Set.insert_comm g i] at hi hk
  rw [Set.insert_comm g j] at hj hk
  exact ⟨splitCount P B g hg,hi,hj,hk⟩

lemma strictPivot (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hB : B ⊆ G.edgeSet)
    (hne : e ≠ f) (hd : Disjoint P B)
    (em : e ∉ P ∪ B) (fm : f ∉ P ∪ B) (hg : g ∈ B) :
    let n := Z P B
    let a := Z (insert e P) B
    let b := Z (insert f P) B
    let u := Z (insert e (insert f P)) B
    let C := B \ {g}
    let r := Z (insert g P) C
    let s := Z (insert e (insert g P)) C
    let t := Z (insert f (insert g P)) C
    a*b < n*u → 0 < r → 2*r ≤ n → 0 < a*r-n*s → 0 < b*r-n*t →
    2*r < n ∧ u+2*r ≤ n+s+t ∧ (n-a)*(n-b) < n*((n-r-(a-s))+(n-r-(b-t))) := by
  let C := B \ {g}
  have sub : P ∪ C ⊆ P ∪ B := Set.union_subset_union_right _ Set.sdiff_subset
  have heg : e ≠ g := fun h => em (Or.inr (h.symm ▸ hg))
  have hfg : f ≠ g := fun h => fm (Or.inr (h.symm ▸ hg))
  have ec : e ∉ P ∪ C := fun t => em (sub t)
  have fc : f ∉ P ∪ C := fun t => fm (sub t)
  have gc : g ∉ P ∪ C := fun t => t.elim (fun k => Set.disjoint_left.mp hd k hg)
    (fun k => k.2 rfl)
  obtain ⟨sn,sa,sb,su⟩ := splitPivot P B e f g hg
  let n := Z P B
  let a := Z (insert e P) B
  let b := Z (insert f P) B
  let u := Z (insert e (insert f P)) B
  let r := Z (insert g P) C
  let s := Z (insert e (insert g P)) C
  let t := Z (insert f (insert g P)) C
  dsimp only
  intro fail hr hr2 hx hy
  change a*b < n*u at fail
  change 0 < r at hr
  change 2*r ≤ n at hr2
  change 0 < a*r-n*s at hx
  change 0 < b*r-n*t at hy
  change n = Z P C + r at sn
  change a = Z (insert e P) C + s at sa
  change b = Z (insert f P) C + t at sb
  have triangle : u+2*r ≤ n+s+t := by
    have l := switchCount he hf (hB hg) hne heg hfg ec fc gc
    unfold u r s t
    rw [su,sn]
    unfold C at *
    linarith only [l]
  have nn : 0 ≤ n := Int.natCast_nonneg _
  refine ⟨?_,triangle,?_⟩
  · by_contra! q
    change n ≤ 2*r at q
    have eq : r = Z P C := by linarith only [sn,hr2,q]
    have le : s < Z (insert e P) C := by
      apply lt_of_mul_lt_mul_right _ hr.le
      rw [sa,le_antisymm q hr2] at hx
      linarith only [hx]
    have lf : t < Z (insert f P) C := by
      apply lt_of_mul_lt_mul_right _ hr.le
      rw [sb,le_antisymm q hr2] at hy
      linarith only [hy]
    have ep := transfer he (hB hg) heg ec gc hr eq le
    have fp := transfer hf (hB hg) hfg fc gc hr eq lf
    have ss : 0 < r-s := sub_pos.mpr (le.trans_eq (ep.trans eq.symm))
    have tt : 0 < r-t := sub_pos.mpr (lf.trans_eq (fp.trans eq.symm))
    have k := bridgeBound he hf (hB hg) hne heg hfg ec fc gc hr eq le lf
    dsimp only at k
    unfold u at fail
    rw [sn,sa,sb,su] at fail
    exact (not_le_of_gt fail) (sub_nonneg.mp ((mul_pos ss tt).le.trans k))
  · change (n-a)*(n-b) < n*((n-r-(a-s))+(n-r-(b-t)))
    linarith only [fail,mul_le_mul_of_nonneg_left triangle nn]

end ForestPivot
