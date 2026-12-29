import Contour
import ClassificationByOrder
/-!
The classification using original vertex names, a separately formed
characteristic tree and leaf cycle, and an ordinary colour on each edge.
-/
namespace Halin.Whole
open Contour
variable {V : Type} {G : SimpleGraph V} {q : Nat}

def StandardColouring (G : SimpleGraph V) (q : Nat) :=
  ∃ c : ∀ x y, G.Adj x y → Fin q,
    (∀ x y (a : G.Adj x y), c x y a = c y x a.symm) ∧
    (∀ x y z (a : G.Adj x y) (b : G.Adj x z), y ≠ z → c x y a ≠ c x z b) ∧
    (∀ u v w x y (a : G.Adj u v) (b : G.Adj v w) (d : G.Adj w x) (e : G.Adj x y),
      u ≠ v → u ≠ w → u ≠ x → v ≠ w → v ≠ x → v ≠ y → w ≠ x → w ≠ y → x ≠ y →
      c u v a = c w x d → c v w b ≠ c x y e)

theorem standard_iff : StandardColouring G q ↔ Colourable G.Adj q := by
  rw [colourable_iff (fun x => G.loopless.irrefl x)]
  constructor
  · rintro ⟨c,sy,p,star⟩
    let E := fun x (i : Fin q) y => ∃ a : G.Adj x y, c x y a = i
    refine ⟨E,⟨?_,?_,?_⟩,?_,?_⟩
    · rintro x i y ⟨a,rfl⟩
      exact ⟨a.symm,(sy _ _ a).symm⟩
    · rintro x i j y ⟨a,rfl⟩ ⟨b,rfl⟩; rfl
    · funext x y
      exact propext ⟨fun ⟨_,a,_⟩ => a,fun a => ⟨_,a,rfl⟩⟩
    · rintro x i y z ⟨a,rfl⟩ ⟨b,h⟩
      exact Classical.byContradiction (fun n => p x y z a b n h.symm)
    · rintro u v w x y i j _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨d,s⟩ ⟨e,t⟩ h1 h2 h3 h4 h5 h6 h7 h8 h9
      exact star u v w x y a b d e h1 h2 h3 h4 h5 h6 h7 h8 h9 s.symm t.symm
  · rintro ⟨E,g,p,star⟩
    have ex : ∀ x y, G.Adj x y → ∃ i, E x i y := by
      intro x y a
      rw [← g.support] at a
      exact a
    choose c hc using ex
    refine ⟨c,fun x y a => g.unique (g.rev (hc x y a)) (hc y x a.symm),?_,?_⟩
    · intro x y z a b n h
      have e := hc x y a
      rw [h] at e
      exact n (p e (hc x z b))
    · intro u v w x y a b d e h1 h2 h3 h4 h5 h6 h7 h8 h9 eq1 eq2
      have f := hc u v a
      have k := hc v w b
      have n : c u v a ≠ c v w b := by
        intro h
        rw [h] at f
        exact h2 (p (g.rev f) k)
      exact star n f k (eq1.symm ▸ hc w x d) (eq2.symm ▸ hc x y e)
        h1 h2 h3 h4 h5 h6 h7 h8 h9

def StarIndex (G : SimpleGraph V) (q : Nat) :=
  StandardColouring G q ∧ ∀ k, k < q → ¬ StandardColouring G k

theorem standard_index_iff : StarIndex G q ↔ Index G.Adj q := by
  simp only [StarIndex,Index,standard_iff]

theorem full_classification [Fintype V] (h : ByContour G) :
    StarIndex G q ↔ q = if Fintype.card V = 6 then 6 else 5 := by
  have z := cubic_halin_index (contour_iff.mp h)
  rw [standard_index_iff]
  exact ⟨fun a => index_unique a z,fun e => e.symm ▸ z⟩

theorem star_index_five_iff [Fintype V] (h : ByContour G) :
    StarIndex G 5 ↔ Fintype.card V ≠ 6 := by
  rw [standard_index_iff,cubic_halin_five (contour_iff.mp h)]
end Halin.Whole
#print axioms Halin.Whole.standard_iff
#print axioms Halin.Whole.full_classification
#print axioms Halin.Whole.star_index_five_iff
