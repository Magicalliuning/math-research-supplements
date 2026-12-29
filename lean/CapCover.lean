import CapPoint
import Split
import Inner
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom
noncomputable section

def allHit (row : CapRow) (a b c : Z3) :=
  decide (row.r ≤ radius) && hit row a && hit row b && hit row c

def capLeaf (k : ℕ) (B : Band) (D : List CapRow) : Leaf :=
  fun a b c => (decide (B.lo=cut k) && innerZ k a && innerZ k b && innerZ k c) ||
      D.any (fun row => allHit row a b c)

def capCover (k : ℕ) (B : Band) (D : List CapRow) : Bool :=
   fill (capLeaf k B D) 10 rootA rootB rootC

theorem cap_alternative {k : ℕ} {B : Band} {D : List CapRow} {s : Shape}
    (h : capCover k B D) (hs : ShapeOK s) :
    (B.lo=cut k ∧ inner k s) ∨ ∃ row ∈ D, meets row s := by
  let P : Shape → Prop := fun x => (B.lo=cut k ∧ inner k x) ∨ ∃ row ∈ D, meets row x
  have hf : ∀ a b c, capLeaf k B D a b c →
      ∀ x, InTri (lift3 a) (lift3 b) (lift3 c) x → P x := by
    intro a b c h0 x hx
    simp only [capLeaf,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at h0
    rcases h0 with ⟨⟨⟨e,ha⟩,hb⟩,hc⟩|⟨row,hr,hy⟩
    · exact Or.inl ⟨e,tri_cone (inner_cone k) hx (inner_sound ha) (inner_sound hb) (inner_sound hc)⟩
    · simp only [allHit,Bool.and_eq_true,decide_eq_true_eq] at hy
      obtain ⟨⟨⟨er,ha⟩,hb⟩,hc⟩ := hy
      exact Or.inr ⟨row,hr,tri_cone (meets_cone er) hx (hit_ok ha) (hit_ok hb) (hit_ok hc)⟩
  exact fill_ok hf 10 h s (in_root hs)

end
end Wave.Edge

#print axioms Wave.Edge.cap_alternative
