import Advice
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Edge
open Wave.Witness Wave.Mom
noncomputable section

abbrev Pt := Vector ℤ 3
def freeze (v : Z3) : Pt := Vector.ofFn v
def asZ (v : Pt) : Z3 := fun i => v[i.val]
theorem thaw (v : Z3) : asZ (freeze v)=v := by
  funext i
  simp [asZ,freeze]
/-- The arguments of each recursive call are evaluated vectors. No midpoint
    is recomputed from its ancestors when a test reads a coordinate. -/
def mesh (f : Leaf) : ℕ → Pt → Pt → Pt → Bool
  | 0, a, b, c => f (asZ a) (asZ b) (asZ c)
  | d+1, a, b, c =>
    f (asZ a) (asZ b) (asZ c) ||
      (exactHalf (asZ a) (asZ b) && exactHalf (asZ b) (asZ c) && exactHalf (asZ a) (asZ c) &&
        let p := freeze (halfway (asZ a) (asZ b))
        let q := freeze (halfway (asZ b) (asZ c))
        let r := freeze (halfway (asZ a) (asZ c))
        mesh f d a p r && mesh f d p b q && mesh f d r q c && mesh f d p q r)
theorem mesh_fill (f : Leaf) (d : ℕ) (a b c : Pt) :
    mesh f d a b c = fill f d (asZ a) (asZ b) (asZ c) := by
  induction d generalizing a b c with
  | zero => rfl
  | succ d ih => simp only [mesh,fill,ih,thaw]
def descend (f : Leaf) (n : ℕ) (a b c : Z3) :=
  mesh f n (freeze a) (freeze b) (freeze c)
theorem descend_eq (f : Leaf) (n : ℕ) (a b c : Z3) :
    descend f n a b c = fill f n a b c := by simp only [descend,mesh_fill,thaw]
def fastConfirm (k : ℕ) (B : Band) (D : List CapRow) (m : Hints) : Bool :=
  descend (advised k B D.toArray m) 10 rootA rootB rootC
theorem fast_ok {k : ℕ} {B : Band} {D : List CapRow} {m : Hints}
    (h : fastConfirm k B D m) : capCover k B D := by
  rw [fastConfirm,descend_eq] at h
  exact confirm_ok (m:=m) h

end
end Wave.Edge

#print axioms Wave.Edge.fast_ok
