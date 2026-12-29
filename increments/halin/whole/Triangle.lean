import Seam
/-!
A local obstruction at four colours. No finiteness of the vertex set and
no global bound on the maximum degree are needed.
-/

namespace Halin.Whole
variable {V K : Type}
def Rich (A : V → V → Prop) : Prop :=
  ∀ x y z, ∃ w, A x w ∧ w ≠ y ∧ w ≠ z
def Triangle (A : V → V → Prop) : Prop :=
  ∃ x y z, A x y ∧ A x z ∧ A y z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z
def Support (E : V → K → V → Prop) (x y : V) : Prop := ∃ a, E x a y

variable {E : V → Fin 4 → V → Prop}

theorem different (p : Proper E) {x y z : V} {a b}
    (e : E x a y) (f : E x b z) (n : y ≠ z) : a ≠ b := by
  rintro rfl
  exact n (p e f)

private theorem forceFourth (a b c d e : Fin 4)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (ea : e ≠ a) (eb : e ≠ b) (ec : e ≠ c) : d = e := by
  revert a b c d e
  decide

/-- A vertex with at least three neighbours misses at most one colour. -/
theorem misses (p : Proper E) (h : Rich (Support E)) (x : V)
    {a b : Fin 4} (n : a ≠ b) (ha : ¬Seen E x a) (hb : ¬Seen E x b) : False := by
  obtain ⟨u,⟨c,cu⟩,_,_⟩ := h x x x
  obtain ⟨v,⟨d,dv⟩,vu,_⟩ := h x u u
  obtain ⟨w,⟨e,ew⟩,wu,wv⟩ := h x u v
  have A {y k} (g : E x k y) : k ≠ a := by rintro rfl; exact ha ⟨_,g⟩
  have B {y k} (g : E x k y) : k ≠ b := by rintro rfl; exact hb ⟨_,g⟩
  exact different p ew dv wv (forceFourth a b c e d n (A cu).symm (B cu).symm
    (A ew) (B ew) (different p ew cu wu) (A dv) (B dv) (different p dv cu vu))

/-- The two other neighbours of x cannot both see the colour on xw. -/
theorem avoid (p : Star E) (h : Rich (Support E)) {x y z w} {a b d}
    (xy : E x a y) (xz : E x b z) (xw : E x d w)
    (yz : y ≠ z) (wy : w ≠ y) (wz : w ≠ z)
    (u : Seen E y d) (v : Seen E z d) : False := by
  exact misses p.1 h w (different p.1 xy xz yz)
    (p.2 (different p.1 xy xw wy.symm) xy xw u)
    (p.2 (different p.1 xz xw wz.symm) xz xw v)

theorem triangle_no_four (rev : ∀ ⦃x a y⦄, E x a y → E y a x)
    (h : Rich (Support E)) (t : Triangle (Support E)) : ¬Star E := by
  rintro p
  obtain ⟨x,y,z,⟨a,xy⟩,⟨b,xz⟩,⟨c,yz⟩,n,m,k⟩ := t
  obtain ⟨u,⟨d,xu⟩,uy,uz⟩ := h x y z
  obtain ⟨v,⟨e,yv⟩,vx,vz⟩ := h y x z
  obtain ⟨w,⟨f,zw⟩,wx,wy⟩ := h z x y
  have ab := different p.1 xy xz k
  have ac := different p.1 (rev xy) yz m
  have bc := different p.1 (rev xz) (rev yz) n
  have dc : d ≠ c := by
    rintro rfl
    exact avoid p h xy xz xu k uy uz ⟨_,yz⟩ ⟨_,rev yz⟩
  have eb : e ≠ b := by
    rintro rfl
    exact avoid p h (rev xy) yz yv m vx vz ⟨_,xz⟩ ⟨_,rev xz⟩
  have fa : f ≠ a := by
    rintro rfl
    exact avoid p h (rev xz) (rev yz) zw n wx wy ⟨_,xy⟩ ⟨_,rev xy⟩
  have eq := forceFourth a b c d e ab ac bc (different p.1 xu xy uy)
    (different p.1 xu xz uz) dc (different p.1 yv (rev xy) vx) eb (different p.1 yv yz vz)
  have eq' := forceFourth a b c d f ab ac bc (different p.1 xu xy uy)
    (different p.1 xu xz uz) dc fa (different p.1 zw (rev xz) wx) (different p.1 zw (rev yz) wy)
  subst e f
  exact avoid p h xy xz xu k uy uz ⟨_,yv⟩ ⟨_,zw⟩
end Halin.Whole
#print axioms Halin.Whole.triangle_no_four
