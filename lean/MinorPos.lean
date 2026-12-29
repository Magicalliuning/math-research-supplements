import MinorExp
open Matrix Zeta2
open scoped ComplexOrder Real Kronecker Matrix.Norms.Elementwise
namespace Wave.SOS
open Wave.Edge Wave.Witness Wave.Mom
noncomputable section

def minorReal (X Q : Op) (a : Shape) (D : Z3) :=
    areaReal X Q a D false + areaReal X Q a D true
def aligned (a b : Shape) (D : Z3) := ∃ t : ℂ, axisZ a (dirD D) = t • axisZ b (dirD D)
theorem aligned_refl (a : Shape) (D : Z3) : aligned a a D := ⟨1,(one_smul _ _).symm⟩

theorem total8_pos {X : Op} {a b : Shape} {D : Z3} (q : Bool)
    (hx : X.IsHermitian) (hp : onPlane X a) (he : aligned a b D) :
    0 ≤ (total8 X b D q).re := by
  have h := squeeze_plane (flip_h hx q) (flip_plane hp q) (dirD D)
  apply skew_area
  refine ⟨h.1,fun y hy => h.2 _ ?_⟩
  obtain ⟨t,ht⟩ := he
  rw [ht,dotProduct_smul,hy,smul_zero]
theorem area_pos {X : Op} (Q : Op) {a b : Shape} {D : Z3} (q : Bool)
    (hx : X.IsHermitian) (hp : onPlane X a) (hd : Dgood D) (he : aligned a b D) :
    0 ≤ areaReal X Q b D q := by
  rw [← area_identity X Q b hd q]
  apply tw_nn
  intro w hw
  exact total8_pos q (rot_h hx w) (rot_plane hp hw) he
theorem minor_pos {X : Op} (Q : Op) {a b : Shape} {D : Z3}
    (hx : X.IsHermitian) (hp : onPlane X a) (hd : Dgood D) (he : aligned a b D) :
    0 ≤ minorReal X Q b D :=
  add_nonneg (area_pos Q _ hx hp hd he) (area_pos Q _ hx hp hd he)

theorem minor_cast (X Q : Op) (b D : Z3) :
    valF X Q (minorF b D) = minorReal X Q (lift3 b) D := by
  rw [minorF,val_append,areaF_cast,areaF_cast,minorReal]

theorem bp_plane {X : Op} (hx : BP X) (a : Shape) : onPlane X a := fun x y _ => hx.2 x y
theorem minor_list {X : Op} (Q : Op) (b : Z3) (hx : BP X) :
    ∀ f ∈ triples.map (minorF b), 0 ≤ valF X Q f := by
  intro f hf
  obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hf
  rw [minor_cast]
  exact minor_pos Q hx.1 (bp_plane hx _) (in_digits hD) (aligned_refl _ _)

def finalD : Z3 := three 0 0 4
def lastVec : Z3 := three 0 0 1
theorem last_aligned (a : Shape) (D : Z3) (h : D 0=0 ∧ D 1=0) :
    aligned a (lift3 lastVec) D := by
  refine ⟨(a 2:ℂ),?_⟩
  funext i
  fin_cases i <;> simp [axisZ,dirD,radical,h.1,h.2,lift3,lastVec,three]

end
end Wave.SOS

#print axioms Wave.SOS.minor_pos
#print axioms Wave.SOS.minor_list
