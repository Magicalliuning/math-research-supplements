import ScreenCount
import ScreenMeasure

/-! A transverse coordinate made from a scalar triple product.
The remaining choice of origin for the slopes does not affect their gaps. -/
open V13.Partition V13.Orbit
open scoped Classical
noncomputable section
namespace V13.Screen

def axle (e h : E) : Form := cofactor 1 e h

theorem axleEval (e h x : E) : axle e h x = delta e h x := by
  rw [Partition.rotate x e h]
  simp [axle,cofactor,detCross]

theorem detSwap (x y z : E) : delta x y z = -delta y x z := by
  simp [delta,Tet.mat,Matrix.det_fin_three]
  ring

theorem productRule {e : E} {f : Form} (zero : f e=0) (h x y : E) :
    f x*axle e h y - f y*axle e h x = f h*delta e x y := by
  have q := congrArg f (expandDet e x y h)
  simp only [map_add,map_smul,smul_eq_mul,zero,mul_zero,zero_add] at q
  rw [← detCross,← detCross] at q
  rw [axleEval,axleEval]
  have u : delta h y e = delta e h y := by rw [Partition.rotate e h y]
  have w : delta h e x = -delta e h x := detSwap _ _ _
  rw [u,w] at q
  linarith only [q]

theorem axlePair {e h y : E} {f : Form} (zero : f e=0) (nh : f h ≠ 0)
    (det : delta e h y ≠ 0) : QuotientPair e f (axle e h) := by
  refine ⟨zero,?_,?_⟩
  · simp only [axle,cofactor,LinearMap.coe_mk,AddHom.coe_mk,(crossZero e h).1,mul_zero]
  intro x h1 h2
  have e2 : cofactor (delta e h y) e h x=0 := by
    change _ * inner ℝ (wedge e h) x = _
    have p : inner ℝ (wedge e h) x = 0 := by simpa [axle,cofactor] using h2
    rw [p,mul_zero]
  have q := expandCoordinates e h y x det
  rw [e2,zero_smul,add_zero] at q
  have l := congrArg f q
  rw [map_add,map_smul,map_smul,zero,smul_zero,zero_add,h1,smul_eq_mul,
    mul_eq_zero,or_iff_left nh] at l
  rw [l,zero_smul,add_zero] at q
  exact ⟨_,q.symm⟩

theorem QuotientPair.tilt {e : E} {f g : Form} (p : QuotientPair e f g) (t : ℝ) :
    QuotientPair e f (g-t • f) := by
  refine ⟨p.left,by simp [p.left,p.right],fun x a b => p.line x a ?_⟩
  simpa [a] using b

end V13.Screen
#print axioms V13.Screen.productRule
#print axioms V13.Screen.axlePair
#print axioms V13.Screen.QuotientPair.tilt
