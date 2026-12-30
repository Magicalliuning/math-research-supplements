import LexCenter

/-!
A two-dimensional inequality at one projected pair and a local
four-point identity. The height data enter the assembled identity only
through the actual volume of each tetrahedron.
-/
namespace V13.Screen
noncomputable section

abbrev Plan := ℝ × ℝ
abbrev Form := E →ₗ[ℝ] ℝ

def image (x y : Form) (z : E) : Plan := (x z,y z)
def cross (p q : Plan) : ℝ := p.1*q.2 - p.2*q.1
def area (p q r : Plan) : ℝ := cross p q+cross q r+cross r p
def dot (p q : Plan) : ℝ := p.1*q.1+p.2*q.2

def gap (b : ℝ) (p q u v : Plan) :=
  dot (u-v) (p-q) - (p.1+q.1-4*b)*(cross p q)^2

theorem crossSwap (p q : Plan) : cross q p = -cross p q := by unfold cross;ring
theorem rotate (p q r : Plan) : area q r p = area p q r := by unfold area;ring
theorem swap (p q r : Plan) : area q p r = -area p q r := by unfold area cross;ring
theorem areaZero (p q : Plan) : area 0 p q = cross p q := by simp [area,cross]

theorem gapSymm (b : ℝ) (p q u v : Plan) : gap b q p v u = gap b p q u v := by
  simp only [gap,dot,Prod.fst_sub,Prod.snd_sub,cross]
  ring

def edge (b : ℝ) (p q r s u v : Plan) :=
  -gap b p q u v / (area p q r * area p q s)

theorem edgeTail (b : ℝ) (p q r s u v : Plan) :
    edge b p q s r u v = edge b p q r s u v := by
  rw [edge,edge,mul_comm]

theorem edgeSwap (b : ℝ) (p q r s u v : Plan) :
    edge b q p r s v u = edge b p q r s u v := by
  rw [edge,edge,swap p q r,swap p q s,neg_mul_neg,gapSymm]

set_option maxHeartbeats 3500000 in
theorem identity (b : ℝ) (p q r w u v z : Plan) (hp : cross q r ≠ 0)
    (hq : cross r p ≠ 0) (hr : cross p q ≠ 0) (ht : area p q r ≠ 0) :
    edge b 0 p q r w u + edge b 0 q r p w v + edge b 0 r p q w z +
    edge b p q 0 r u v + edge b q r 0 p v z + edge b r p 0 q z u =
    p.1+q.1+r.1-4*b := by
  simp only [edge,rotate 0 p q,rotate 0 q r,rotate 0 r p,areaZero]
  rw [rotate p q r,rotate q r p,rotate p q r]
  rw [crossSwap r p,crossSwap p q,crossSwap q r]
  field_simp
  simp [gap,area,cross,dot]
  ring

end
end V13.Screen
#print axioms V13.Screen.edgeSwap
#print axioms V13.Screen.identity
