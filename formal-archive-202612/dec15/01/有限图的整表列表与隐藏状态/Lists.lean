import Mathlib

namespace E86Lists

def sign (a b c : ℤ) := a*b*c

theorem switch_odd (a b c d x y z w : ℤ) (h : a*b*c*d= -1)
    (hx : x^2=1) (hy : y^2=1) (hz : z^2=1) (hw : w^2=1) :
    sign a x y * sign b y z * sign c z w * sign d w x = -1 := by
  unfold sign
  rw [show a*x*y*(b*y*z)*(c*z*w)*(d*w*x) = a*b*c*d*x^2*y^2*z^2*w^2 by ring]
  rw [h,hx,hy,hz,hw]
  decide

theorem complement_odd (a b c d : ℤ) (h : a*b*c*d= -1) :
    (-a)*(-b)*(-c)*(-d)= -1 := by linarith

theorem mixed_odd (x : ℤ) (h : x^2=1) : 1*1*x*(-x)= -1 := by linarith

theorem counts (n c : ℝ) (hn : 0 < n) (hc : 0 < c) :
    ((n-1)*c+2*c)/(2*n*c)=1/2+1/(2*n) := by
  field_simp
  ring

theorem cover_valid (x x' y y' : Bool)
    (h : ¬(x && x' && y && y')=true) :
    (x && x')=true → (y && y')=false := by
  revert x x' y y'
  decide

theorem veto_update (v t d : Bool)
    (h : t=false → d=false → v=false) : v.toNat ≤ t.toNat+d.toNat := by
  revert v t d
  decide

theorem block_cost (p d u : ℝ) (n : ℕ)
    (h : p ≤ 2^n*d+(2^n-1)*u) (hu : 0 ≤ u) : p ≤ 2^n*(d+u) := by
  linarith

theorem tree_price (p d u ξ : ℝ) (m : ℕ) (h : ξ ≤ p)
    (h' : p ≤ 2^m*(d+u)) : ξ/2^m ≤ d+u := by
  rw [div_le_iff₀ (by positivity : (0:ℝ)<2^m)]
  linarith

theorem slope (n s : ℝ) (hn : 0 < n) (hs : 0 < n-s) :
    (n-s)/n*((n-s-1)/(n-s))=(n-s-1)/n := by
  field_simp

theorem sharp (v r d : ℝ) (hr : 0 < r) (hd : 0 < d)
    (h : v=2*d*r^2) : v/(4*d*r)+(4*d*r)/(8*d)=r := by
  rw [h]
  field_simp
  ring

theorem square_loss (x d : ℝ) (hd : 0 < d) (hx : 0 < x) :
    d*(1/d)/x = 1/x := by
  field_simp

def forbidden (x : Fin 2 × Fin 2 × Fin 2) : Bool := (x.1=1 && x.2.2=1)
def forbiddenOther (x : Fin 2 × Fin 2 × Fin 2) : Bool :=
  (x.2.1=1 && ((x.1+x.2.1+x.2.2+1:Fin 2)=1))

theorem face_count :
    (Finset.univ.filter (fun x => forbidden x = true)).card = 2 ∧
    (Finset.univ.filter (fun x => forbiddenOther x = true)).card = 2 ∧
    Fintype.card (Fin 2 × Fin 2 × Fin 2) = 8 := by decide

theorem row_count :
    (Finset.univ.filter (fun x : Fin 2 × Fin 2 => x.1=x.2)).card = 2 ∧
    Fintype.card (Fin 2 × Fin 2) = 4 := by decide

theorem bound_alias (x y z u : ℝ) (h : x+y ≤ 1) (h₁ : z ≤ x) (h₂ : u ≤ y) :
    (z+u)/2 ≤ 1/2 := by linarith

end E86Lists

#print axioms E86Lists.switch_odd
#print axioms E86Lists.complement_odd
#print axioms E86Lists.mixed_odd
#print axioms E86Lists.counts
#print axioms E86Lists.cover_valid
#print axioms E86Lists.veto_update
#print axioms E86Lists.block_cost
#print axioms E86Lists.tree_price
#print axioms E86Lists.slope
#print axioms E86Lists.sharp
#print axioms E86Lists.square_loss
#print axioms E86Lists.face_count
#print axioms E86Lists.row_count
#print axioms E86Lists.bound_alias
