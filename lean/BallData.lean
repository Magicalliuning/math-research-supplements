import BallSplit
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Contact
open Wave.Witness Wave.Edge
noncomputable section

/-- Unnormalised coordinates, so the field calculations only involve r. -/
def grid (x y z d a k l : ℝ) : Op :=
    block (x^2-d) (y^2-d) (z^2-d+2*a) (x*y-a) (x*z-k) (y*z-l)
      (a-d) (2*a-d-k) (2*a-d-l)

theorem grid4 :
    let r := t4
    let x := 1+r
    let d := x*r
    let a := (x^2+x^2+r^2-d)*r/2
    Sep (grid x x r d a a a) := by
  intro r x d a
  have hr : 1<r := t4_pos
  have H : 2*r^2-r-2=0 := t4_zero
  have hx : 2<x := by unfold x; linarith
  have hd : 0<d := by unfold d; exact mul_pos (by linarith) (by linarith)
  have hle : d≤4 := by unfold d x; linarith [show r<4/3 by unfold r; linarith [t4_bracket.2]]
  have ha : a=2*d := by unfold a d x; linear_combination r*H/2
  have hb : x^2-d=x := by unfold d x; ring
  apply split_columns (x:=x) (y:=x) (z:=r)
  · linarith
  · rw [ha]; nlinarith only [hd,sq_nonneg r]
  · rw [ha,hb,show x*r=d from rfl]
    have hl := mul_le_mul_of_nonneg_right hx.le (by linarith [sq_nonneg r] : 0≤r^2-d+2*(2*d))
    nlinarith only [hl,hd,hle,mul_le_mul_of_nonneg_right hle hd.le,sq_nonneg r]
  · unfold a d x
    linear_combination -((1+r)^2+(1+r)^2+r^2-(1+r)*r)*H/2
  · unfold a d x
    linear_combination -((1+r)^2+(1+r)^2+r^2-(1+r)*r)*H/2
  · unfold a d x; ring
  · rw [ha,hb]
    unfold d; nlinarith
  · rw [ha,show x*r=d from rfl,abs_le]
    constructor <;> linarith
  · rw [ha,show x*r=d from rfl,abs_le]
    constructor <;> linarith

theorem grid5 :
    let r := t5
    let x := 2*(1+r)
    let y := r*(1+r)
    let d := x*r
    let a := (x^2+y^2+r^2-d)*r/2
    Sep (grid x y r d a a 0) := by
  intro r x y d a
  have hr : 17/10<r := by unfold r; linarith [t5_bracket.1]
  have hu : r<171/100 := by unfold r; linarith [t5_bracket.2]
  have hsq : 2<r^2 ∧ r^2<3 := by constructor <;> nlinarith
  have H : r^3+2*r^2-4*r-4=0 := t5_zero
  have hx : 0<x := by unfold x; linarith
  have hd : d=2*r+2*r^2 := by unfold d x; ring
  have ha : a=16+18*r-3*r^2 := by
    unfold a d x y
    linear_combination (r^2/2+4)*H
  have hb : y^2-d=2*r+3*r^2 := by
    unfold d x y
    linear_combination r*H
  have hl : y*r-0=4+4*r-r^2 := by
    unfold y
    linear_combination H
  have hh : x^2-d=4+6*r+2*r^2 := by unfold d x; ring
  have h1 : 8 ≤ y^2-d := by linarith only [hb,hr,hsq.1]
  have h2 : 40 ≤ r^2-d+2*a := by linarith only [hr,ha,hd,hsq.2]
  have h3 : 0 ≤ y*r-0 ∧ y*r-0 ≤ 12 := by
    constructor <;> linarith only [hl,hr,hu,hsq.1,hsq.2]
  apply split_columns (x:=x) (y:=y) (z:=r)
  · exact hx.ne'
  · linarith only [h2]
  · have h4 := mul_le_mul h1 h2 (by norm_num) (by linarith only [h1])
    nlinarith only [h4,h3.1,h3.2]
  · unfold a d x y
    linear_combination -((2*(1+r))^2+(r*(1+r))^2+r^2-2*(1+r)*r)*H/2
  · unfold a d x y; ring
  · unfold a d x y; ring
  · linarith only [hh,hb,ha,hd,hr,hsq.2]
  · rw [show x*r=d from rfl,abs_le]
    constructor <;> linarith only [ha,hd,hr,hsq.2]
  · rw [abs_le]
    constructor <;> linarith only [ha,hd,hr,hsq.2,h3.1,h3.2]

theorem grid6 : Sep (grid 1 1 0 1 1 0 0) := by
  apply split_columns (x:=1) (y:=1) (z:=0) <;> norm_num

def n2 (p : ℕ) (r : ℝ) := mass (diagv (probe p r))
def mate (p : ℕ) : I3 := if p=6 then 1 else 2
def d2 (p : ℕ) (r : ℝ) := probe p r 0 * probe p r (mate p)
def rad (p : ℕ) (r : ℝ) := n2 p r / (n2 p r-d2 p r)

theorem denom_pos {p : ℕ} {r : ℝ} (h : pairAt p r) : 0 < n2 p r-d2 p r := by
  rw [n2,mass_diag,d2,mate]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [probe,indices] <;> nlinarith [t4_pos,t5_pos,sq_nonneg (1+t4),sq_nonneg (t5*(1+t5))]
theorem rad_pos {p : ℕ} {r : ℝ} (h : pairAt p r) : 0 < rad p r :=
  div_pos (at_nonzero h) (denom_pos h)

end
end Wave.Contact
#print axioms Wave.Contact.grid4
#print axioms Wave.Contact.grid5
#print axioms Wave.Contact.grid6
#print axioms Wave.Contact.rad_pos

