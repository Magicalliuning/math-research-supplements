import Atoms
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker
namespace Wave.Short
noncomputable section

def tile (i j : I3) (a b c : ℝ) : Op :=
  cell i i a + cell j j b + cell i j (1+c) + cell j i (1+c) -
    single (i,j) (j,i) (c:ℂ) - single (j,i) (i,j) (c:ℂ)

theorem either_slot (i j : I3) (h q : ℝ) (p : Idx) :
    p=(i,i) ∨ p=(i,j) ∨ p=(j,i) ∨ p=(j,j) ∨
    ((i,i)≠p ∧ (i,j)≠p ∧ (j,i)≠p ∧ (j,j)≠p ∧ amp i j h q p=0) := by
  rcases p with ⟨x,y⟩
  by_cases a : x=i <;> by_cases b : x=j <;> by_cases c : y=i <;> by_cases d : y=j <;>
    simp [amp,line,a,b,c,d,eq_comm (a:=i) (b:=x),eq_comm (a:=j) (b:=x),
      eq_comm (a:=i) (b:=y),eq_comm (a:=j) (b:=y)]

set_option maxHeartbeats 1000000 in
theorem tile_expand {i j : I3} (hij : i≠j) {a b c h q d : ℝ}
    (h1 : a*q^2=1+c) (h2 : a*h*q=c) (h3 : a*h^2*q^2=b) (h4 : a*h^2+d=1+c) :
    tile i j a b c = three i j a h q + cell j i d := by
  ext p t
  rcases either_slot i j h q p with rfl|rfl|rfl|rfl|⟨p0,p1,p2,p3,p4⟩ <;>
    rcases either_slot i j h q t with rfl|rfl|rfl|rfl|⟨t0,t1,t2,t3,t4⟩ <;>
    simp [tile,three,cell,hij.symm, *] <;>
    simp [tag,stepIdx,amp,line,hij.symm] <;>
    norm_cast <;>
    first | ring1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2 |
      linear_combination -h3 | linear_combination -h4

theorem pieces_tile {i j : I3} (hij : i≠j) {a b c : ℝ}
    (ha : 0<a) (hc : 0<c) (he : a*b=c^2) : Pieces 4 (tile i j a b c) := by
  let D := 1+c
  have hD : 0 < D := by unfold D; positivity
  let q := √(D/a)
  let h := c*q/D
  let d := (1+2*c)/D
  have hq : q^2=D/a := Real.sq_sqrt (by positivity)
  have e1 : a*q^2=1+c := by rw [hq,mul_div_cancel₀ _ ha.ne']
  have e2 : a*h*q=c := by
    unfold h
    field_simp
    unfold D
    exact e1
  have e3 : a*h^2*q^2=b := by
    apply mul_left_cancel₀ ha.ne'
    rw [he,← e2]
    ring
  have e4 : a*h^2+d=1+c := by
    unfold h d
    rw [div_pow,mul_pow,hq]
    field_simp
    unfold D
    ring
  have hd : 0<d := by unfold d; positivity
  rw [tile_expand hij e1 e2 e3 e4]
  exact (pieces_three i j a h q ha).add (one_cell j i hd)
end
end Wave.Short
#print axioms Wave.Short.pieces_tile
