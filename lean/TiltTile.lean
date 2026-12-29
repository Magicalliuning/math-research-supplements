import TiltCurve
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Tilt
open Wave.Witness Wave.Edge Wave.Short
noncomputable section

def brick (i j : I3) (a b c D E : ℝ) : Op :=
  cell i i a + cell j j b + cell i j D + cell j i E -
    single (i,j) (j,i) (c:ℂ) - single (j,i) (i,j) (c:ℂ)

set_option maxHeartbeats 1000000 in
theorem brick_expand {i j : I3} (hij : i≠j) {a b c D E h q d : ℝ}
    (h1 : a*q^2=D) (h2 : a*h*q=c) (h3 : a*h^2*q^2=b) (h4 : a*h^2+d=E) :
    brick i j a b c D E = three i j a h q + cell j i d := by
  ext p t
  rcases either_slot i j h q p with rfl|rfl|rfl|rfl|⟨p0,p1,p2,p3,p4⟩ <;>
    rcases either_slot i j h q t with rfl|rfl|rfl|rfl|⟨t0,t1,t2,t3,t4⟩ <;>
    simp [brick,three,cell,hij.symm, *] <;>
    simp [tag,stepIdx,Wave.Short.amp,Wave.Short.line,hij.symm] <;>
    norm_cast <;>
    first | ring1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2 |
      linear_combination -h3 | linear_combination -h4

theorem pieces_brick {i j : I3} (hij : i≠j) {a b c D E : ℝ}
    (ha : 0<a) (hc : 0<c) (hD : 0<D) (he : a*b=c^2) (hDE : c^2<D*E) : Pieces 4 (brick i j a b c D E) := by
  let q := √(D/a)
  let h := c*q/D
  let d := (D*E-c^2)/D
  have hq : q^2=D/a := Real.sq_sqrt (by positivity)
  have e1 : a*q^2=D := by rw [hq,mul_div_cancel₀ _ ha.ne']
  have e2 : a*h*q=c := by
    unfold h
    field_simp
    exact e1
  have e3 : a*h^2*q^2=b := by
    apply mul_left_cancel₀ ha.ne'
    rw [he,← e2]
    ring
  have e4 : a*h^2+d=E := by
    unfold h d
    rw [div_pow,mul_pow,hq]
    field_simp
    ring
  have hd : 0<d := div_pos (sub_pos.mpr hDE) hD
  rw [brick_expand hij e1 e2 e3 e4]
  exact (pieces_three i j a h q ha).add (one_cell j i hd)

end
end Wave.Tilt
#print axioms Wave.Tilt.pieces_brick

