import TiltBuild
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Tilt
open Wave.Witness Wave.Edge Wave.Short
noncomputable section

theorem four_products {p : ℕ} {T u v : ℝ} (h : Layout p T u v)
    {i j : I3} (hi : i≠j) {a b : ℝ} (ha : 0<a) (hb : a*b=(T*v)^2) :
    Pieces 4 (brick i j a b (T*v) (1+T*u) (1+T*(1-u))) := by
  have hD := mul_nonneg h.pos.le h.range.1
  have e : (1+T*u)*(1+T*(1-u)) - (T*v)^2 = 1+T := by
    linear_combination T^2*h.mix
  exact pieces_brick hi ha h.mag (by linarith only [hD]) hb (by linarith only [e,h.pos])

theorem at_stop {p : ℕ} {T u v : ℝ} (h : Layout p T u v) :
    Pieces (count p) (1+T • plane p u v) := by
  have e := h.edge
  have ht : 0<1+T := by linarith only [h.pos]
  have hz := h.mag
  have hz2 : 0 < (T*v)^2 := sq_pos_of_pos hz
  rcases h.row with rfl|rfl|rfl
  · norm_num [curve] at e
    have ha : 0<1-T*v := pos_of_mul_pos_left (by linarith only [e,hz2] :
      0<(1-T*v)*(1+T)) ht.le
    have hb : (1-T*v)*((1+T)/2)=(T*v)^2 := by linarith only [e]
    have x := four_products h (show (0:I3)≠1 by decide) hz (by ring : T*v*(T*v)=(T*v)^2)
    have y := four_products h (show (0:I3)≠2 by decide) ha hb
    have z := four_products h (show (1:I3)≠2 by decide) ha hb
    rw [form4]
    exact (x.add y).add z
  · norm_num [curve] at e
    have hb : (1-(T*v)^2)*(1+T)=(T*v)^2 := by linarith only [e]
    have ha : 0<1-(T*v)^2 :=
      pos_of_mul_pos_left (by rw [hb]; exact hz2 : 0<(1-(T*v)^2)*(1+T)) ht.le
    have x := four_products h (show (0:I3)≠1 by decide) hz2 (by ring : (T*v)^2*1=(T*v)^2)
    have y := four_products h (show (0:I3)≠2 by decide) ha hb
    rw [form5]
    exact ((x.add y).add (one_cell 1 2 ht)).add (one_cell 2 1 ht)
  · norm_num [curve] at e
    have hz1 : T*v=1 := by linarith only [e]
    have x : Pieces 4 (brick 0 1 1 1 (T*v) (1+T*u) (1+T*(1-u))) :=
      four_products h (by decide) (by norm_num) (by rw [hz1]; norm_num)
    rw [form6]
    exact ((((x.add (one_cell 0 2 ht)).add (one_cell 2 0 ht)).add
      (one_cell 1 2 ht)).add (one_cell 2 1 ht)).add (one_cell 2 2 ht)

theorem at_density {p : ℕ} {T u v : ℝ} (h : Layout p T u v) :
    Pieces (count p) (rayState p T (plane p u v)) := by
  have ht := h.pos
  exact (at_stop h).scale (by positivity : 0<(9+(p:ℝ)*T)⁻¹)

end
end Wave.Tilt
#print axioms Wave.Tilt.four_products
#print axioms Wave.Tilt.at_stop
#print axioms Wave.Tilt.at_density

