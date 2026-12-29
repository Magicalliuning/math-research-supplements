import Tangent
open Matrix Zeta2
open scoped Real ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace Wave.Equality
open Wave.Edge Wave.Witness
noncomputable section

theorem attainable {B : Op} (hb : B.PosSemidef) (hc : (1-B).PosSemidef)
    {m : ℝ} (hm : B.trace.re ≤ m)
    (s : I3 → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∃ w : Weights m, score B s ≤ w.value (s 0) (s 1) (s 2) := by
  have h01 := cross_le hb hc (i:=(0,1)) (j:=(1,0)) (by decide)
  have h02 := cross_le hb hc (i:=(0,2)) (j:=(2,0)) (by decide)
  have h12 := cross_le hb hc (i:=(1,2)) (j:=(2,1)) (by decide)
  have H : (B (0,0) (0,0)).re + (B (1,1) (1,1)).re + (B (2,2) (2,2)).re +
      max 0 (charge B 0 1) + max 0 (charge B 0 2) + max 0 (charge B 1 2) ≤ m := by
    simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Fin.sum_univ_three,
      Complex.add_re] at hm
    unfold charge
    linarith only [h01.2,h02.2,h12.2,hm]
  let w : Weights m := ⟨_,_,_,_,_,_,diag_bounds hb hc (0,0),diag_bounds hb hc (1,1),
      diag_bounds hb hc (2,2), h01.1,h02.1,h12.1,H⟩
  have h (i j : I3) := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (charge B i j))
    (mul_nonneg (hs i) (hs j))
  refine ⟨w,?_⟩
  simp only [score,Fin.sum_univ_three,Weights.value,w]
  have p := h 0 1
  have q := h 0 2
  have r := h 1 2
  unfold charge at p q r
  linarith only [p,q,r]


def best (p : ℕ) (x y z : ℝ) :=
  if p=4 then x^2+y^2+x*y+x*z+y*z
  else if p=5 then x^2+y^2+x*y+x*z
  else x^2+x*y+max (y^2) (x*z)

theorem optimum {p : ℕ} {r : ℝ} (h : pairAt p r) {B : Op} (hb : Proj (9-p) B)
    {s : Shape} (hs : ShapeOK s) :
    score B s ≤ best p (s 0) (s 1) (s 2) ∧
    r*best p (s 0) (s 1) (s 2) ≤ (1+r)*((s 0)^2+(s 1)^2+(s 2)^2) := by
  have hy := hs.order (show (1:I3) ≤ 2 by decide)
  have hx := hs.order (show (0:I3) ≤ 1 by decide)
  have hz := hs.pos 2
  have ht := at_positive h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨w,hw⟩ := attainable (project_pos hb.1 hb.2.1)
      (project_pos (isHermitian_one.sub hb.1) (compl_idem hb.2.1))
      (show B.trace.re ≤ 5 by rw [hb.2.2]; norm_num) s hs.pos
    exact ⟨hw.trans (w.five hz hy hx),pure4 ht.le le_rfl _ _ _⟩
  · obtain ⟨w,hw⟩ := attainable (project_pos hb.1 hb.2.1)
      (project_pos (isHermitian_one.sub hb.1) (compl_idem hb.2.1))
      (show B.trace.re ≤ 4 by rw [hb.2.2]; norm_num) s hs.pos
    exact ⟨hw.trans (w.four hz hy hx),pure5 ht.le le_rfl _ _ _⟩
  · obtain ⟨w,hw⟩ := attainable (project_pos hb.1 hb.2.1)
      (project_pos (isHermitian_one.sub hb.1) (compl_idem hb.2.1))
      (show B.trace.re ≤ 3 by rw [hb.2.2]; norm_num) s hs.pos
    exact ⟨hw.trans (w.three hz hy hx),pure6 ht.le le_rfl _ _ _⟩

theorem shape4 {x y z : ℝ} (hx : 0<x)
    (he : t4*(x^2+y^2+x*y+x*z+y*z)=(1+t4)*(x^2+y^2+z^2)) :
    x=y ∧ 0<z ∧ z<y := by
  have ht : 0<t4 := by linarith [t4_pos]
  have hh : (1+t4)*(2+t4)*(x-y)^2+(2*(1+t4)*z-t4*(x+y))^2 = 0 := by
    linear_combination -4*(1+t4)*he+(x+y)^2*t4_zero
  have hxy : (x-y)^2=0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (sq_nonneg (x-y)) (Ne.symm hn)
    have hh' : 0 < (1+t4)*(2+t4)*(x-y)^2 := by positivity
    linarith only [hh,hh',sq_nonneg (2*(1+t4)*z-t4*(x+y))]
  have e := sub_eq_zero.mp (sq_eq_zero_iff.mp hxy)
  rw [e] at hx hh
  rw [sub_self] at hh
  have ha : 2*(1+t4)*z=t4*(y+y) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hh]))
  refine ⟨e,?_,?_⟩
  · exact pos_of_mul_pos_right (ha.symm ▸ (by positivity : 0<t4*(y+y))) (by positivity)
  · by_contra! h
    linarith only [hx,ha,mul_le_mul_of_nonneg_left h ht.le,h]

theorem shape5 {x y z : ℝ} (hx : 0<x)
    (he : t5*(x^2+y^2+x*y+x*z)=(1+t5)*(x^2+y^2+z^2)) :
    0<z ∧ z<y ∧ y<x := by
  have ht : 0<t5 := by linarith [t5_pos]
  have hu : t5<2 := by linarith [t5_bracket.2]
  have hc := t5_zero
  unfold cubic at hc
  have hh : (1+t5)*(2*y-t5*x)^2+(2*(1+t5)*z-t5*x)^2=0 := by
    linear_combination -4*(1+t5)*he+x^2*hc
  have e := add_eq_zero_iff_of_nonneg (by positivity : 0 ≤ (1+t5)*(2*y-t5*x)^2)
    (sq_nonneg (2*(1+t5)*z-t5*x)) |>.mp hh
  have h1 := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e.1).resolve_left (by positivity)))
  have h2 := sub_eq_zero.mp (sq_eq_zero_iff.mp e.2)
  have hz : 0 < z := pos_of_mul_pos_right (h2.symm ▸ (by positivity : 0<t5*x)) (by positivity)
  exact ⟨hz,by linarith only [h1,h2,mul_pos ht hz],by linarith only [h1,mul_lt_mul_of_pos_right hu hx]⟩

theorem shape6 {x y z : ℝ} (hx : 0<x)
    (he : 2*(x^2+x*y+max (y^2) (x*z))=3*(x^2+y^2+z^2)) : x=y ∧ z=0 := by
  rcases le_total (x*z) (y^2) with h|h
  · rw [max_eq_left h] at he
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [he,sq_nonneg z,sq_nonneg (x-y)])),
       sq_eq_zero_iff.mp (by linarith only [he,sq_nonneg (x-y),sq_nonneg z])⟩
  · rw [max_eq_right h] at he
    have hy : y = 0 := sq_eq_zero_iff.mp (by
      linarith only [he,sq_nonneg (x-y-z),sq_nonneg (y-z),sq_nonneg z,sq_nonneg y,sq_nonneg z])
    have hz : z = 0 := sq_eq_zero_iff.mp (by
      linarith only [he,sq_nonneg (x-y-z),sq_nonneg (y-z),sq_nonneg z,sq_nonneg y,sq_nonneg y])
    rw [hy,hz] at he
    nlinarith only [hx,he]

end
end Wave.Equality
#print axioms Wave.Equality.optimum
#print axioms Wave.Equality.shape4
#print axioms Wave.Equality.shape5
#print axioms Wave.Equality.shape6
