import Raw
namespace Pyramid
open Real Kernel

/-- Backwards induction. T is the entire untouched tail. Only if twice
the endpoint abscissa plus b is positive must T be nonnegative. -/
theorem tighten_all (n m : ℕ) (r y B P b T : ℝ) (c : Raw n r y B P)
    (hb : 0 < b) (hr0 : 1/3 ≤ r)
    (ht : 0 < 2*abscissa r y + b → 0 ≤ T)
    (hJ : 0 < P + b*B + T) :
    ∃ F, Prefix (m+n) y F ∧ 0 < r^3*F.atZ (b/r)+T := by
  induction n generalizing r y B P T with
  | zero =>
    cases c
    obtain ⟨F,hF,h⟩ := pad_start m
    refine ⟨F,hF,?_⟩
    rw [h]; simpa using hJ
  | succ n ih =>
    cases c with
    | @add _ R _ x _ B0 P0 prev hr hxy hy ho hblock =>
      obtain ⟨hR,hR1,hx,_,hB,hP⟩ := raw_bounds prev
      have hp : 0 < cos (y-x) := pos_of_mul_pos_right (hr.trans_le hblock) hR.le
      have hs := sin_pos_of_pos_of_lt_pi (show 0 < y-x by linarith) (by linarith)
      have hsy := sin_pos_of_pos_of_lt_pi (hx.trans_lt hxy) hy
      have hA : 0 ≤ area2 R r x y := (mul_pos (mul_pos hR hr) hs).le
      let l := r/(R*cos (y-x))
      have hl : 0 < l := div_pos hr (mul_pos hR hp)
      have hl1 : l ≤ 1 := (div_le_one (mul_pos hR hp)).mpr hblock
      have he : r = l*R*cos (y-x) := by
        rw [mul_assoc]
        exact (div_mul_cancel₀ r (mul_pos hR hp).ne').symm
      have hr' : 1/3 ≤ l*R :=
        hr0.trans (he.le.trans (mul_le_of_le_one_right (mul_pos hl hR).le (cos_le_one _)))
      have hc : 1/3 ≤ cos (y-x) := hr0.trans (he.le.trans
        (mul_le_of_le_one_left hp.le ((mul_le_of_le_one_left hR.le hl1).trans hR1)))
      have hnew : abscissa (l*R) x < abscissa r y := by
        unfold abscissa
        rw [he]
        exact tight_order _ _ _ (mul_pos hl hR) hsy hs
      let tail := area2 (l*R) r x y*(abscissa (l*R) x+abscissa r y+b)+T
      have htail : 0 < 2*abscissa (l*R) x+b → 0 ≤ tail := by
        intro hh
        have hA' : 0 < area2 (l*R) r x y := mul_pos (mul_pos (mul_pos hl hR) hr) hs
        exact add_nonneg (mul_nonneg hA'.le (by linarith)) (ht (by linarith))
      have hP' : abscissa R x+abscissa r y+b ≤ 0 → P0+b*B0 ≤ 0 := by
        intro hh
        have hw : 2*abscissa R x+b ≤ 0 := by linarith
        linarith only [hP,mul_nonpos_of_nonneg_of_nonpos hB hw]
      have hstar := prefix_tighten b _ _ _ B0 _ T l hb ho hA hB hl hl1 hP'
        (fun hw => ht (by linarith)) (by linarith only [hJ])
      have hj : 0 < l^3*P0+b*(l^2*B0)+tail := by
        unfold tail
        have h1 : area2 (l*R) r x y = l*area2 R r x y := by unfold area2;ring
        have h2 : abscissa (l*R) x = l*abscissa R x := by unfold abscissa;ring
        rw [h1,h2]
        linarith only [hstar]
      obtain ⟨F,hF,hpos⟩ := ih _ _ _ _ tail (raw_scale prev hl hl1) hr' htail hj
      refine ⟨_,Prefix.add hF hx hxy.le hy.le hc,?_⟩
      exact append_moment F b T _ _ _ _ (mul_pos hl hR) hr hp _ he hpos

/-- The full analytic chain lower bound, without prescribed turns, prior
tangency, or an assumed numerical inequality. -/
theorem seven_steps (n : ℕ) (r y B P : ℝ) (c : Raw n r y B P)
    (hb : 1/3 < abscissa r y)
    (hJ : 0 < P + abscissa r y*B + 3*(abscissa r y)^2*(r*sin y)) : 7 ≤ n := by
  by_contra! hn
  obtain ⟨hr,hr1,hy,hy',_,_⟩ := raw_bounds c
  let b := abscissa r y
  have he : b = r*(-cos y) := by unfold b abscissa;ring
  have hb0 : 0 < b := by change 1/3 < b at hb; linarith
  have hbr : b ≤ r := he.le.trans (mul_le_of_le_one_right hr.le (by linarith [neg_one_le_cos y]))
  have hz : 1/3 ≤ -cos y := by
    have hp : 0 < -cos y := pos_of_mul_pos_right (hb0.trans_eq he) hr.le
    exact hb.le.trans (he.le.trans (mul_le_of_le_one_left hp.le hr1))
  have hs := sin_nonneg_of_nonneg_of_le_pi hy hy'.le
  obtain ⟨F,hF,hpos⟩ := tighten_all n (6-n) r y B P b (3*b^2*(r*sin y)) c
    hb0 (hb.le.trans hbr) (fun _ => by positivity) hJ
  rw [show 6-n+n=6 by omega] at hF
  have ht := six_real y F hF hz
  have hj := mul_le_mul_of_nonneg_left ht (pow_pos hr 3).le
  rw [he,mul_div_cancel_left₀ _ hr.ne'] at hpos
  linarith only [hj,hpos,pow_pos hr 3]

theorem sixteen_vertices (n : ℕ) (r y B P : ℝ) (c : Raw n r y B P)
    (hb : 1/3 < abscissa r y)
    (hJ : 0 < P + abscissa r y*B + 3*(abscissa r y)^2*(r*sin y)) :
    16 ≤ 2*n+2 := by
  have := seven_steps n r y B P c hb hJ
  omega

#print axioms tighten_all
#print axioms seven_steps
#print axioms sixteen_vertices
end Pyramid
