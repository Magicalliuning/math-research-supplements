import Rim
namespace Pyramid
open Real

theorem upper_polar (x y : ℝ) (hy : 0 < y) :
    ∃ r t, 0 < r ∧ 0 < t ∧ t < π ∧ abscissa r t = x ∧ r*sin t = y := by
  let r := √(x^2+y^2)
  have hr : 0 < r := by unfold r; positivity
  have he : r^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  have h1 : -1 < -x/r := (lt_div_iff₀ hr).mpr (by nlinarith)
  have h2 : -x/r < 1 := (div_lt_iff₀ hr).mpr (by nlinarith)
  let t := arccos (-x/r)
  have ht : 0 < t := arccos_pos.mpr h2
  have ht' : t < π := arccos_lt_pi.mpr h1
  have hc : cos t = -x/r := cos_arccos h1.le h2.le
  have hx : abscissa r t = x := by
    unfold abscissa
    rw [hc]
    field_simp
  refine ⟨r,t,hr,ht,ht',hx,?_⟩
  have hsin := mul_pos hr (sin_pos_of_pos_of_lt_pi ht ht')
  have hcos : (r*cos t)^2 = x^2 := by
    unfold abscissa at hx
    rw [neg_mul] at hx
    rw [show r*cos t = -x by linarith]
    ring
  have htr : r^2*(sin t ^ 2 + cos t ^ 2) = r^2 := by rw [sin_sq_add_cos_sq,mul_one]
  have hsq : (r*sin t)^2 = y^2 := by linarith only [htr,hcos,he]
  exact (sq_eq_sq₀ hsin.le hy.le).mp hsq

theorem Rim.raw {k : ℕ} {X Y : ℕ → ℝ} (h : Rim k X Y)
    (hb : ∀ i, i < k → 0 ≤ block (X (i+1)) (Y (i+1)) (X i) (Y i))
    (n : ℕ) (hn : n ≤ k) :
    ∃ r t, Raw n r t (areaFan X Y n) (momentFan X Y n) ∧
      abscissa r t = X n ∧ r*sin t = Y n := by
  induction n with
  | zero =>
    exact ⟨1,0,.start zero_lt_one le_rfl,by simp [abscissa,h.root.1],by simp [h.root.2]⟩
  | succ i ih =>
    obtain ⟨R,x,prev,hx,hy⟩ := ih (by omega)
    obtain ⟨r,t,hr,ht,ht',hx',hy'⟩ := upper_polar (X (i+1)) (Y (i+1)) (h.upper i hn)
    obtain ⟨hR,_,hx0,hxπ,_,_⟩ := raw_bounds prev
    have harea : area2 R r x t = crossW X Y i := by
      unfold area2 crossW
      rw [← hx,← hy,← hx',← hy',sin_sub]
      unfold abscissa
      ring
    have ht0 : x < t := by
      by_contra! hneg
      have hs := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hneg)
         (show x-t ≤ π by linarith)
      have hs' : sin (t-x) ≤ 0 := by rw [← neg_sub x t,sin_neg]; linarith
      have he : area2 R r x t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_pos hR hr).le hs'
      linarith only [he,harea,h.cross_pos i hn]
    have horder : abscissa R x < abscissa r t := by rw [hx,hx']; exact h.inc i hn
    have hblock : r ≤ R*cos (t-x) := by
      have hm := hb i hn
      rw [← hx,← hy,← hx',← hy'] at hm
      exact polar_bound r R x t hr hm
    have he := Raw.add prev hr ht0 ht' horder hblock
    rw [harea,hx,hx'] at he
    exact ⟨r,t,he,hx',hy'⟩

noncomputable def baseX (k : ℕ) (X Y : ℕ → ℝ) : ℝ :=
  (momentFan X Y k+2*(X k)^2*Y k)/(3*(areaFan X Y k+X k*Y k))

noncomputable def projectionX (k : ℕ) (X Y : ℕ → ℝ) (a : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..1, ((1-t)*baseX k X Y+t*a)*(1-t)^2) /
  (∫ t in (0:ℝ)..1, (1-t)^2)

theorem Rim.moment {k : ℕ} {X Y : ℕ → ℝ} (h : Rim k X Y)
    {a : ℝ} (ha : a < X k) (hc : projectionX k X Y a = 0) :
    1/3 < X k ∧ 0 < momentFan X Y k + X k*areaFan X Y k + 3*X k^2*Y k := by
  have hy := h.positive k h.length le_rfl
  have hx := h.endX
  have hb := h.area_nonneg k le_rfl
  have hp : 0 < areaFan X Y k + X k*Y k := by positivity
  unfold projectionX at hc
  rw [section_centroid] at hc
  have hg : 3*baseX k X Y+a = 0 := by linarith
  have hj : 0 < momentFan X Y k + X k*areaFan X Y k + 3*X k^2*Y k := by
    unfold baseX at hg
    field_simp at hg
    linarith only [hg,mul_pos hp (sub_pos.mpr ha)]
  refine ⟨?_,hj⟩
  have hs := h.fan_limit k le_rfl
  have hm : 0 < (areaFan X Y k+X k*Y k)*(3*X k-1) := by linarith only [hs,hj]
  linarith only [pos_of_mul_pos_right hm hp.le]

/-- Continuous normalized mirror-pyramid lower bound. The input is the
upper graph with its reflection, the projected centroid equation,
an apex blocker and one of the three incident nonnegative products
at each upper vertex. No numerical table is a hypothesis. -/
theorem normalized_lower (k : ℕ) (X Y : ℕ → ℝ) (a h : ℝ)
    (r : Rim k X Y) (hh : 0 < h)
    (hc : projectionX k X Y a = 0)
    (ha : ∃ t, -1 ≤ t ∧ t ≤ X k ∧ h^2/4 ≤ a*(t-a))
    (hb : ∀ i, i < k →
       0 ≤ block (X (i+1)) (Y (i+1)) (X i) (Y i) ∨
       0 ≤ block (X (i+1)) (Y (i+1)) (X (i+2)) (Y (i+2)) ∨
       h^2/4 ≤ block (X (i+1)) (Y (i+1)) a 0) :
    16 ≤ 2*k+2 := by
  obtain ⟨t,hu,hv,hw⟩ := ha
  obtain ⟨hlo,hhi⟩ := axis_inside a (X k) t h r.endX hh hu hv hw
  obtain ⟨hx,hj⟩ := r.moment hhi hc
  obtain ⟨R,y,c,hX,hY⟩ := r.raw (r.forced hlo hhi hh hb) k le_rfl
  exact sixteen_vertices k R y _ _ c (by rwa [hX]) (by rwa [hX,hY])

#print axioms upper_polar
#print axioms Rim.raw
#print axioms Rim.moment
#print axioms normalized_lower
end Pyramid
