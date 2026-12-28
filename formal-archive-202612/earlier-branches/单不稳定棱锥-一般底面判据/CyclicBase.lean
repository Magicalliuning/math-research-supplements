import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two-step obstruction for arbitrary pyramids and the cyclic-base case.
All variables are real. For the finite model the circle has radius one and
the projected volume centroid c is (t,0). The quantity 4c-p equals three
times the base area centroid. No ordering or minimum gap is imposed.
-/

namespace CyclicBase

noncomputable section
abbrev Pt := ℝ × ℝ

def fromBase (c p : Pt) (h : ℝ) (w : Pt) : ℝ :=
  (w.1-c.1)*(p.1-w.1)+(w.2-c.2)*(p.2-w.2)-h^2/4

def fromTop (c p : Pt) (h : ℝ) (v : Pt) : ℝ :=
  (p.1-c.1)*(v.1-p.1)+(p.2-c.2)*(v.2-p.2)-3*h^2/4

def rim (c w v : Pt) : ℝ :=
  (w.1-c.1)*(v.1-w.1)+(w.2-c.2)*(v.2-w.2)

def sep (w v : Pt) : ℝ := (w.1-v.1)^2+(w.2-v.2)^2

def ext (w v z : Pt) : ℝ := (w.1-v.1)*(z.1-w.1)+(w.2-v.2)*(z.2-w.2)

/-- The directional bound given by the area-weighted fan at v. -/
def Fan (B : Finset Pt) (c p : Pt) : Prop :=
  ∀ v ∈ B, ∀ a b : ℝ, ∃ z ∈ B,
    (4*c.1-p.1-v.1)*a+(4*c.2-p.2-v.2)*b ≤ 2*(z.1*a+z.2*b)

theorem two_step {c p w v : Pt} {h : ℝ}
    (hw : 0 ≤ fromBase c p h w) (hv : 0 ≤ fromTop c p h v) :
    h^2 + (p.1-(w.1+v.1)/2)^2 + (p.2-(w.2+v.2)/2)^2 ≤ rim c w v + sep w v/4 := by
  unfold fromBase at hw
  unfold fromTop at hv
  unfold rim sep
  linarith only [hw,hv]

/-- A necessary support excess along w-v for the two weak arrows
w to the apex to v. No concyclicity or normalization is assumed here. -/
theorem support_excess {B : Finset Pt} {c p w v : Pt} {h : ℝ}
    (F : Fan B c p) (hmem : v ∈ B)
    (hw : 0 ≤ fromBase c p h w) (hv : 0 ≤ fromTop c p h v) :
    ∃ z ∈ B, 7/32 * sep w v + 2*h^2 +
      2*((p.1-(5*w.1+3*v.1)/8)^2 + (p.2-(5*w.2+3*v.2)/8)^2) ≤ ext w v z := by
  obtain ⟨z,hz,hz'⟩ := F v hmem (w.1-v.1) (w.2-v.2)
  refine ⟨z,hz,?_⟩
  unfold fromBase at hw
  unfold fromTop at hv
  unfold sep ext
  linarith only [hw,hv,hz']

def On (v : Pt) : Prop := v.1^2+v.2^2 = 1

theorem unit_bounds {v : Pt} (h : On v) : -1 ≤ v.1 ∧ v.1 ≤ 1 := by
  unfold On at h
  constructor <;> nlinarith only [h,sq_nonneg v.2,sq_nonneg (v.1-1),sq_nonneg (v.1+1)]

theorem pos_sep {w v : Pt} (hne : w ≠ v) : 0 < sep w v := by
  unfold sep
  by_cases hx : w.1 = v.1
  · have hy : w.2 ≠ v.2 := fun he => hne (Prod.ext hx he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_nonneg _)

/-- A chord spanning the horizontal axis. -/
theorem cross_bound {w v : Pt} (ow : On w) (ov : On v)
    (wy : w.2 < 0) (vy : 0 ≤ v.2) :
    w.1 - v.1 ≤ sep w v/2 := by
  have hx := mul_nonneg (sub_nonneg.mpr (unit_bounds ow).2)
    (show 0 ≤ 1+v.1 by linarith [(unit_bounds ov).1])
  unfold On at *
  unfold sep
  linarith only [hx,ow,ov,mul_nonpos_of_nonpos_of_nonneg wy.le vy]

theorem rim_strict {w v : Pt} {t : ℝ}
    (ow : On w) (ov : On v) (wy : w.2 < 0)
    (hm : v.2 < 0 → w.1 ≤ v.1) (ht : 0 ≤ t) (ht' : t < 1) (hne : w ≠ v) :
    rim (t,0) w v < 0 := by
  have hs := pos_sep hne
  have eq : rim (t,0) w v = t*(w.1-v.1) - sep w v/2 := by
    unfold On at ow ov
    simp only [rim,sep]
    linarith only [ow,ov]
  rw [eq]
  rcases le_or_gt w.1 v.1 with hx|hx
  · linarith only [hs,mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hx)]
  · have hy : 0 ≤ v.2 := le_of_not_gt fun hn => (hm hn).not_gt hx
    linarith only [cross_bound ow ov wy hy,
      mul_lt_mul_of_pos_right ht' (sub_pos.mpr hx)]

theorem short_chord {w v z : Pt} (ow : On w) (ov : On v) (oz : On z)
    (hex : 7/32 * sep w v < ext w v z) : 0 < w.1*v.1+w.2*v.2 := by
  unfold On at *
  unfold sep ext at hex
  linarith only [ow,ov,oz,hex,sq_nonneg (w.1-v.1-3*z.1/2),
    sq_nonneg (w.2-v.2-3*z.2/2)]

/-- If another point is strictly beyond w along w-v, the chord's
midpoint has negative first coordinate. -/
theorem left_midpoint {w v z : Pt} (ow : On w) (ov : On v) (oz : On z)
    (wy : w.2 < 0) (vy : 0 ≤ v.2) (hx : v.1 < w.1)
    (hm : z.2 < 0 → w.1 ≤ z.1) (hex : 0 < ext w v z) :
    w.1+v.1 < 0 := by
  have zy : z.2 < 0 := by
    by_contra! hn
    have h₁ := mul_le_mul_of_nonneg_left (unit_bounds oz).2 (sub_nonneg.mpr hx.le)
    have h₂ := mul_nonpos_of_nonpos_of_nonneg (show w.2-v.2 ≤ 0 by linarith) hn
    have h₃ := cross_bound ow ov wy vy
    unfold sep at h₃
    unfold ext at hex
    unfold On at ow ov
    linarith only [h₁,h₂,h₃,ow,ov,hex]
  have zx := hm zy
  by_contra! hs
  have wx : 0 < w.1 := by linarith
  have wy' : w.2 ≤ z.2 := by
    by_contra! hn
    unfold On at oz ow
    linarith only [oz,ow,mul_nonneg (sub_nonneg.mpr zx) (show 0 ≤ z.1+w.1 by linarith),
      mul_pos (sub_pos.mpr hn) (show 0 < -z.2-w.2 by linarith)]
  have vy' : 0 ≤ w.2+v.2 := by
    by_contra! hn
    unfold On at ov ow
    linarith only [ov,ow,mul_nonneg hs (sub_nonneg.mpr hx.le),
      mul_pos (neg_pos.mpr hn) (show 0 < v.2-w.2 by linarith)]
  unfold ext at hex
  unfold On at ow oz
  linarith only [ow,oz,hex,mul_nonneg hs (sub_nonneg.mpr zx),
    mul_nonneg vy' (sub_nonneg.mpr wy'),sq_nonneg (z.1-w.1),sq_nonneg (z.2-w.2)]

theorem far_left {w v : Pt} (ow : On w) (ov : On v)
    (wy : w.2 < 0) (vy : 0 ≤ v.2) (hx : v.1 < w.1)
    (hs : w.1+v.1 < 0) (hd : 0 < w.1*v.1+w.2*v.2) :
    w.1 < 0 ∧ v.1 < -(1/2 : ℝ) := by
  have vn : v.1 < 0 := by linarith
  have wy' : w.2+v.2 ≤ 0 := by
    by_contra! hn
    unfold On at ov ow
    linarith only [ov,ow,mul_pos (neg_pos.mpr hs) (sub_pos.mpr hx),
      mul_pos hn (show 0 < v.2-w.2 by linarith)]
  have wn : w.1 < 0 := by
    by_contra! h
    linarith only [hd,mul_nonpos_of_nonneg_of_nonpos h vn.le,
      mul_nonpos_of_nonpos_of_nonneg wy.le vy]
  refine ⟨wn,?_⟩
  have hv2 : v.2^2 < v.1^2 := by
    linarith only [hd,mul_nonpos_of_nonpos_of_nonneg wy' vy,
      mul_nonpos_of_nonpos_of_nonneg vn.le (sub_nonneg.mpr hx.le)]
  unfold On at ov
  by_contra! h
  linarith only [ov,hv2,mul_nonpos_of_nonpos_of_nonneg vn.le (show 0 ≤ v.1+1/2 by linarith),
    vn,h]

def StrictBase (B : Finset Pt) (c p : Pt) (h : ℝ) (w : Pt) : Prop :=
  (∀ v ∈ B, w ≠ v → rim c w v < 0) ∧ fromBase c p h w < 0

theorem lower_strict {B : Finset Pt} {t h : ℝ} {p w : Pt}
    (O : ∀ z ∈ B, On z) (F : Fan B (t,0) p)
    (ht : 0 ≤ t) (ht' : t < 1) (hh : 0 < h)
    (hA : ∃ v ∈ B, 0 ≤ fromTop (t,0) p h v)
    (hw : w ∈ B) (wy : w.2 < 0)
    (hm : ∀ z ∈ B, z.2 < 0 → w.1 ≤ z.1) :
    StrictBase B (t,0) p h w := by
  have ow := O w hw
  refine ⟨fun u hu => rim_strict ow (O u hu) wy (hm u hu) ht ht', ?_⟩
  by_contra! hW
  obtain ⟨v,hv,hV⟩ := hA
  have ov := O v hv
  have hp := sq_pos_of_pos hh
  have htsep : sep w v/4 < t*(w.1-v.1) := by
    have e := two_step hW hV
    simp only [rim,sep] at e ⊢
    unfold On at ow ov
    linarith only [e,hp,ow,ov,sq_nonneg (p.1-(w.1+v.1)/2),sq_nonneg (p.2-(w.2+v.2)/2)]
  have hx : v.1 < w.1 := by
    by_contra! hn
    unfold sep at htsep
    linarith only [htsep,mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hn),
      sq_nonneg (w.1-v.1),sq_nonneg (w.2-v.2)]
  have vy : 0 ≤ v.2 := le_of_not_gt fun hy => hx.not_ge (hm v hv hy)
  have ht2 : 1/2 < t := by
    by_contra! hn
    linarith only [htsep,cross_bound ow ov wy vy,
      mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hx.le)]
  obtain ⟨z,hz,hex⟩ := support_excess F hv hW hV
  have he : 7/32 * sep w v < ext w v z := by
    linarith only [hex,hp,sq_nonneg (p.1-(5*w.1+3*v.1)/8),sq_nonneg (p.2-(5*w.2+3*v.2)/8)]
  have he' : 0 < ext w v z := by
    unfold sep at he
    linarith only [he,sq_nonneg (w.1-v.1),sq_nonneg (w.2-v.2)]
  have hs := left_midpoint ow ov (O z hz) wy vy hx (hm z hz) he'
  obtain ⟨wn,vn⟩ := far_left ow ov wy vy hx hs (short_chord ow ov (O z hz) he)
  obtain ⟨u,hu,hsu⟩ := F v hv 1 0
  have px : t < p.1 := by
    simp only [mul_one,mul_zero,add_zero] at hsu
    linarith only [hsu,(unit_bounds (O u hu)).2,ht2,vn]
  simp only [fromBase,fromTop,sub_zero] at hW hV
  have py : p.2 < 0 := by
    by_contra! hn
    linarith only [hW,hp,
      mul_nonpos_of_nonpos_of_nonneg (show w.1-t ≤ 0 by linarith) (show 0 ≤ p.1-w.1 by linarith),
      mul_nonpos_of_nonpos_of_nonneg wy.le (show 0 ≤ p.2-w.2 by linarith)]
  linarith only [hV,hp,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr px.le)
    (show v.1-p.1 ≤ 0 by linarith),
    mul_nonpos_of_nonpos_of_nonneg py.le (show 0 ≤ v.2-p.2 by linarith)]

theorem exists_lower {B : Finset Pt} {t h : ℝ} {p : Pt}
    (O : ∀ z ∈ B, On z) (F : Fan B (t,0) p)
    (ht : 0 ≤ t) (ht' : t < 1) (hh : 0 < h)
    (hA : ∃ v ∈ B, 0 ≤ fromTop (t,0) p h v)
    (hlo : ∃ w ∈ B, w.2 < 0) :
    ∃ w ∈ B, w.2 < 0 ∧ StrictBase B (t,0) p h w := by
  classical
  obtain ⟨w,hw,hw'⟩ := hlo
  have hn : (B.filter fun a => a.2 < 0).Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw,hw'⟩⟩
  obtain ⟨z,hz,hm⟩ := Finset.exists_min_image _ Prod.fst hn
  obtain ⟨hz₁,hz₂⟩ := Finset.mem_filter.mp hz
  exact ⟨z,hz₁,hz₂,lower_strict O F ht ht' hh hA hz₁ hz₂
    (fun u hu hy => hm u (Finset.mem_filter.mpr ⟨hu,hy⟩))⟩

def Two (B : Finset Pt) (c p : Pt) (h : ℝ) : Prop :=
  ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ StrictBase B c p h u ∧ StrictBase B c p h v

def Blocked (B : Finset Pt) (c p : Pt) (h : ℝ) : Prop :=
  ∃ v ∈ B, 0 ≤ fromTop c p h v

/-- Coordinate changes used below are orthogonal and fix the origin. -/
structure Frame (f : Pt → Pt) : Prop where
  inj : Function.Injective f
  keep : ∀ c w v, rim (f c) (f w) (f v) = rim c w v
  fan : ∀ {B : Finset Pt} {c p : Pt}, Fan B c p → Fan (B.image f) (f c) (f p)

def flip (q : Pt) : Pt := (q.1,-q.2)
def swap (q : Pt) : Pt := (q.2,q.1)
def negX (q : Pt) : Pt := (-q.1,q.2)

theorem flip_frame : Frame flip := by
  refine ⟨fun a b h => ?_,fun c w v => ?_,?_⟩
  · simpa [flip] using congrArg flip h
  · simp only [rim,flip]; ring
  · intro B c p F v hv a b
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨z,hz,h⟩ := F u hu a (-b)
    refine ⟨flip z,Finset.mem_image_of_mem _ hz,?_⟩
    simp only [flip]
    linarith only [h]

theorem swap_frame : Frame swap := by
  refine ⟨fun a b h => ?_,fun c w v => ?_,?_⟩
  · simpa [swap] using congrArg swap h
  · simp only [rim,swap]; ring
  · intro B c p F v hv a b
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨z,hz,h⟩ := F u hu b a
    refine ⟨swap z,Finset.mem_image_of_mem _ hz,?_⟩
    simp only [swap]
    linarith only [h]

theorem negX_frame : Frame negX := by
  refine ⟨fun a b h => ?_,fun c w v => ?_,?_⟩
  · simpa [negX] using congrArg negX h
  · simp only [rim,negX]; ring
  · intro B c p F v hv a b
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨z,hz,h⟩ := F u hu (-a) b
    refine ⟨negX z,Finset.mem_image_of_mem _ hz,?_⟩
    simp only [negX]
    linarith only [h]

variable {B : Finset Pt} {c p : Pt} {h : ℝ} {f : Pt → Pt}

theorem Frame.blocked (R : Frame f) (H : Blocked B c p h) :
    Blocked (B.image f) (f c) (f p) h := by
  obtain ⟨v,hv,hv'⟩ := H
  refine ⟨f v,Finset.mem_image_of_mem _ hv,?_⟩
  change 0 ≤ rim (f c) (f p) (f v)-3*h^2/4
  rw [R.keep]
  exact hv'

theorem Frame.pull (R : Frame f) {w : Pt}
    (H : StrictBase (B.image f) (f c) (f p) h (f w)) : StrictBase B c p h w := by
  constructor
  · intro u hu hne
    rw [← R.keep]
    exact H.1 _ (Finset.mem_image_of_mem _ hu) (mt (@R.inj w u) hne)
  · change rim c w p - h^2/4 < 0
    rw [← R.keep]
    exact H.2

theorem Frame.pull_two (R : Frame f)
    (H : Two (B.image f) (f c) (f p) h) : Two B c p h := by
  obtain ⟨x,hx,y,hy,hne,hx',hy'⟩ := H
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨u,hu,v,hv,mt (congrArg f) hne,R.pull hx',R.pull hy'⟩

theorem opposite_sides {t : ℝ} (O : ∀ z ∈ B, On z) (F : Fan B (t,0) p)
    (ht : 0 ≤ t) (ht' : t < 1) (hh : 0 < h) (A : Blocked B (t,0) p h)
    (lo : ∃ w ∈ B, w.2 < 0) (hi : ∃ w ∈ B, 0 < w.2) :
    Two B (t,0) p h := by
  obtain ⟨u,hu,uy,us⟩ := exists_lower O F ht ht' hh A lo
  have O' : ∀ z ∈ B.image flip, On z := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    simpa [flip,On] using O w hw
  obtain ⟨a,ha,ha'⟩ := hi
  have lo' : ∃ z ∈ B.image flip, z.2 < 0 :=
    ⟨flip a,Finset.mem_image_of_mem _ ha,neg_neg_of_pos ha'⟩
  have h0 : flip (t,0) = (t,0) := by simp [flip]
  have f' := flip_frame.fan F
  have a' := flip_frame.blocked A
  rw [h0] at f' a'
  obtain ⟨v,hv,vy,vs⟩ := exists_lower O' f' ht ht' hh a' lo'
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
  rw [← h0] at vs
  refine ⟨u,hu,b,hb,?_,us,flip_frame.pull vs⟩
  intro e
  subst b
  simp only [flip] at vy
  linarith only [vy,uy]

theorem dist_monotone {c w v : Pt} (hne : w ≠ v) (h : sep v c ≤ sep w c) :
    rim c w v < 0 := by
  have hpos := pos_sep hne
  unfold sep at hpos h
  unfold rim
  linarith only [hpos,h]

/-- Farthest-base argument for the finite fan model. -/
theorem farthest_strict (F : Fan B c p) (hh : 0 < h) (hn : B.Nonempty) :
    ∃ w ∈ B, StrictBase B c p h w := by
  obtain ⟨w,hw,hm⟩ := Finset.exists_max_image B (fun u => sep u c) hn
  refine ⟨w,hw,(fun v hv hne => dist_monotone hne (hm v hv)),?_⟩
  obtain ⟨u,hu,hh'⟩ := F w hw (2*c.1-p.1-w.1) (2*c.2-p.2-w.2)
  have hs : sep u c ≤ sep w c := hm u hu
  unfold sep at hs
  unfold fromBase
  linarith only [hh',hs,sq_pos_of_pos hh,
    sq_nonneg (p.1+w.1+2*u.1-4*c.1),sq_nonneg (p.2+w.2+2*u.2-4*c.2),
    sq_nonneg (w.1-p.1),sq_nonneg (w.2-p.2)]

theorem span (F : Fan B c p) (Y : ∀ z ∈ B, z.2 ≤ c.2) {z : Pt} (hz : z ∈ B) :
    c.2-z.2 ≤ p.2-c.2 := by
  obtain ⟨u,hu,hu'⟩ := F z hz 0 1
  linarith only [hu',Y u hu]

theorem separated {u v : Pt} (F : Fan B c p) (Y : ∀ z ∈ B, z.2 ≤ c.2)
    (hu : u ∈ B) (hv : v ∈ B)
    (large : (p.2-c.2)^2 < sep u c)
    (sgn : (u.1-c.1)*(v.1-c.1) ≤ 0) : rim c u v < 0 := by
  have h₁ := span F Y hu
  have h₂ := span F Y hv
  have hp : 0 ≤ p.2-c.2 := by linarith only [h₁,Y u hu]
  have h₃ := mul_le_mul h₁ h₂ (sub_nonneg.mpr (Y v hv)) hp
  unfold sep at large
  unfold rim
  linarith only [h₃,large,sgn]

theorem below_oriented (F : Fan B c p) (Y : ∀ z ∈ B, z.2 ≤ c.2)
    (T : c.1 ≤ p.1) (hh : 0 < h) (A : Blocked B c p h) :
    Two B c p h := by
  classical
  obtain ⟨d,hd,hd'⟩ := A
  have hp := sq_pos_of_pos hh
  have hY : c.2 ≤ p.2 := by linarith only [span F Y hd,Y d hd]
  have hr : (p.2-c.2)^2 + 3*h^2/4 ≤ (p.1-c.1)*(d.1-p.1) := by
    unfold fromTop at hd'
    linarith only [hd',mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hY)
      (sub_nonpos.mpr (Y d hd))]
  have dx : p.1 < d.1 := by
    by_contra! he
    linarith only [hr,hp,sq_nonneg (p.2-c.2),
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr T) (sub_nonpos.mpr he)]
  have hD : 4*(p.2-c.2)^2 < (d.1-c.1)^2 := by
    linarith only [hr,hp,sq_nonneg (d.1+c.1-2*p.1)]
  obtain ⟨m,hm,hm'⟩ := F d hd (-1) 0
  have mx : m.1 < c.1 := by linarith only [hm',T,dx]
  have hn : (B.filter fun z => z.1 < c.1).Nonempty := ⟨m,Finset.mem_filter.mpr ⟨hm,mx⟩⟩
  have hn' : (B.filter fun z => c.1 < z.1).Nonempty :=
    ⟨d,Finset.mem_filter.mpr ⟨hd,lt_of_le_of_lt T dx⟩⟩
  obtain ⟨u,hu,hmu⟩ := Finset.exists_max_image _ (fun z => sep z c) hn
  obtain ⟨v,hv,hmv⟩ := Finset.exists_max_image _ (fun z => sep z c) hn'
  obtain ⟨hu,ux⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv,vx⟩ := Finset.mem_filter.mp hv
  have ru : (p.2-c.2)^2 < sep u c := by
    have h₁ : sep m c ≤ sep u c := hmu m (Finset.mem_filter.mpr ⟨hm,mx⟩)
    have h₂ := mul_nonneg (show 0 ≤ 2*(c.1-m.1)-(d.1-c.1) by linarith only [hm',T])
      (show 0 ≤ 2*(c.1-m.1)+(d.1-c.1) by linarith only [mx,T,dx])
    unfold sep at h₁ ⊢
    linarith only [h₁,h₂,hD,sq_nonneg (m.2-c.2)]
  have h₃ : sep d c ≤ sep v c :=
    hmv d (Finset.mem_filter.mpr ⟨hd,lt_of_le_of_lt T dx⟩)
  have rv : (p.2-c.2)^2 < sep v c := by
    unfold sep at h₃ ⊢
    linarith only [h₃,hD,sq_nonneg (d.2-c.2),sq_nonneg (p.2-c.2)]
  have hne : u ≠ v := by rintro rfl; exact vx.not_ge ux.le
  refine ⟨u,hu,v,hv,hne,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro z hz hneq
    rcases lt_or_ge z.1 c.1 with hl|hl
    · exact dist_monotone hneq (hmu z (Finset.mem_filter.mpr ⟨hz,hl⟩))
    · exact separated F Y hu hz ru
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ux.le) (sub_nonneg.mpr hl))
  · unfold fromBase
    linarith only [hp,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ux.le)
      (show 0 ≤ p.1-u.1 by linarith only [ux,T]),
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Y u hu))
      (show 0 ≤ p.2-u.2 by linarith only [hY,Y u hu])]
  · intro z hz hneq
    rcases lt_or_ge c.1 z.1 with hr'|hr'
    · exact dist_monotone hneq (hmv z (Finset.mem_filter.mpr ⟨hz,hr'⟩))
    · exact separated F Y hv hz rv
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr vx.le) (sub_nonpos.mpr hr'))
  · unfold sep at h₃
    unfold fromTop at hd'
    unfold fromBase
    linarith only [h₃,hd',hp,sq_nonneg (d.1-p.1),sq_nonneg (d.2-p.2),
      sq_nonneg (v.1-p.1),sq_nonneg (v.2-p.2)]

theorem below (F : Fan B c p) (Y : ∀ z ∈ B, z.2 ≤ c.2)
    (hh : 0 < h) (A : Blocked B c p h) : Two B c p h := by
  rcases le_total c.1 p.1 with hl|hl
  · exact below_oriented F Y hl hh A
  · apply negX_frame.pull_two
    apply below_oriented (negX_frame.fan F) _ (neg_le_neg hl) hh (negX_frame.blocked A)
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact Y w hw

/-- All normalized locations of the projected centroid, including exterior
points and points on the rim. The two witnesses are both base vertices. -/
theorem two_if_blocked {t : ℝ} (O : ∀ z ∈ B, On z) (F : Fan B (t,0) p)
    (ht : 0 ≤ t) (hh : 0 < h) (A : Blocked B (t,0) p h) :
    Two B (t,0) p h := by
  by_cases ht' : t < 1
  · by_cases lo : ∃ w ∈ B, w.2 < 0
    · by_cases hi : ∃ w ∈ B, 0 < w.2
      · exact opposite_sides O F ht ht' hh A lo hi
      · push Not at hi
        exact below F hi hh A
    · push Not at lo
      apply flip_frame.pull_two
      apply below (flip_frame.fan F) _ hh (flip_frame.blocked A)
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      exact neg_le_neg (lo w hw)
  · apply swap_frame.pull_two
    apply below (swap_frame.fan F) _ hh (swap_frame.blocked A)
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact le_trans (unit_bounds (O w hw)).2 (le_of_not_gt ht')

/-- Either two distinct strictly unstable base vertices, or a strictly
unstable apex and a strictly unstable base vertex. -/
theorem cyclic_two {t : ℝ} (hn : B.Nonempty)
    (O : ∀ z ∈ B, On z) (F : Fan B (t,0) p) (ht : 0 ≤ t) (hh : 0 < h) :
    Two B (t,0) p h ∨
    ((∀ v ∈ B, fromTop (t,0) p h v < 0) ∧ ∃ w ∈ B, StrictBase B (t,0) p h w) := by
  by_cases A : Blocked B (t,0) p h
  · exact .inl (two_if_blocked O F ht hh A)
  · refine .inr ⟨?_,farthest_strict F hh hn⟩
    intro v hv
    exact lt_of_not_ge fun hV => A ⟨v,hv,hV⟩

abbrev Triangle := ℝ × Pt × Pt

def first (q : Pt → ℝ) (v : Pt) (l : List Triangle) : ℝ :=
  (l.map fun e => e.1*(q v+q e.2.1+q e.2.2)).sum

/-- For each vertex v, list the pairs of other corners with normalized
triangle areas. Both centroid coordinates use the same list and weights. -/
def AreaFans (B : Finset Pt) (g : Pt) : Prop :=
  ∀ v ∈ B, ∃ l : List Triangle,
    (∀ e ∈ l, 0 ≤ e.1 ∧ e.2.1 ∈ B ∧ e.2.2 ∈ B) ∧
    (l.map Prod.fst).sum = 1 ∧
    first Prod.fst v l = 3*g.1 ∧ first Prod.snd v l = 3*g.2

theorem fan_sum (l : List Triangle) (v z : Pt) (a b : ℝ)
    (hz : ∀ w ∈ B, w.1*a+w.2*b ≤ z.1*a+z.2*b)
    (hl : ∀ e ∈ l, 0 ≤ e.1 ∧ e.2.1 ∈ B ∧ e.2.2 ∈ B) :
    first Prod.fst v l * a + first Prod.snd v l * b ≤
    (l.map Prod.fst).sum * (v.1*a+v.2*b+2*(z.1*a+z.2*b)) := by
  induction l with
  | nil => simp [first]
  | cons e l ih =>
    obtain ⟨hn,hx,hy⟩ := hl e (by simp)
    have h₁ := mul_le_mul_of_nonneg_left (hz _ hx) hn
    have h₂ := mul_le_mul_of_nonneg_left (hz _ hy) hn
    have h₃ := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
    simp only [first,List.map_cons,List.sum_cons] at h₃ ⊢
    linarith only [h₁,h₂,h₃]

theorem toFan {g : Pt} (H : AreaFans B g)
    (hx : 4*c.1 = 3*g.1+p.1) (hy : 4*c.2 = 3*g.2+p.2) :
    Fan B c p := by
  intro v hv a b
  obtain ⟨z,hz,hz'⟩ := Finset.exists_max_image B (fun w => w.1*a+w.2*b) ⟨v,hv⟩
  obtain ⟨l,hl,hn,h₁,h₂⟩ := H v hv
  have hs := fan_sum l v z a b hz' hl
  rw [hn,h₁,h₂] at hs
  refine ⟨z,hz,?_⟩
  rw [hx,hy]
  linarith only [hs]

/-- Main result with normalized area data and both explicit centroid identities. -/
theorem cyclic_fans {t : ℝ} {g : Pt} (hn : B.Nonempty)
    (O : ∀ z ∈ B, On z) (H : AreaFans B g)
    (hx : 4*t = 3*g.1+p.1) (hy : 0 = 3*g.2+p.2) (ht : 0 ≤ t) (hh : 0 < h) :
    Two B (t,0) p h ∨
    ((∀ v ∈ B, fromTop (t,0) p h v < 0) ∧ ∃ w ∈ B, StrictBase B (t,0) p h w) :=
  cyclic_two hn O (toFan H hx (by simpa using hy)) ht hh


/-- In a true convex polygon, the fan from v has a positive area
triangle incident with any specified second corner w. List that triangle
first. This condition is used only to make the support inequality strict. -/
def Hits (B : Finset Pt) (g v w : Pt) : Prop :=
  ∃ r : ℝ, ∃ u ∈ B, ∃ l : List Triangle,
    0 < r ∧ (∀ e ∈ l, 0 ≤ e.1 ∧ e.2.1 ∈ B ∧ e.2.2 ∈ B) ∧
    r+(l.map Prod.fst).sum = 1 ∧
    r*(v.1+w.1+u.1)+first Prod.fst v l = 3*g.1 ∧
    r*(v.2+w.2+u.2)+first Prod.snd v l = 3*g.2

theorem fan_strict {v w z g : Pt} {a b : ℝ} (J : Hits B g v w)
    (hm : ∀ y ∈ B, y.1*a+y.2*b ≤ z.1*a+z.2*b)
    (hw : w.1*a+w.2*b < z.1*a+z.2*b) :
    (3*g.1-v.1)*a+(3*g.2-v.2)*b < 2*(z.1*a+z.2*b) := by
  obtain ⟨r,u,hu,l,hr,hl,hn,hx,hy⟩ := J
  have h₀ := fan_sum l v z a b hm hl
  have h₁ := mul_lt_mul_of_pos_left hw hr
  have h₂ := mul_le_mul_of_nonneg_left (hm _ hu) hr.le
  rw [show (l.map Prod.fst).sum = 1-r from by linarith only [hn]] at h₀
  rw [← hx,← hy]
  linarith only [h₀,h₁,h₂]

theorem strict_excess {v w g : Pt} (hh : 0 < h)
    (F : AreaFans B g) (J : Hits B g v w)
    (hx : 4*c.1 = 3*g.1+p.1) (hy : 4*c.2 = 3*g.2+p.2) (hm : v ∈ B)
    (hw : 0 ≤ fromBase c p h w) (hv : 0 ≤ fromTop c p h v) :
    ∃ z ∈ B, 7/32 * sep w v + 2*h^2 +
      2*((p.1-(5*w.1+3*v.1)/8)^2 + (p.2-(5*w.2+3*v.2)/8)^2) < ext w v z := by
  obtain ⟨u,hu,hu'⟩ := support_excess (toFan F hx hy) hm hw hv
  obtain ⟨z,hz,hz'⟩ := Finset.exists_max_image B
    (fun y => y.1*(w.1-v.1)+y.2*(w.2-v.2)) ⟨v,hm⟩
  have he : 0 < ext w v u := by
    unfold sep at hu'
    linarith only [hu',sq_nonneg (w.1-v.1),sq_nonneg (w.2-v.2),sq_pos_of_pos hh,
      sq_nonneg (p.1-(5*w.1+3*v.1)/8),sq_nonneg (p.2-(5*w.2+3*v.2)/8)]
  have hz₁ := hz' u hu
  have ht := fan_strict (a := w.1-v.1) (b := w.2-v.2) J (z := z) hz'
    (by unfold ext at he; linarith only [he,hz₁])
  have ht' : (4*c.1-p.1-v.1)*(w.1-v.1)+(4*c.2-p.2-v.2)*(w.2-v.2) <
      2*(z.1*(w.1-v.1)+z.2*(w.2-v.2)) := by
    rw [hx,hy]
    linarith only [ht]
  refine ⟨z,hz,?_⟩
  unfold fromBase at hw
  unfold fromTop at hv
  unfold sep ext
  linarith only [hw,hv,ht']

/-- Quadrilateral (0,0), (1,0), (-a,n), (-a,k). The two triangle
areas relative to their sum are r and 1-r. -/
def Quad (a k n r : ℝ) (g : Pt) : Prop :=
  0 < a ∧ 0 < k ∧ k < n ∧ 0 < r ∧ r < 1 ∧
  (1-r)*k = r*(1+a)*(n-k) ∧
  3*g.1 = r*(1-a)+(1-r)*(1-2*a) ∧ 3*g.2 = r*k+(1-r)*(k+n)

theorem make_quad {a r : ℝ} {g : Pt} (ha : 0 < a) (hr : 0 < r) (hr' : r < 1)
    (hx : 3*g.1 = 1-2*a+r*a) (hy : 0 < g.2) :
    ∃ k n : ℝ, Quad a k n r g := by
  let d := (1-r)/(r*(1+a))
  have den := mul_pos hr (show 0 < 1+a by linarith)
  have hd : 0 < d := div_pos (sub_pos.mpr hr') den
  have he : d*(r*(1+a)) = 1-r := div_mul_cancel₀ _ den.ne'
  let e := r+(1-r)*(2+d)
  have he' : 0 < e := add_pos hr (mul_pos (sub_pos.mpr hr') (by linarith))
  let k := 3*g.2/e
  have hk : 0 < k := div_pos (by linarith) he'
  have hke : k*e = 3*g.2 := div_mul_cancel₀ _ he'.ne'
  refine ⟨k,k+k*d,ha,hk,lt_add_of_pos_right _ (mul_pos hk hd),hr,hr',?_,?_,?_⟩
  · linarith only [congrArg (fun z : ℝ => k*z) he]
  · linarith only [hx]
  · dsimp [e] at hke
    linarith only [hke]

theorem choose_slope {e : ℝ} (d : ℝ) (he : 0 < e) :
    ∃ y u : ℝ, 0 < y ∧ u*y = d ∧ u^2 < e := by
  let y := (e + d^2)/e
  have h : 1 ≤ y := (le_div_iff₀ he).mpr (by linarith [sq_nonneg d])
  have hy : 0 < y := by linarith
  have heq : y*e = e + d^2 := div_mul_cancel₀ _ he.ne'
  let u := d/y
  have hu : u*y = d := div_mul_cancel₀ _ hy.ne'
  refine ⟨y,u,hy,hu,?_⟩
  have h' : (u*y)^2 < e*y^2 := by
    rw [hu]
    linarith only [he,heq,mul_nonneg (mul_pos he hy).le (sub_nonneg.mpr h)]
  by_contra! hn
  linarith only [h',mul_le_mul_of_nonneg_right hn (sq_nonneg y)]

/-- Sharpness concerns just the two arrows, without requirements on
the other base vertices. The support excess along w-v equals a. -/
theorem quad_witness {a h : ℝ} (ha : 7/32 + 2*h^2 < a) :
    ∃ k n r : ℝ, ∃ g p c : Pt, Quad a k n r g ∧
      4*c.1 = 3*g.1+p.1 ∧ 4*c.2 = 3*g.2+p.2 ∧
      0 < fromBase c p h (0,0) ∧ 0 < fromTop c p h (1,0) := by
  let L := 7/32+2*h^2
  have hL : 0 < L := by unfold L; linarith [sq_nonneg h]
  have hp : 0 < a := lt_trans hL ha
  let r := (a-L)/a
  have hr : 0 < r := div_pos (sub_pos.mpr ha) hp
  have hr' : r < 1 := (div_lt_iff₀ hp).mpr (by linarith only [hL])
  have hR : r*a = a-L := div_mul_cancel₀ _ hp.ne'
  let x := (1-a-L)/3
  obtain ⟨y,u,hy,hu,he⟩ := choose_slope (3/32+x/8)
    (show 0 < (a-L)/4 by linarith only [show L < a from ha])
  have hx : 3*x = 1-2*a+r*a := by unfold x; linarith only [hR]
  obtain ⟨k,n,hq⟩ := make_quad (g := (x,y)) hp hr hr' hx hy
  refine ⟨k,n,r,(x,y),(3/8,-u),((3*x+3/8)/4,(3*y-u)/4),hq,?_,?_,?_,?_⟩
  · simp only; ring
  · simp only; ring
  · simp only [fromBase]
    unfold x L at *
    linarith only [he,hu]
  · simp only [fromTop]
    unfold x L at *
    linarith only [he,hu]

end
#print axioms two_step
#print axioms support_excess
#print axioms unit_bounds
#print axioms pos_sep
#print axioms cross_bound
#print axioms rim_strict
#print axioms short_chord
#print axioms left_midpoint
#print axioms far_left
#print axioms lower_strict
#print axioms exists_lower
#print axioms flip_frame
#print axioms swap_frame
#print axioms negX_frame
#print axioms Frame.blocked
#print axioms Frame.pull
#print axioms Frame.pull_two
#print axioms opposite_sides
#print axioms dist_monotone
#print axioms farthest_strict
#print axioms span
#print axioms separated
#print axioms below_oriented
#print axioms below
#print axioms two_if_blocked
#print axioms cyclic_two
#print axioms fan_sum
#print axioms toFan
#print axioms cyclic_fans
#print axioms fan_strict
#print axioms strict_excess
#print axioms make_quad
#print axioms choose_slope
#print axioms quad_witness
#check @strict_excess
#check @cyclic_fans
#check @quad_witness
end CyclicBase
