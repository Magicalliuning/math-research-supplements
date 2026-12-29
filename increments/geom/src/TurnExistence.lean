import PolyWidth

/-! At a regular point, maximize oriented area over two convex
inequalities. At a maximum both inequalities must be active. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Wang.Perimeter.Fan

variable {F : Fan} {x y : Plane} {a : Form} {u : ℝ}

structure Regular (F : Fan) (x : Plane) (u : ℝ) : Prop where
  ne : x ≠ 0
  single : F.Single x
  inside : F.width x < 2
  pos : 0 < u
  upper : u < 2

def feasible (F : Fan) (x : Plane) (a : Form) (u : ℝ) :=
  {y : Plane | F.gap a y ≤ u} ∩ {y | F.gap a (-x-y) ≤ 2-u}

structure Turn (F : Fan) (x : Plane) (u : ℝ) (y : Plane) : Prop where
  pos : 0 < cross x y
  perimeter : F.p x + F.p y + F.p (-x-y) = 2
  label : ∃ a, F.Face x a ∧ F.gap a y = u

lemma Turn.first (h : F.Turn x u y) (hr : F.Regular x u) (ha : F.Face x a) :
    F.gap a y = u := by
  obtain ⟨b,hb,he⟩ := h.label
  rwa [hr.single b a hb ha] at he

lemma Turn.second (h : F.Turn x u y) (hr : F.Regular x u) (ha : F.Face x a) :
    F.gap a (-x-y) = 2-u := by
  have he := ha.total (z := -x-y) (y := y) (by abel)
  linarith [h.perimeter,h.first hr ha]

lemma Turn.feasible_mem (h : F.Turn x u y) (hr : F.Regular x u) (ha : F.Face x a) :
    y ∈ F.feasible x a u := ⟨(h.first hr ha).le,(h.second hr ha).le⟩

lemma feasible_compact (hK : IsCompact F.region) (x : Plane) (ha : F.Face x a) (u : ℝ) :
    IsCompact (F.feasible x a u) := by
  have hc : IsClosed (F.feasible x a u) :=
    (isClosed_le (F.gap_cont a) continuous_const).inter
      (isClosed_le ((F.gap_cont a).comp (continuous_const.sub continuous_id)) continuous_const)
  refine hK.of_isClosed_subset hc ?_
  rintro y ⟨hy,hz⟩
  have he := ha.total (y := y) (z := -x-y) (by abel)
  apply F.point_mem (z := x) (y := -x-y) (by abel)
  change F.gap a y ≤ u at hy
  change F.gap a (-x-y) ≤ 2-u at hz
  linarith

lemma improve (hx : x ≠ 0) (hl : F.gap a y < u) (hu : F.gap a (-x-y) < 2-u) :
    ∃ y' ∈ F.feasible x a u, cross x y < cross x y' := by
  obtain ⟨v,hv⟩ := cross_pos hx
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), F.gap a (y+t • v) < u :=
    (show Continuous (fun t : ℝ => F.gap a (y+t • v)) from
      (F.gap_cont a).comp (by fun_prop)).continuousAt.eventually_lt
        continuousAt_const (by simpa using hl)
  have ht' : ∀ᶠ t in 𝓝 (0:ℝ), F.gap a (-x-(y+t • v)) < 2-u :=
    (show Continuous (fun t : ℝ => F.gap a (-x-(y+t • v))) from
      (F.gap_cont a).comp (by fun_prop)).continuousAt.eventually_lt
        continuousAt_const (by simpa using hu)
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht0,h1,h2⟩ := (hpos.and ((ht.and ht').filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,⟨h1.le,h2.le⟩,by rw [cross_add,cross_smul]; exact lt_add_of_pos_right _ (mul_pos ht0 hv)⟩

lemma positive_feasible (hr : F.Regular x u) (ha : F.Face x a) :
    ∃ y ∈ F.feasible x a u, 0 < cross x y := by
  let y := (u/2) • (-x)
  have h1 : F.gap a y < u := by
    unfold y
    rw [F.gap_scale a (div_nonneg hr.pos.le (by norm_num)),ha.opposite]
    nlinarith [hr.inside,hr.pos]
  have h2 : F.gap a (-x-y) < 2-u := by
    have ht : 0 < 2-u := sub_pos.mpr hr.upper
    rw [show -x-y = ((2-u)/2) • (-x) by
      unfold y
      rw [show (2-u)/2 = 1-u/2 by ring,sub_smul,one_smul],
      F.gap_scale a (by positivity),ha.opposite]
    nlinarith [hr.inside]
  obtain ⟨y',hy',hh⟩ := improve hr.ne h1 h2
  have hz : cross x y = 0 := by
    unfold y
    simp only [cross,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]; ring
  exact ⟨y',hy',hz ▸ hh⟩

lemma maximal_tight (hr : F.Regular x u) (ha : F.Face x a)
    (hy : y ∈ F.feasible x a u) (hm : IsMaxOn (cross x) (F.feasible x a u) y) :
    F.gap a y = u ∧ F.gap a (-x-y) = 2-u := by
  have no (z : Plane) (he : cross x z = cross x y)
      (h₁ : F.gap a z < u) (h₂ : F.gap a (-x-z) < 2-u) : False := by
    obtain ⟨q,hq,hgt⟩ := improve hr.ne h₁ h₂
    exact hgt.not_ge ((hm hq).trans_eq he.symm)
  obtain ⟨hy1,hy2⟩ := hy
  change F.gap a y ≤ u at hy1
  change F.gap a (-x-y) ≤ 2-u at hy2
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  constructor
  · refine hy1.eq_or_lt.resolve_right fun hl => ?_
    have ht : ∀ᶠ t in 𝓝 (0:ℝ), F.gap a (y-t • x) < u :=
      (show Continuous (fun t : ℝ => F.gap a (y-t • x)) from
        (F.gap_cont a).comp (by fun_prop)).continuousAt.eventually_lt
          continuousAt_const (by simpa using hl)
    obtain ⟨t,ht0,ht'⟩ := (hp.and (ht.filter_mono nhdsWithin_le_nhds)).exists
    apply no (y-t • x) (by simp [cross_sub,cross_smul,cross_self]) ht'
    rw [show -x-(y-t • x) = -x-y+t • x by abel]
    exact ha.shorten hr.single (sub_pos.mpr hr.upper) ht0 hy2
  · refine hy2.eq_or_lt.resolve_right fun hl => ?_
    have ht : ∀ᶠ t in 𝓝 (0:ℝ), F.gap a (-x-(y+t • x)) < 2-u :=
      (show Continuous (fun t : ℝ => F.gap a (-x-(y+t • x))) from
        (F.gap_cont a).comp (by fun_prop)).continuousAt.eventually_lt
          continuousAt_const (by simpa using hl)
    obtain ⟨t,ht0,ht'⟩ := (hp.and (ht.filter_mono nhdsWithin_le_nhds)).exists
    exact no (y+t • x) (by simp [cross_add,cross_smul,cross_self])
      (ha.shorten hr.single hr.pos ht0 hy1) ht'

theorem turn_exists (hK : IsCompact F.region) (hr : F.Regular x u) :
    ∃ y, F.Turn x u y := by
  obtain ⟨a,ha⟩ := F.support x
  obtain ⟨z,hz,hgt⟩ := positive_feasible hr ha
  obtain ⟨y,hy,hm⟩ := (feasible_compact hK x ha u).exists_isMaxOn ⟨z,hz⟩
    (show Continuous (cross x) from cross_cont.comp (continuous_const.prodMk continuous_id)
      ).continuousOn
  obtain ⟨he,he'⟩ := maximal_tight hr ha hy hm
  refine ⟨y,hgt.trans_le (hm hz),?_,a,ha,he⟩
  rw [← ha.total (z := -x-y) (y := y) (by abel),he,he']
  ring

end Wang.Perimeter.Fan
