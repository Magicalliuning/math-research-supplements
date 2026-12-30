import StripGeometry

/-! Monotone, concave half-widths in the plane. Only the restriction of
the function to the closed interval is used. The conclusion is in the
Euclidean normalized-volume formulation of Wang's fifth problem. -/

noncomputable section
open MeasureTheory Set
open OMA.S_finance_convex_body_complete_mixability
namespace Wang.Strip

def rescale (r : ℝ) (hr : 0 < r) : ℝ ≃L[ℝ] ℝ where
  toFun x := x*r
  invFun x := x/r
  map_add' x y := add_mul x y r
  map_smul' a x := by simp [mul_assoc]
  left_inv x := mul_div_cancel_right₀ x hr.ne'
  right_inv x := div_mul_cancel₀ x hr.ne'
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def clip (x : ℝ) : ℝ := min 1 (max 0 x)

lemma normalize_width {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (0:ℝ) 1))
    (hv : ConcaveOn ℝ (Icc 0 1) g) (hd : AntitoneOn g (Icc 0 1))
    (h0 : 0 < g 0) (h1 : 0 ≤ g 1) :
    ∃ r, Width r ∧ ∀ x ∈ Icc (0:ℝ) 1, r x = g x / g 0 := by
  let r := fun x => g (clip x) / g 0
  have ht (x) : clip x ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have he (x) (hx : x ∈ Icc (0:ℝ) 1) : r x = g x / g 0 := by
    simp only [r,clip,max_eq_right hx.1,min_eq_right hx.2]
  have hh : Continuous (g ∘ clip) := hc.comp_continuous (by unfold clip; fun_prop) ht
  refine ⟨r,⟨hh.div_const _,?_,?_,?_,?_⟩,he⟩
  · refine (hv.smul (inv_nonneg.mpr h0.le)).congr ?_
    intro x hx
    rw [he x hx]
    exact (div_eq_inv_mul _ _).symm
  · intro x hx y hy hxy
    rw [he x hx,he y hy]
    exact div_le_div_of_nonneg_right (hd hx hy hxy) h0.le
  · rw [he _ (left_mem_Icc.mpr zero_le_one),div_self h0.ne']
  · rw [he _ (right_mem_Icc.mpr zero_le_one)]
    exact div_nonneg h1 h0.le

theorem monotone_plane {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (0:ℝ) 1))
    (hv : ConcaveOn ℝ (Icc 0 1) g) (hd : AntitoneOn g (Icc 0 1))
    (h0 : 0 < g 0) (h1 : 0 ≤ g 1)
    (e : (ℝ × ℝ) ≃L[ℝ] V 2) (z : V 2) :
    let K := (fun p => z + e p) '' {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ |p.2| ≤ g p.1}
    IsConvexBody K ∧ (∀ n : ℕ, 3 ≤ n → Exact n K) ∧
      (g 1 < g 0 → Asymmetric K ∧ ¬ CompletelyMixable 2 (uniformOn K)) := by
  obtain ⟨r,hr,he⟩ := normalize_width hc hv hd h0 h1
  let E := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (rescale _ h0)
  have hR : region g = E '' region r := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨hx,hy⟩
      change x ∈ Icc (0:ℝ) 1 at hx
      refine ⟨(x,y/g 0),⟨hx,?_⟩,?_⟩
      · change |y/g 0| ≤ r x
        rw [abs_div,abs_of_pos h0,he x hx]
        exact div_le_div_of_nonneg_right hy h0.le
      · change (x,y/g 0*g 0) = (x,y)
        rw [div_mul_cancel₀ _ h0.ne']
    · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,hxy⟩
      change (a,b*g 0) = (x,y) at hxy
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
      refine ⟨ha,?_⟩
      change |b| ≤ r a at hb
      rw [he _ ha] at hb
      change |b*g 0| ≤ g a
      rw [abs_mul,abs_of_pos h0]
      exact (le_div_iff₀ h0).mp hb
  let T := E.trans e
  let A := (fun p => z + T p) '' region r
  have hbody : IsConvexBody A := by
    have h := (hr.body.image T).translate z
    rw [image_image] at h
    exact h
  have heq : (fun p => z + e p) '' region g = A := by
    rw [hR,image_image]
    rfl
  change IsConvexBody ((fun p => z+e p) '' region g) ∧ _
  have ht (h : g 1 < g 0) : Asymmetric A := by
    have hlt : r 1 < 1 := by
      rw [he _ (right_mem_Icc.mpr zero_le_one)]
      exact (div_lt_one h0).mpr h
    have ha := ((hr.asymmetric hlt).image T).translate z
    rwa [image_image] at ha
  have hh : IsConvexBody A ∧ (∀ n : ℕ, 3 ≤ n → Exact n A) ∧
      (g 1 < g 0 → Asymmetric A ∧ ¬ CompletelyMixable 2 (uniformOn A)) :=
    ⟨hbody,fun _ hn => hr.exact T z hn,fun h => ⟨ht h,not_two hbody (ht h)⟩⟩
  rw [← heq] at hh
  exact hh

def axes : V 2 ≃L[ℝ] (ℝ × ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

def halfDisk : Set (V 2) := {x | 0 ≤ x 0 ∧ ‖x‖ ≤ 1}
def arcWidth (t : ℝ) := Real.sqrt (1-t^2)

lemma arc_sq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : arcWidth x ^ 2 = 1-x^2 :=
  Real.sq_sqrt (by nlinarith [hx.1,hx.2])

lemma arc_concave : ConcaveOn ℝ (Icc 0 1) arcWidth := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hv : a*x+b*y ∈ Icc (0:ℝ) 1 := convex_Icc (0:ℝ) 1 hx hy ha hb hab
  simp only [smul_eq_mul]
  have hX : 0 ≤ arcWidth x := Real.sqrt_nonneg _
  have hY : 0 ≤ arcWidth y := Real.sqrt_nonneg _
  have hh (u v : ℝ) : (a*u+b*v)^2 ≤ a*u^2+b*v^2 := by
    have h0 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u-v))
    nlinarith only [h0,congrArg (fun z => z*(a*u^2+b*v^2)) hab]
  apply (Real.le_sqrt (by positivity : 0 ≤ a*arcWidth x + b*arcWidth y)
    (by nlinarith [hv.1,hv.2] : 0 ≤ 1 - (a*x+b*y)^2)).mpr
  have hz := hh (arcWidth x) (arcWidth y)
  rw [arc_sq hx,arc_sq hy] at hz
  linarith only [hz,hh x y,hab]

lemma arc_width : Width arcWidth := by
  refine ⟨by unfold arcWidth; fun_prop,arc_concave,?_,by simp [arcWidth],Real.sqrt_nonneg _⟩
  intro x hx y _ hxy
  exact Real.sqrt_le_sqrt (by nlinarith [hx.1])

lemma halfDisk_eq : (fun p => 0 + axes.symm p) '' region arcWidth = halfDisk := by
  have he (x : V 2) : x ∈ halfDisk ↔ axes x ∈ region arcWidth := by
    change (0 ≤ x 0 ∧ ‖x‖ ≤ 1) ↔ (x 0 ∈ Icc (0:ℝ) 1 ∧ |x 1| ≤ Real.sqrt (1-(x 0)^2))
    have hn : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    constructor
    · rintro ⟨h0,h1⟩
      have hp : 0 ≤ 1-(x 0)^2 := by nlinarith [norm_nonneg x,sq_nonneg (x 1)]
      refine ⟨⟨h0,by nlinarith⟩,(Real.le_sqrt (abs_nonneg _) hp).mpr ?_⟩
      rw [sq_abs]
      nlinarith [norm_nonneg x]
    · rintro ⟨⟨h0,h1⟩,hh⟩
      have he' := (Real.le_sqrt (abs_nonneg _) (by nlinarith : 0 ≤ 1-(x 0)^2)).mp hh
      rw [sq_abs] at he'
      exact ⟨h0,by nlinarith⟩
  ext x
  rw [he]
  constructor
  · rintro ⟨p,hp,rfl⟩
    simpa using hp
  · intro hx
    exact ⟨axes x,hx,by simp⟩

/-- The closed unit half-disk in the original Euclidean coordinates. -/
theorem half_disk :
    IsConvexBody halfDisk ∧ Asymmetric halfDisk ∧ ¬ CompletelyMixable 2 (uniformOn halfDisk) ∧
      ∀ n : ℕ, 3 ≤ n →
        ∃ π : Measure (Fin n → V 2), IsProbabilityMeasure π ∧
          (∀ i, π.map (fun x => x i) = uniformOn halfDisk) ∧
          ∀ᵐ x ∂π, ∑ i, x i = n • ∫ y, y ∂uniformOn halfDisk := by
  have hh := monotone_plane arc_width.cont.continuousOn arc_width.conc arc_width.anti
    (by rw [arc_width.start];norm_num) arc_width.finish axes.symm 0
  change IsConvexBody ((fun p => 0 + axes.symm p) '' region arcWidth) ∧
    (∀ n : ℕ, 3 ≤ n → Exact n ((fun p => 0 + axes.symm p) '' region arcWidth)) ∧
    (arcWidth 1 < arcWidth 0 → Asymmetric ((fun p => 0 + axes.symm p) '' region arcWidth) ∧
      ¬ CompletelyMixable 2 (uniformOn ((fun p => 0 + axes.symm p) '' region arcWidth))) at hh
  rw [halfDisk_eq] at hh
  have hn := hh.2.2 (by norm_num [arcWidth])
  exact ⟨hh.1,hn.1,hn.2,hh.2.1⟩

end Wang.Strip
