import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
Adapted from Liuning Peng's homogeneous pyramid proof,
ContactTest, Radial, Converse (2026-12-13 local source).
Only the finite-hull contact equivalence is used. No pyramid hypotheses.
-/
namespace V13
open MeasureTheory
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 3)
def touch (K : Set E) (g x : E) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, y≠x → inner ℝ (x-g) (y-x)<0

theorem affineScore (g x y z : E) {a b : ℝ} (ab : a+b=1) :
    inner ℝ (x-g) (a • y + b • z-x) =
    a*inner ℝ (x-g) (y-x)+b*inner ℝ (x-g) (z-x) := by
  have e : a • y + b • z-x = a • (y-x) + b • (z-x) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,ab,one_smul]
  rw [e,inner_add_right,real_inner_smul_right,real_inner_smul_right]

theorem strictConvexSide (g x : E) :
    Convex ℝ {y : E | y=x ∨ inner ℝ (x-g) (y-x)<0} := by
  intro y hy z hz a b ha hb ab
  rcases ha.eq_or_lt with e | ap
  · rw [← e,zero_add] at ab
    simpa [← e,ab] using hz
  rcases hb.eq_or_lt with e | bp
  · rw [← e,add_zero] at ab
    simpa [← e,ab] using hy
  simp only [Set.mem_ofPred_eq,affineScore g x y z ab]
  rcases hy with rfl|hy <;> rcases hz with h|hz
  · left;rw [h,← add_smul,ab,one_smul]
  · right;simpa using mul_neg_of_pos_of_neg bp hz
  · right;rw [h];simpa using mul_neg_of_pos_of_neg ap hy
  · exact Or.inr (add_neg (mul_neg_of_pos_of_neg ap hy) (mul_neg_of_pos_of_neg bp hz))

/-- A strict contact must be a generator, without an extremality oracle. -/
theorem touchHull (S : Set E) (g x : E) :
    touch (convexHull ℝ S) g x ↔ touch S g x := by
  constructor
  · rintro ⟨hx,h⟩
    have small (y : E) (hy : y ∈ S) := h y (subset_convexHull ℝ S hy)
    refine ⟨?_,small⟩
    by_contra miss
    have sub : S ⊆ {y : E | inner ℝ (x-g) (y-x)<0} := fun y hy =>
      small y hy (fun e => miss (e ▸ hy))
    have c : Convex ℝ {y : E | inner ℝ (x-g) (y-x)<0} := by
      intro y hy z hz a b ha hb ab
      simp only [Set.mem_ofPred_eq,affineScore g x y z ab] at *
      rcases ha.eq_or_lt with e|ap
      · rw [← e,zero_add] at ab
        simpa [← e,ab] using hz
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ap hy)
        (mul_nonpos_of_nonneg_of_nonpos hb hz.le)
    have bad := convexHull_min sub c hx
    simp at bad
  rintro ⟨hx,h⟩
  have sub : S ⊆ {y : E | y=x ∨ inner ℝ (x-g) (y-x)<0} :=
    fun y hy => or_iff_not_imp_left.mpr (h y hy)
  refine ⟨subset_convexHull ℝ S hx,?_⟩
  intro y hy ne
  exact Or.resolve_left (convexHull_min sub (strictConvexSide g x) hy) ne

def unstable (K : Set E) (g x : E) : Prop :=
  x ∈ frontier K ∧ ∃ ε : ℝ, 0<ε ∧
    ∀ y ∈ frontier K, y≠x → dist y x < ε → ‖y-g‖ < ‖x-g‖

theorem touchesBoundary {K : Set E} {g x : E} (h : touch K g x) :
    x ∈ frontier K := by
  refine ⟨subset_closure h.1,?_⟩
  intro inside
  obtain ⟨ε,hε,B⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  obtain ⟨y,ne⟩ := exists_ne (0 : E)
  have n := norm_pos_iff.mpr ne
  let u := (ε/2/‖y‖) • y
  have a : ‖u‖=ε/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ n.ne']
  have b : u≠0 := norm_pos_iff.mp (by rw [a];positivity)
  have c : x+u ∈ K := B (by rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,a];linarith)
  have d : x-u ∈ K := B (by
    rw [Metric.mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,a]
    linarith)
  have m := h.2 _ c (by simpa using b)
  have p := h.2 _ d (by simpa using b)
  rw [add_sub_cancel_left] at m
  rw [sub_right_comm,sub_self,zero_sub,inner_neg_right] at p
  linarith

def margin (g x : E) (c : ℝ) (y : E) :=
  inner ℝ (x-g) (y-x) ≤ -(c*‖y-x‖)

theorem finiteMargin {S : Set E} (fin : S.Finite) (g x : E)
    (strict : ∀ y ∈ S, y≠x → inner ℝ (x-g) (y-x)<0) :
    ∃ c : ℝ, 0<c ∧ ∀ y ∈ S, margin g x c y := by
  induction S,fin using Set.Finite.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert y S _ _ ih =>
    obtain ⟨c,hc,H⟩ := ih fun z hz => strict z (Set.mem_insert_of_mem _ hz)
    by_cases e : y=x
    · subst y
      refine ⟨c,hc,?_⟩
      rintro _ (rfl|h)
      · simp [margin]
      exact H _ h
    have neg := strict y (Set.mem_insert y S) e
    have pos := norm_sub_pos_iff.mpr e
    let d := -inner ℝ (x-g) (y-x)/‖y-x‖
    refine ⟨min c d,lt_min hc (div_pos (neg_pos.mpr neg) pos),?_⟩
    rintro z (rfl|h)
    · have a := (le_div_iff₀ pos).mp (min_le_right c d)
      unfold margin
      linarith only [a]
    exact (H _ h).trans (neg_le_neg (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (norm_nonneg _)))

theorem marginHull (g x : E) {c : ℝ} (hc : 0<c) :
    Convex ℝ {y | margin g x c y} := by
  intro y hy z hz a b ha hb ab
  change margin g x c y at hy
  change margin g x c z at hz
  change margin g x c _
  unfold margin at *
  rw [affineScore g x y z ab]
  have e : a • y + b • z-x = a • (y-x) + b • (z-x) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,ab,one_smul]
  have q := norm_add_le (a • (y-x)) (b • (z-x))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
    abs_of_nonneg hb,← e] at q
  linarith only [mul_le_mul_of_nonneg_left q hc.le,mul_le_mul_of_nonneg_left hy ha,
    mul_le_mul_of_nonneg_left hz hb]

theorem strictMaximum {S : Set E} (fin : S.Finite) {g x : E}
    (h : touch (convexHull ℝ S) g x) : unstable (convexHull ℝ S) g x := by
  obtain ⟨c,hc,m⟩ := finiteMargin fin g x ((touchHull _ _ _).mp h).2
  refine ⟨touchesBoundary h,2*c,by positivity,?_⟩
  intro y hy ne near
  have Y : y ∈ convexHull ℝ S := (fin.isCompact_convexHull ℝ).isClosed.closure_subset hy.1
  have p : margin g x c y := convexHull_min (fun z hz => m z hz) (marginHull g x hc) Y
  have e : ‖y-g‖^2 = ‖x-g‖^2 + 2*inner ℝ (x-g) (y-x)+‖y-x‖^2 := by
    rw [← norm_add_sq_real,show x-g+(y-x)=y-g by abel]
  rw [dist_eq_norm] at near
  unfold margin at p
  have d := mul_lt_mul_of_pos_right near (norm_sub_pos_iff.mpr ne)
  have small : ‖y-g‖^2 < ‖x-g‖^2 := by linarith only [d,p,e]
  exact lt_of_not_ge (fun ge => small.not_ge (pow_le_pow_left₀ (norm_nonneg _) ge 2))

theorem crossing {K : Set E} {a b : E} (cl : IsClosed K) (ha : a ∈ K) (hb : b ∉ K) :
    ∃ y ∈ segment ℝ a b, y ∈ frontier K := by
  by_contra! bad
  have h (y : E) (hy : y ∈ segment ℝ a b) (k : y ∈ K) : y ∈ interior K :=
    by_contra fun e => bad y hy ⟨subset_closure k,e⟩
  have j : segment ℝ a b ⊆ interior K ∪ Kᶜ := by
    intro y hy
    by_cases k : y ∈ K
    · exact Or.inl (h y hy k)
    exact Or.inr k
  obtain ⟨z,_,i,c⟩ := (convex_segment a b).isPreconnected (interior K) Kᶜ
    isOpen_interior cl.isOpen_compl j ⟨a,left_mem_segment _ _ _,h _ (left_mem_segment _ _ _) ha⟩
      ⟨b,right_mem_segment _ _ _,hb⟩
  exact c (interior_subset i)

theorem advance (x u : E) {ε : ℝ} (e : 0<ε) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ x+t • u ∈ Metric.ball x ε := by
  let t := min (1/2 : ℝ) (ε/(‖u‖+1))
  have p : 0<t := lt_min (by norm_num) (by positivity)
  have h : t*(‖u‖+1) ≤ ε := (le_div_iff₀ (by positivity : 0<‖u‖+1)).mp (min_le_right _ _)
  refine ⟨t,p,lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos p]
  linarith

/-- A boundary point immediately leaves a convex set in the radial
direction from any interior centre. -/
theorem beyond {K : Set E} {g x : E} (cv : Convex ℝ K)
    (inside : g ∈ interior K) (hx : x ∈ frontier K) {s : ℝ} (pos : 0<s) :
    x+s • (x-g) ∉ K := by
  intro y
  have f : 0<1+s := by positivity
  have p := cv.combo_interior_self_mem_interior inside y
    (show 0<s/(1+s) by positivity) (show 0≤1/(1+s) by positivity)
    (by rw [← add_div,add_comm s,div_self f.ne'])
  have d : (s/(1+s)) • g + (1/(1+s)) • (x+s • (x-g))=x := by
    rw [smul_add,smul_smul,smul_sub,show (1/(1+s))*s=s/(1+s) by ring]
    rw [← add_sub_assoc,add_comm ((s/(1+s)) • g),sub_add_cancel,← add_smul,← add_div,div_self f.ne',one_smul]
  exact hx.2 (d ▸ p)

theorem necessary {K : Set E} {g x : E} (cv : Convex ℝ K) (cl : IsClosed K)
    (inside : g ∈ interior K) (h : unstable K g x) : touch K g x := by
  obtain ⟨hx,ε,e,H⟩ := h
  have X := cl.closure_subset hx.1
  have non : x≠g := by rintro rfl;exact hx.2 inside
  refine ⟨X,?_⟩
  intro y hy ne
  by_contra! bad
  obtain ⟨t,p,t1,A⟩ := advance x (y-x) e
  obtain ⟨s,q,_,B⟩ := advance x (x-g) e
  have a : x+t • (y-x) ∈ K := by
    apply cv.segment_subset X hy
    rw [segment_eq_image']
    exact ⟨t,⟨p.le,t1.le⟩,rfl⟩
  have b := beyond cv inside hx q
  obtain ⟨z,hz,k⟩ := crossing cl a b
  have near := (convex_ball x ε).segment_subset A B hz
  have u : 0 ≤ inner ℝ (x-g) (x+t • (y-x)-x) := by
    rw [add_sub_cancel_left,real_inner_smul_right];exact mul_nonneg p.le bad
  have v : 0 < inner ℝ (x-g) (x+s • (x-g)-x) := by
    rw [add_sub_cancel_left,real_inner_smul_right]
    exact mul_pos q (real_inner_self_pos.mpr (sub_ne_zero.mpr non))
  obtain ⟨l,r,hl,hr,sum,rfl⟩ := hz
  have sign := affineScore g x (x+t • (y-x)) (x+s • (x-g)) sum
  generalize hz : l • (x+t • (y-x)) + r • (x+s • (x-g)) = z at sign near k
  have zn : z≠x := by
    intro same
    rw [same,sub_self,inner_zero_right] at sign
    rcases hr.eq_or_lt with j|j
    · rw [← j,add_zero] at sum
      have eq : l • (x+t • (y-x)) + r • (x+s • (x-g)) = x := hz.trans same
      rw [sum,one_smul,← j,zero_smul,add_zero,add_eq_left] at eq
      exact (smul_ne_zero p.ne' (sub_ne_zero.mpr ne)) eq
    linarith only [sign,mul_nonneg hl u,mul_pos j v]
  have high : 0 ≤ inner ℝ (x-g) (z-x) := sign.symm ▸
    add_nonneg (mul_nonneg hl u) (mul_nonneg hr v.le)
  have far := pow_le_pow_left₀ (norm_nonneg _) (H z k zn near).le 2
  have D : ‖z-g‖^2 = ‖x-g‖^2 + 2*inner ℝ (x-g) (z-x)+‖z-x‖^2 := by
    rw [← norm_add_sq_real,show x-g+(z-x)=z-g by abel]
  linarith only [D,far,high,sq_pos_of_pos (norm_sub_pos_iff.mpr zn)]

theorem boundaryIff {S : Set E} (fin : S.Finite) {g x : E}
    (inside : g ∈ interior (convexHull ℝ S)) :
    unstable (convexHull ℝ S) g x ↔ touch S g x :=
  ⟨fun h => (touchHull _ _ _).mp (necessary (convex_convexHull _ _)
    (fin.isCompact_convexHull ℝ).isClosed inside h),
    fun h => strictMaximum fin ((touchHull _ _ _).mpr h)⟩

end
end V13
