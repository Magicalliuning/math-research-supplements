import Moment
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Extreme

open MeasureTheory Set Metric Filter
noncomputable section
namespace V13

theorem Body.inside {K : Set E} (h : Body K) : centroid K ∈ interior K := by
  obtain ⟨x,hx⟩ := h.full
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx)
  let : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr h.compact.measure_ne_top
  have nz : (volume.restrict K) (closedBall x r) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_closedBall,
      inter_eq_self_of_subset_left (sub.trans interior_subset)]
    exact (Metric.measure_closedBall_pos volume x hr).ne'
  have int : Integrable (fun y : E => y) (volume.restrict K) :=
    continuous_id.continuousOn.integrableOn_compact h.compact
  have small := (convex_closedBall x r).set_average_mem isClosed_closedBall nz
    (measure_ne_top _ _) (ae_restrict_mem measurableSet_closedBall) int.integrableOn
  have a := h.convex.average_mem_interior_of_set nz
    (ae_restrict_mem h.compact.measurableSet) int (sub small)
  rw [setAverage_eq] at a
  exact a

def hull {ι : Type} (v : ι → E) := convexHull ℝ (range v)

structure Shape {ι : Type} (v : ι → E) : Prop where
  inj : Function.Injective v
  exactVertices : (hull v).extremePoints ℝ = range v
  full : (interior (hull v)).Nonempty

variable {ι : Type} {v : ι → E}

theorem Shape.body [Finite ι] (h : Shape v) : Body (hull v) :=
  ⟨(finite_range v).isCompact_convexHull ℝ,convex_convexHull _ _,h.full⟩

def blocked (g x y : E) := 0 ≤ inner ℝ (x-g) (y-x)

theorem rise {g x y : E} (ne : y ≠ x) (e : blocked g x y) : ‖x-g‖^2 < ‖y-g‖^2 := by
  have d : ‖y-g‖^2 = ‖x-g‖^2 + 2 * inner ℝ (x-g) (y-x) + ‖y-x‖^2 := by
    rw [← norm_add_sq_real,show x-g+(y-x)=y-g by abel]
  unfold blocked at e
  linarith [sq_pos_of_pos (norm_sub_pos_iff.mpr ne)]

def arrow (v : ι → E) (i j : ι) : Prop :=
  ∀ b : ℝ, (∀ k, 0 ≤ aff b (v j-v i) (v k)) →
    budget (hull v) b (v j-v i) (aff b (v j-v i) (v i))

theorem affHull {b : ℝ} {u : E} (ok : ∀ i, 0 ≤ aff b u (v i)) :
    ∀ x ∈ hull v, 0 ≤ aff b u x := by
  have c : Convex ℝ {x | 0 ≤ aff b u x} := by
    intro x hx y hy t s ht hs e
    change 0 ≤ aff b u x at hx
    change 0 ≤ aff b u y at hy
    change 0 ≤ aff b u _
    have id : aff b u (t • x + s • y) = t * aff b u x + s * aff b u y := by
      simp only [aff,inner_add_right,real_inner_smul_right]
      linarith only [congrArg (fun a : ℝ => a*b) e]
    rw [id]; exact add_nonneg (mul_nonneg ht hx) (mul_nonneg hs hy)
  exact fun _ h => convexHull_min (by rintro _ ⟨i,rfl⟩; exact ok i) c h

theorem affBlock {g x y : E} (b : ℝ) :
    aff b (y-x) g ≤ aff b (y-x) x ↔ blocked g x y := by
  unfold aff blocked
  rw [real_inner_comm (y-x) (x-g),inner_sub_right]
  constructor <;> intro h <;> linarith

theorem arrow_iff [Finite ι] (h : Shape v) (i j : ι) :
    arrow v i j ↔ blocked (centroid (hull v)) (v i) (v j) := by
  constructor
  · intro a
    obtain ⟨C,hc⟩ := h.body.compact.exists_bound_of_continuousOn
      (f := fun x => inner ℝ (v j-v i) x) (continuous_const.inner continuous_id).continuousOn
    apply (affBlock C).mp
    refine mean_of_budget h.body (a C ?_)
    intro k
    have d := hc (v k) (subset_convexHull ℝ _ (mem_range_self k))
    rw [Real.norm_eq_abs] at d
    unfold aff; linarith [(abs_le.mp d).1]
  · intro e b hb
    exact budget_of_mean h.body (affHull hb) ((affBlock b).mpr e)

def monoAt (K : Set E) (r : E) :=
  ∀ x, unstable K (centroid K) x ↔ x = r

/-- The parent map is deliberately unrestricted except off the root.
Growth of the radius excludes every non-root cycle. -/
def works (v : ι → E) (r : ι) (p : ι → ι) :=
  ∀ i, i ≠ r → p i ≠ i ∧ arrow v i (p i)

theorem mono_of_works [Fintype ι] (h : Shape v) {r : ι} {p : ι → ι}
    (w : works v r p) : monoAt (hull v) (v r) := by
  classical
  let g := centroid (hull v)
  obtain ⟨m,_,mx⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i-g‖^2)
    ⟨r,Finset.mem_univ r⟩
  have top : m = r := by
    by_contra ne
    obtain ⟨d,a⟩ := w m ne
    exact (rise (h.inj.ne d) ((arrow_iff h _ _).mp a)).not_ge
      (mx (p m) (Finset.mem_univ _))
  subst m
  intro x
  rw [show unstable (hull v) (centroid (hull v)) x ↔ touch (range v) g x from
    boundaryIff (finite_range v) h.body.inside]
  constructor
  · rintro ⟨⟨i,rfl⟩,strict⟩
    by_contra ne
    obtain ⟨d,a⟩ := w i (fun e => ne (congrArg v e))
    exact (strict _ (mem_range_self (p i)) (h.inj.ne d)).not_ge ((arrow_iff h _ _).mp a)
  · rintro rfl
    refine ⟨mem_range_self r,?_⟩
    rintro _ ⟨i,rfl⟩ ne
    exact lt_of_not_ge fun b => (rise ne b).not_ge (mx i (Finset.mem_univ _))

theorem works_of_mono [Fintype ι] (h : Shape v) {r : ι}
    (m : monoAt (hull v) (v r)) : ∃ p, works v r p := by
  classical
  have chooseP (i : ι) : ∃ j, i ≠ r → j ≠ i ∧ arrow v i j := by
    by_cases hi : i = r
    · exact ⟨i,fun ne => (ne hi).elim⟩
    have fail : ¬ touch (range v) (centroid (hull v)) (v i) := by
      intro c
      exact h.inj.ne hi ((m (v i)).mp ((boundaryIff (finite_range v) h.body.inside).mpr c))
    have nt := mt (fun d => And.intro (mem_range_self i) d :
      (∀ y ∈ range v, y ≠ v i → inner ℝ (v i-centroid (hull v)) (y-v i) < 0) →
        touch (range v) (centroid (hull v)) (v i)) fail
    push Not at nt
    obtain ⟨_,⟨j,rfl⟩,ne,hj⟩ := nt
    exact ⟨j,fun _ => ⟨fun e => ne (congrArg v e), (arrow_iff h i j).mpr hj⟩⟩
  choose p hp using chooseP
  exact ⟨p,hp⟩

end V13
