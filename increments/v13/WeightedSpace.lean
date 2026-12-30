import ThreeLowest

open Set MeasureTheory Filter
noncomputable section
namespace V13.Weight
variable {K : Set E} {a : E} {u : E} {b : ℝ}

theorem intPoly (r s : ℝ) :
    (∫ t in Ioc (0:ℝ) 1, t^3 * ((1-t)*r+t*s)) = (r+4*s)/20 := by
  have eq (t : ℝ) : t^3 * ((1-t)*r+t*s) = t^3 * r + t^4 * (s-r) := by ring
  have h1 : IntegrableOn (fun t : ℝ => t^3 * r) (Ioc 0 1) volume :=
    (show Continuous (fun t : ℝ => t^3 * r) by fun_prop).continuousOn.integrableOn_compact
      (isCompact_Icc (a := 0) (b := 1)) |>.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun t : ℝ => t^4 * (s-r)) (Ioc 0 1) volume :=
    (show Continuous (fun t : ℝ => t^4 * (s-r)) by fun_prop).continuousOn.integrableOn_compact
      (isCompact_Icc (a := 0) (b := 1)) |>.mono_set Ioc_subset_Icc_self
  simp_rw [eq]
  rw [integral_add h1 h2,integral_mul_const,integral_mul_const,
    ← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one,
    integral_pow,integral_pow]
  norm_num;ring

theorem jointTest (h : Body K) (a u : E) (b : ℝ) :
    Integrable (Function.uncurry (fun y t => test K a y t * aff b u y))
      ((volume.restrict K).prod (volume.restrict (Icc (0:ℝ) 1))) := by
  let f (z : E × ℝ) := aff b u z.1
  have fi : Integrable f ((volume.restrict K).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact ((Cut.cAff b u).comp continuous_fst).continuousOn.integrableOn_compact
      (h.compact.prod isCompact_Icc)
  have eq : Function.uncurry (fun y t => test K a y t * aff b u y) =
      (graph K a).indicator f := by
    funext z
    by_cases p : z ∈ graph K a
    · simp [Function.uncurry,test,Set.indicator,p,f]
    · simp [Function.uncurry,test,Set.indicator,p]
  rw [eq]; exact fi.indicator (graphCompact h a).measurableSet

theorem weightInt (h : Body K) (a u : E) (b : ℝ) :
    IntegrableOn (fun y => space K a y * aff b u y) K volume := by
  have w := (jointTest h a u b).integral_prod_left
  simpa only [Function.uncurry_apply_pair,integral_mul_const,space,IntegrableOn] using w

theorem weighted (h : Body K) (ha : a ∈ K) (u : E) (b : ℝ) :
    (∫ y in K, space K a y * aff b u y) = mass K/20 *
      (aff b u a + 4 * aff b u (centroid K)) := by
  have eq : (fun y => space K a y * aff b u y) =
      (fun y => ∫ t in Icc (0:ℝ) 1, test K a y t * aff b u y) := by
    ext y
    rw [integral_mul_const,space]
  rw [eq,integral_integral_swap (jointTest h a u b),integral_Icc_eq_integral_Ioc]
  have step (t) (ht : t ∈ Ioc (0:ℝ) 1) :
      (∫ y in K, test K a y t * aff b u y) =
        mass K * (t^3 * ((1-t)*aff b u a+t*aff b u (centroid K))) := by
    have sub : tile K (a,t) ⊆ K := by
      rintro _ ⟨z,hz,rfl⟩
      exact h.convex ha hz (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel _ _)
    have eqT : (fun y => test K a y t * aff b u y) =
        (tile K (a,t)).indicator (aff b u) := by
      ext y
      change (sectionAt K a y).indicator (fun _ => (1:ℝ)) t * aff b u y = _
      by_cases yes : y ∈ tile K (a,t)
      · rw [indicator_of_mem (member.mpr ⟨⟨ht.1.le,ht.2⟩,yes⟩),indicator_of_mem yes,one_mul]
      · rw [indicator_of_notMem (show t ∉ sectionAt K a y from fun z => yes (member.mp z).2),
          indicator_of_notMem yes,zero_mul]
    rw [eqT,setIntegral_indicator (tileCompact h _).measurableSet,inter_eq_self_of_subset_right sub]
    exact pieceMean h _ ht.1 _ _
  rw [setIntegral_congr_fun measurableSet_Ioc step,integral_const_mul,intPoly]
  ring

end V13.Weight
