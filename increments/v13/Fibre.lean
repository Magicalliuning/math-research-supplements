import Second
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set MeasureTheory Filter
noncomputable section
namespace V13.Weight

/-- The parameters t for which a point is in the ratio-t copy. -/
def graph (K : Set E) (a : E) : Set (E × ℝ) :=
  (fun p : E × ℝ => (H (a,p.2) p.1,p.2)) '' (K ×ˢ Icc (0:ℝ) 1)

def sectionAt (K : Set E) (a y : E) : Set ℝ := (fun t => (y,t)) ⁻¹' graph K a

def test (K : Set E) (a y : E) (t : ℝ) : ℝ :=
  (graph K a).indicator (fun _ => 1) (y,t)

def space (K : Set E) (a y : E) : ℝ := ∫ t in Icc (0:ℝ) 1, test K a y t

variable {K : Set E} {a y : E} {t : ℝ}

theorem graphCompact (h : Body K) (a : E) : IsCompact (graph K a) := by
  apply (h.compact.prod isCompact_Icc).image
  unfold H
  fun_prop

theorem member : t ∈ sectionAt K a y ↔ t ∈ Icc (0:ℝ) 1 ∧ y ∈ tile K (a,t) := by
  constructor
  · rintro ⟨⟨x,s⟩,⟨xk,hs⟩,eq⟩
    obtain ⟨e,rfl⟩ := Prod.mk.inj eq
    exact ⟨hs,x,xk,e⟩
  · rintro ⟨ht,x,hx,eq⟩
    exact ⟨(x,t),⟨hx,ht⟩,Prod.ext eq rfl⟩

theorem testInt (h : Body K) (a : E) :
    Integrable (Function.uncurry (test K a))
      ((volume.restrict K).prod (volume.restrict (Icc (0:ℝ) 1))) := by
  let : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr h.compact.measure_ne_top
  exact (integrable_const (1:ℝ)).indicator (graphCompact h a).measurableSet

theorem spaceInt (h : Body K) (a : E) : IntegrableOn (space K a) K volume :=
  (testInt h a).integral_prod_left

theorem spaceEq (h : Body K) (a y : E) :
    space K a y = volume.real (sectionAt K a y) := by
  have ms : MeasurableSet (sectionAt K a y) := (graphCompact h a).measurableSet.preimage
    (measurable_const.prodMk measurable_id)
  have sub : sectionAt K a y ⊆ Icc (0:ℝ) 1 := fun _ ht => (member.mp ht).1
  have eq : test K a y = (sectionAt K a y).indicator (fun _ => (1:ℝ)) := by
    ext t
    simp [test,sectionAt,Set.indicator,mem_preimage]
    all_goals rfl
  rw [space,eq,setIntegral_indicator ms,inter_eq_self_of_subset_right sub,
    setIntegral_const,smul_eq_mul,mul_one]

theorem averageSpace (h : Body K) (ha : a ∈ K) :
    (∫ y in K, space K a y) = mass K/4 := by
  unfold space
  rw [integral_integral_swap (testInt h a),integral_Icc_eq_integral_Ioc]
  have eq : (∫ t in Ioc (0:ℝ) 1, ∫ y in K, test K a y t) =
      ∫ t in Ioc (0:ℝ) 1, t^3 * mass K := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have sub : tile K (a,t) ⊆ K := by
      rintro _ ⟨z,hz,rfl⟩
      exact h.convex ha hz (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel _ _)
    have ident : (fun y => test K a y t) = (tile K (a,t)).indicator (fun _ => (1:ℝ)) := by
      ext y
      change (sectionAt K a y).indicator (fun _ => (1:ℝ)) t = _
      by_cases yes : y ∈ tile K (a,t)
      · rw [indicator_of_mem (member.mpr ⟨⟨ht.1.le,ht.2⟩,yes⟩),indicator_of_mem yes]
      · rw [indicator_of_notMem (show t ∉ sectionAt K a y from fun z => yes (member.mp z).2),indicator_of_notMem yes]
    rw [ident,setIntegral_indicator (tileCompact h _).measurableSet,
      inter_eq_self_of_subset_right sub,setIntegral_const,smul_eq_mul,mul_one]
    exact tileMass _ _ ht.1
  rw [eq,integral_mul_const,← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  norm_num;ring

end V13.Weight
