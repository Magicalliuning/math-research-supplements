import FanAdjustment
import Mathlib.Analysis.InnerProductSpace.Adjoint

open MeasureTheory
noncomputable section
namespace V13.Partition

variable {ι J A : Type} [Fintype ι] [Fintype J] [Fintype A] {v : ι → E}

def projEnergy (v : ι → E) (L : E →ₗ[ℝ] E) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let f (j) := field (centroid (hull v)) (LinearMap.adjoint L (e j))
  ∑ j : Fin 3, 20 / mass (hull v) * ∫ x in hull v, f j x * f j x

omit [Fintype ι] in
theorem projectRadial (v : ι → E) (L : E →ₗ[ℝ] E) (s : Finset ι) :
    radial (L ∘ centerLabel v) s =
      ∑ j : Fin 3, trace2 v s
        (field (centroid (hull v)) (LinearMap.adjoint L (EuclideanSpace.basisFun (Fin 3) ℝ j)))
        (field (centroid (hull v)) (LinearMap.adjoint L (EuclideanSpace.basisFun (Fin 3) ℝ j))) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let f (j) := field (centroid (hull v)) (LinearMap.adjoint L (e j))
  have eq (j : Fin 3) (i : ι) : f j (v i) = inner ℝ (e j) (L (centerLabel v i)) := by
    rw [← LinearMap.adjoint_inner_left]
    simp only [f,field,aff,centerLabel,inner_sub_right];ring
  change radial _ _ = ∑ j, trace2 v s (f j) (f j)
  have e1 (j) : trace1 v s (f j) = inner ℝ (e j) (total (L ∘ centerLabel v) s) := by
    rw [show trace1 v s (f j) =
        inner ℝ (LinearMap.adjoint L (e j)) (total (centerLabel v) s) from traceField _ _ _,
      LinearMap.adjoint_inner_left]
    simp only [total,map_sum,Function.comp_apply]
  simp only [trace2,e1,eq,← sq,Finset.sum_add_distrib]
  rw [e.sum_sq_inner_right,Finset.sum_comm]
  unfold radial
  simp only [e.sum_sq_inner_right,Function.comp_apply]

theorem projectMean (h : Body (hull v)) (r : ι) (L : E →ₗ[ℝ] E) (d : E) (t : ℝ) :
    (∑' s : Cells v r, fraction v s.val * expr (L ∘ centerLabel v) d t s.val) =
      2*t*projEnergy v L := by
  classical
  let : Fintype (Cells v r) := Fintype.ofFinite _
  have lin : (∑ s : Cells v r, fraction v s.val * inner ℝ d (total (L ∘ centerLabel v) s.val)) = 0 := by
    have eq := sumField h r (LinearMap.adjoint L d)
    simpa only [tsum_fintype,LinearMap.adjoint_inner_left,total,map_sum,Function.comp_apply] using eq
  have rad : (∑ s : Cells v r, fraction v s.val * radial (L ∘ centerLabel v) s.val) =
      projEnergy v L := by
    simp only [projectRadial,Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold projEnergy
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact (tsum_fintype _).symm.trans (secondMoment h r _ _ _ _)
  rw [tsum_fintype,← rad,← zero_add (2*t*_ : ℝ)]
  conv_rhs => lhs; rw [← mul_zero (2:ℝ),← lin]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by unfold expr;ring)

def combined (X : ι → E) (L : J → E →ₗ[ℝ] E) (d : J → E) (t : J → ℝ)
    (s : Finset ι) : ℝ :=
  ∑ j, expr (L j ∘ X) (d j) (t j) s

theorem combinedMean (h : Body (hull v)) (r : ι) (L : J → E →ₗ[ℝ] E)
    (d : J → E) (t : J → ℝ) :
    (∑' s : Cells v r, fraction v s.val * combined (centerLabel v) L d t s.val) =
      ∑ j, 2 * t j * projEnergy v (L j) := by
  classical
  let : Fintype (Cells v r) := Fintype.ofFinite _
  rw [tsum_fintype]
  simp only [combined,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    (tsum_fintype _).symm.trans (projectMean h r (L j) (d j) (t j))

theorem boundMany (h : Body (hull v)) (r : ι) (L : J → E →ₗ[ℝ] E)
    (d : J → E) (t : J → ℝ) (c : ℝ)
    (test : ∀ s : Finset ι, s.card = 4 → r ∈ s → c <
      combined (centerLabel v) L d t s) :
    c < ∑ j, 2 * t j * projEnergy v (L j) := by
  classical
  let : Fintype (Cells v r) := Fintype.ofFinite _
  have m := fractionSum h r
  rw [← combinedMean h r L d t,tsum_fintype]
  rw [tsum_fintype] at m
  have ne : (Finset.univ : Finset (Cells v r)).Nonempty := by
    by_contra! emp
    rw [emp,Finset.sum_empty] at m
    exact zero_ne_one m
  calc
    c = ∑ s : Cells v r, fraction v s.val * c := by rw [← Finset.sum_mul,m,one_mul]
    _ < _ := Finset.sum_lt_sum_of_nonempty ne fun s _ =>
      mul_lt_mul_of_pos_left (test s.val s.property.2.2 s.property.1)
        (div_pos (cellBody s).pos h.pos)

/-- One family of projections, any nonempty list of apices, and a
separate cancelling scalar for each projection. Individual projected
steps do not need to satisfy any blocking inequalities. -/
theorem multiple [Nonempty A] (h : Body (hull v)) (r : A → ι) (L : J → E →ₗ[ℝ] E)
    (d : A → J → E) (t : A → J → ℝ) (c : A → ℝ)
    (cancel : ∀ j, ∑ a, t a j = 0)
    (test : ∀ a, ∀ s : Finset ι, s.card = 4 → r a ∈ s →
      c a < combined (centerLabel v) L (d a) (t a) s) : ∑ a, c a < 0 := by
  have le := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty
    (fun a _ => boundMany h (r a) L (d a) (t a) (c a) (test a))
  rw [Finset.sum_comm] at le
  simpa only [← Finset.sum_mul,← Finset.mul_sum,cancel,mul_zero,zero_mul,Finset.sum_const_zero]
    using le

end V13.Partition
