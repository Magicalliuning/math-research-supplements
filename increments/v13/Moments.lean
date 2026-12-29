import SimplexWeights

open Set MeasureTheory
noncomputable section
namespace V13.Partition

variable {ι : Type} [Fintype ι] {v : ι → E} {r : ι}

def trace1 (v : ι → E) (s : Finset ι) (f : E → ℝ) := ∑ i ∈ s, f (v i)
def trace2 (v : ι → E) (s : Finset ι) (f g : E → ℝ) :=
  trace1 v s f * trace1 v s g + ∑ i ∈ s, f (v i) * g (v i)

theorem tetraMean (s : Cells v r) (b : ℝ) (u : E) :
    (∫ x in region v s.val, aff b u x) =
      mass (region v s.val) / 4 * trace1 v s.val (aff b u) := by
  let K := region v s.val
  let w (i : ι) (x : E) := aff b u (v i)*Weight.space K (v i) x
  have eq (x) (hx : x ∈ K) : aff b u x = ∑ i ∈ s.val, w i x := expand s hx b u
  have body := cellBody s
  have hi (i) (_ : i ∈ s.val) : IntegrableOn (w i) K volume :=
    (Weight.spaceInt body _).const_mul _
  rw [setIntegral_congr_fun body.compact.measurableSet eq,integral_finsetSum s.val hi]
  unfold trace1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i p => ?_
  unfold w
  rw [integral_const_mul,Weight.averageSpace body (vertex_mem p)]
  exact mul_comm _ _

theorem fourCenter (s : Cells v r) (b : ℝ) (u : E) :
    4 * aff b u (centroid (region v s.val)) = trace1 v s.val (aff b u) := by
  have h := tetraMean s b u
  have body := cellBody s
  rw [affMean body] at h
  apply (mul_left_cancel₀ body.pos.ne')
  linarith only [h]

theorem tetraProduct (s : Cells v r) (b c : ℝ) (u z : E) :
    (∫ x in region v s.val, aff b u x * aff c z x) =
      mass (region v s.val)/20 * trace2 v s.val (aff b u) (aff c z) := by
  let K := region v s.val
  let w (i : ι) (x : E) := aff b u (v i) * (Weight.space K (v i) x * aff c z x)
  have eq (x) (hx : x ∈ K) : aff b u x * aff c z x = ∑ i ∈ s.val, w i x := by
    rw [expand s hx b u,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
  have body := cellBody s
  have hi (i) (_ : i ∈ s.val) : IntegrableOn (w i) K volume :=
    (Weight.weightInt body _ _ _).const_mul _
  rw [setIntegral_congr_fun body.compact.measurableSet eq,integral_finsetSum s.val hi]
  unfold trace2
  conv_rhs => rw [trace1,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i p => ?_
  unfold w K
  rw [integral_const_mul,Weight.weighted body (vertex_mem p),fourCenter]
  ring

def fraction (v : ι → E) (s : Finset ι) : ℝ := mass (region v s) / mass (hull v)

theorem firstMoment (h : Body (hull v)) (r : ι) (b : ℝ) (u : E) :
    (∑' s : Cells v r, fraction v s.val * trace1 v s.val (aff b u)) =
      4 * aff b u (centroid (hull v)) := by
  classical
  let : Fintype (Cells v r) := Fintype.ofFinite _
  have q := integralSplit h r _ (affInt h.compact b u)
  rw [affMean h,tsum_fintype] at q
  rw [tsum_fintype]
  apply (mul_left_cancel₀ h.pos.ne')
  rw [mul_left_comm _ 4,q,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [tetraMean, fraction,← mul_assoc,mul_div_cancel₀ _ h.pos.ne'];ring

theorem secondMoment (h : Body (hull v)) (r : ι) (b c : ℝ) (u z : E) :
    (∑' s : Cells v r, fraction v s.val * trace2 v s.val (aff b u) (aff c z)) =
      20 / mass (hull v) * ∫ x in hull v, aff b u x * aff c z x := by
  classical
  let : Fintype (Cells v r) := Fintype.ofFinite _
  have hi : IntegrableOn (fun x => aff b u x * aff c z x) (hull v) volume :=
    ((Cut.cAff b u).mul (Cut.cAff c z)).continuousOn.integrableOn_compact h.compact
  rw [integralSplit h r _ hi,tsum_fintype,tsum_fintype,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [tetraProduct,fraction]; ring

theorem fractionSum (h : Body (hull v)) (r : ι) :
    (∑' s : Cells v r, fraction v s.val) = 1 := by
  classical
  let : Fintype (Cells v r) := Fintype.ofFinite _
  have q := massSplit h r
  rw [tsum_fintype] at q
  unfold fraction
  rw [tsum_fintype,← Finset.sum_div,← q,div_self h.pos.ne']

theorem sameMixedMoment (h : Body (hull v)) (r p : ι) (u z : E) :
    (∑' s : Cells v r, fraction v s.val * trace2 v s.val
      (aff (-inner ℝ u (centroid (hull v))) u) (aff (-inner ℝ z (centroid (hull v))) z)) =
    ∑' s : Cells v p, fraction v s.val * trace2 v s.val
      (aff (-inner ℝ u (centroid (hull v))) u) (aff (-inner ℝ z (centroid (hull v))) z) := by
  rw [secondMoment h,secondMoment h]

end V13.Partition
