import Moments

open Set MeasureTheory
noncomputable section
namespace V13.Partition

variable {ι : Type} [Fintype ι] {v : ι → E}

def centerLabel (v : ι → E) := fun i => v i - centroid (hull v)
def total (X : ι → E) (s : Finset ι) := ∑ i ∈ s, X i
def radial (X : ι → E) (s : Finset ι) :=
  ‖total X s‖^2 + ∑ i ∈ s, ‖X i‖^2

def field (o u : E) := aff (-inner ℝ u o) u

omit [Fintype ι] in
theorem traceField (v : ι → E) (u : E) (s : Finset ι) :
    trace1 v s (field (centroid (hull v)) u) = inner ℝ u (total (centerLabel v) s) := by
  simp only [trace1,field,aff,total,centerLabel,inner_sum,inner_sub_right]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

def energy (v : ι → E) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let f (j) := field (centroid (hull v)) (e j)
  ∑ j : Fin 3, 20 / mass (hull v) * ∫ x in hull v, f j x * f j x

theorem sumField (h : Body (hull v)) (r : ι) (u : E) :
    (∑' s : Cells v r, fraction v s.val * inner ℝ u (total (centerLabel v) s.val)) = 0 := by
  have eq := firstMoment h r (-inner ℝ u (centroid (hull v))) u
  simp_rw [← traceField]
  simpa only [field,aff,neg_add_cancel,mul_zero] using eq

omit [Fintype ι] in
theorem radialEq (v : ι → E) (s : Finset ι) :
    radial (centerLabel v) s =
      ∑ j : Fin 3, trace2 v s (field (centroid (hull v)) (EuclideanSpace.basisFun (Fin 3) ℝ j))
        (field (centroid (hull v)) (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let f (j) := field (centroid (hull v)) (e j)
  have eq (j : Fin 3) (i : ι) : f j (v i) = inner ℝ (e j) (centerLabel v i) := by
    simp only [f,field,aff,centerLabel,inner_sub_right];ring
  change radial _ _ = ∑ j, trace2 v s (f j) (f j)
  have e1 (j) : trace1 v s (f j) = inner ℝ (e j) (total (centerLabel v) s) :=
    traceField _ _ _
  simp only [trace2,e1,eq,← sq,Finset.sum_add_distrib]
  rw [e.sum_sq_inner_right,Finset.sum_comm]
  unfold radial
  simp only [e.sum_sq_inner_right]

theorem sumRadial (h : Body (hull v)) (r : ι) :
    (∑' s : Cells v r, fraction v s.val * radial (centerLabel v) s.val) = energy v := by
  classical
  let : Fintype (Cells v r) := Fintype.ofFinite _
  rw [tsum_fintype]
  simp only [radialEq,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold energy
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact (tsum_fintype _).symm.trans (secondMoment h r _ _ _ _)

def expr (X : ι → E) (d : E) (t : ℝ) (s : Finset ι) :=
  2*inner ℝ d (total X s) + 2*t*radial X s

theorem exprMean (h : Body (hull v)) (r : ι) (d : E) (t : ℝ) :
    (∑' s : Cells v r, fraction v s.val * expr (centerLabel v) d t s.val) = 2*t*energy v := by
  classical
  let : Fintype (Cells v r) := Fintype.ofFinite _
  have e := sumField h r d
  have f := sumRadial h r
  rw [tsum_fintype] at e f ⊢
  rw [← f,← zero_add (2*t*_ : ℝ)]
  conv_rhs => lhs; rw [← mul_zero (2:ℝ),← e]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by unfold expr;ring)

theorem fanBound (h : Body (hull v)) (r : ι) (d : E) (t A : ℝ)
    (test : ∀ s : Finset ι, s.card = 4 → r ∈ s → A ≤ expr (centerLabel v) d t s) :
    A ≤ 2*t*energy v := by
  classical
  let : Fintype (Cells v r) := Fintype.ofFinite _
  have m := fractionSum h r
  rw [← exprMean h r d,tsum_fintype]
  rw [tsum_fintype] at m
  calc
    A = ∑ s : Cells v r, fraction v s.val * A := by rw [← Finset.sum_mul,m,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (test s.val s.property.2.2 s.property.1)
        (div_nonneg (cellBody s).pos.le h.pos.le)

theorem twoFans (h : Body (hull v)) (r p : ι) (d e : E) (t A B : ℝ)
    (fst : ∀ s : Finset ι, s.card = 4 → r ∈ s → A ≤ expr (centerLabel v) d t s)
    (snd : ∀ s : Finset ι, s.card = 4 → p ∈ s → B ≤ expr (centerLabel v) e (-t) s) :
    A+B ≤ 0 := by
  linarith only [fanBound h r d t A fst,fanBound h p e (-t) B snd]

end V13.Partition
