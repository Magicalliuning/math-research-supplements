import Alternative
open Matrix Set
noncomputable section
namespace V13.Orbit

variable {ι : Type} {v : ι → E} {p : ι → ι} {r : ι}

def testRow (v : ι → E) (p : ι → ι) (i : ι) := evaluate (spoke v i) (v i-v (p i))

def excludes (v : ι → E) (r : ι) (p : ι → ι) :=
  ∃ (s : Finset ι) (q : ι → ℝ), s.card ≤ 6 ∧ (∀ i ∈ s, i ≠ r ∧ 0 ≤ q i) ∧
    0 < ∑ i ∈ s, q i * inner ℝ (spoke v i) (v i-v (p i)) ∧
    ∀ u : E, 0 ≤ ∑ i ∈ s, q i * loss v p u i

theorem rayMetric (u : E) (t : ℝ) (ht : 0 ≤ t) : eye+t • projCoord u ∈ positiveMetrics := by
  refine ⟨1,zero_lt_one,fun x => ?_⟩
  rw [map_add,map_smul,smul_eq_mul,evalProj,eyePair,real_inner_self_eq_norm_sq,one_mul]
  exact le_add_of_nonneg_right (mul_nonneg ht (mul_self_nonneg _))

theorem testToRay {s : Finset ι} {q : ι → ℝ}
    (strict : ∀ z ∈ positiveMetrics, 0 < ∑ i ∈ s, q i * testRow v p i z) :
    ∀ u : E, 0 ≤ ∑ i ∈ s, q i * loss v p u i := by
  intro u
  let c := ∑ i ∈ s, q i * testRow v p i eye
  let b := ∑ i ∈ s, q i * loss v p u i
  have cp : 0 < c := strict eye positiveEye
  by_contra! neg
  have bn : b < 0 := neg
  let t := -c / b
  have tn : 0 ≤ t := div_nonneg_of_nonpos (neg_nonpos.mpr cp.le) bn.le
  have h := strict _ (rayMetric u t tn)
  have eq : (∑ i ∈ s, q i * testRow v p i (eye+t • projCoord u)) = c+t*b := by
    unfold c b
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [testRow,map_add,map_smul,evalProj,loss,smul_eq_mul];ring
  rw [eq,show t*b=-c from div_mul_cancel₀ _ bn.ne,add_neg_cancel] at h
  exact lt_irrefl _ h

theorem rayToTest {s : Finset ι} {q : ι → ℝ}
    (trace : 0 < ∑ i ∈ s, q i * inner ℝ (spoke v i) (v i-v (p i)))
    (ray : ∀ u, 0 ≤ ∑ i ∈ s, q i*loss v p u i) (z : Six) (hz : z ∈ positiveMetrics) :
    0 < ∑ i ∈ s, q i * testRow v p i z := by
  obtain ⟨c,pos,h⟩ := hz
  let a := c/2
  have ap : 0 < a := half_pos pos
  have sn : z-a • eye ∈ positiveMetrics := by
    refine ⟨a,ap,fun x => ?_⟩
    rw [map_sub,map_smul,eyePair,real_inner_self_eq_norm_sq,smul_eq_mul]
    unfold a
    linarith only [h x]
  obtain ⟨L,m⟩ := fullFactor sn
  let A : Sq := Matrix.toEuclideanLin.symm L.toLinearMap
  have act (x) : action A x = L x := by
    unfold action A;rw [LinearEquiv.apply_symm_apply];rfl
  have part (i : ι) : testRow v p i z =
      a*inner ℝ (spoke v i) (v i-v (p i)) + ∑ j, loss v p (rowVec A j) i := by
    unfold loss testRow
    rw [rowExpansion,act,act,m,map_sub,map_smul,smul_eq_mul,eyePair]
    ring
  simp only [part,mul_add,Finset.sum_add_distrib]
  have pos' := mul_pos ap trace
  rw [Finset.mul_sum] at pos'
  simp_rw [mul_left_comm a (q _) _] at pos'
  apply add_pos_of_pos_of_nonneg pos'
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun j _ => ray _

variable [Fintype ι]

theorem realizeMap (h : Shape v) (diff : ∀ i, i ≠ r → p i ≠ i)
    {z : Six} (pos : z ∈ positiveMetrics) (ok : ∀ i, i ≠ r → testRow v p i z ≤ 0) :
    ∃ L : E ≃ₗ[ℝ] E, works (L ∘ v) r p := by
  obtain ⟨L,e⟩ := fullFactor pos
  refine ⟨L,fun i n => ⟨diff i n,(arrow_iff (linearShape h L) _ _).mpr ?_⟩⟩
  change 0 ≤ slack (L ∘ v) p i
  rw [slack,mapSpoke h,Function.comp_apply,Function.comp_apply,← map_sub,
    show v (p i)-v i = -(v i-v (p i)) by abel,map_neg,inner_neg_right,e]
  exact neg_nonneg.mpr (ok i n)

theorem rejectImage (h : Shape v) (bad : excludes v r p)
    (L : E ≃ₗ[ℝ] E) : ¬works (L ∘ v) r p := by
  intro w
  obtain ⟨s,q,_,nn,tr,ray⟩ := bad
  obtain ⟨z,hz,eq⟩ := positiveGram L
  apply (rayToTest tr ray z hz).not_ge
  apply Finset.sum_nonpos
  intro i hi
  obtain ⟨ne,n⟩ := nn i hi
  apply mul_nonpos_of_nonneg_of_nonpos n
  have t : 0 ≤ slack (L ∘ v) p i := (arrow_iff (linearShape h L) _ _).mp (w i ne).2
  rw [slack,mapSpoke h,Function.comp_apply,Function.comp_apply,← map_sub,
    show v (p i)-v i = -(v i-v (p i)) by abel,map_neg,inner_neg_right,← eq] at t
  exact neg_nonneg.mp t

theorem six_iff (h : Shape v) (diff : ∀ i, i ≠ r → p i ≠ i) :
    (∀ L : E ≃ₗ[ℝ] E, ¬works (L ∘ v) r p) ↔ excludes v r p := by
  classical
  refine ⟨fun no => ?_,rejectImage h⟩
  let T := Finset.univ.erase r
  have neq (i) : i ∈ T ↔ i ≠ r := by simp [T]
  have fail : ¬∃ z ∈ positiveMetrics, Halfspace.accepts T (testRow v p) z := by
    rintro ⟨z,hz,ok⟩
    obtain ⟨L,w⟩ := realizeMap h diff hz (fun i n => ok i ((neq i).mpr n))
    exact no L w
  obtain ⟨s,sub,size,q,nn,strict⟩ := eitherMetric fail
  refine ⟨s,q,size,fun i hi => ⟨(neq i).mp (sub hi),nn i hi⟩,?_,testToRay strict⟩
  simpa only [testRow,eyePair] using strict eye positiveEye

end V13.Orbit
