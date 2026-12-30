import LexTetra

/-!
Explicit first moment and volume from the finite exchange tests.
Signs and ties are decided on the original labels before summation.
-/
open Set MeasureTheory V13.Tet
open scoped Classical
noncomputable section
namespace V13.Partition
variable {ι : Type} [LinearOrder ι] [Fintype ι] {v : ι → E} {r : ι}

theorem sortedCover (h : Body (hull v)) (o : v r=0) :
    (⋃ t : Sel v r, region v t.val.val) = hull v := by
  let A := ⋃ t : Sel v r, region v t.val.val
  have cl : IsClosed A :=
    (isCompact_iUnion (fun t : Sel v r => regionCompact v t.val.val)).isClosed
  have sub : interior (hull v) \ A ⊆ thin v := by
    rintro x ⟨hx,out⟩
    obtain ⟨w,p,b⟩ := bestExists (v:=v) (x:=x) (interior_subset hx)
      (r::Finset.univ.sort (· ≤ ·))
    have mem : x ∈ region v (keys w) := memRegion.mpr ⟨w,p,selected p⟩
    have a : active v (r::Finset.univ.sort (· ≤ ·)) (keys w) := ⟨x,w,p,b,rfl⟩
    have non : ¬(interior (region v (keys w))).Nonempty := by
      intro full
      let S : BaseFour r := ⟨keys w,(keys_iff _).mpr (apexPositive hx p b),
        (spanFull (independent (by simp) a)).mp full⟩
      let t : Sel v r := ⟨S,(select_iff S o).mpr a⟩
      exact out (mem_iUnion.mpr ⟨t,mem⟩)
    exact mem_iUnion.mpr ⟨(⟨keys w,non⟩ : Flat v),mem⟩
  have all : interior (hull v) ⊆ A := by
    intro x hx
    by_contra out
    have pos := (isOpen_interior.sdiff cl).measure_pos volume
      (show (interior (hull v) \ A).Nonempty from ⟨x,hx,out⟩)
    exact pos.ne' (measure_mono_null sub (thinNull v))
  refine Subset.antisymm (iUnion_subset fun t : Sel v r => regionSub v t.val.val) ?_
  have z := closure_minimal all cl
  rw [h.convex.closure_interior_eq_closure_of_nonempty_interior h.full,
    h.compact.isClosed.closure_eq] at z
  exact z

theorem sortedSplit {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Body (hull v)) (o : v r=0) (f : E → F) (hf : IntegrableOn f (hull v) volume) :
    (∫ x in hull v, f x) = ∑ t : Sel v r, ∫ x in region v t.val.val, f x := by
  have sep : Pairwise (Function.onFun (AEDisjoint volume)
      (fun t : Sel v r => region v t.val.val)) := by
    intro s t ne
    have hs := (select_iff s.val o).mp s.property
    have ht := (select_iff t.val o).mp t.property
    exact separate (by simp) hs ht s.val.property.2 t.val.property.2
      (fun e => ne (Subtype.ext (Subtype.ext e)))
  rw [← sortedCover h o] at hf ⊢
  rw [integral_iUnion_ae (s:=fun t : Sel v r => region v t.val.val)
    (fun t => (regionCompact v _).measurableSet.nullMeasurableSet) sep hf,tsum_fintype]

def sumWeights (v : ι → E) (r : ι) : ℝ :=
  ∑ t : Sel v r, |signedWeight v t.val|

def sumWeightedCorners (v : ι → E) (r : ι) : E :=
  ∑ t : Sel v r, |signedWeight v t.val| • cornerSum v t.val

def detCenter (v : ι → E) (r : ι) : E :=
  (4*sumWeights v r)⁻¹ • sumWeightedCorners v r

theorem totalWeight (h : Body (hull v)) (o : v r=0) :
    mass (hull v) = sumWeights v r * mass ref := by
  have hi : IntegrableOn (fun _ : E => (1:ℝ)) (hull v) volume :=
    continuous_const.continuousOn.integrableOn_compact h.compact
  have eq : mass (hull v) = ∑ t : Sel v r, mass (region v t.val.val) := by
    simpa only [mass,setIntegral_const,smul_eq_mul,mul_one] using sortedSplit h o _ hi
  rw [eq]
  unfold sumWeights
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [legCell t.val o,massByDelta]
  rfl

theorem sumWeightPositive (h : Body (hull v)) (o : v r=0) : 0 < sumWeights v r := by
  have pos := h.pos
  rw [totalWeight h o] at pos
  exact pos_of_mul_pos_left pos refPos.le

theorem totalMoment (h : Body (hull v)) (o : v r=0) :
    (∫ x in hull v, x) = (mass ref/4) • sumWeightedCorners v r := by
  have ii : IntegrableOn (fun x : E => x) (hull v) volume :=
    continuous_id.continuousOn.integrableOn_compact h.compact
  rw [sortedSplit h o _ ii]
  unfold sumWeightedCorners
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [legCell t.val o]
  exact momentByDelta _ _ _ t.property.1

theorem detCenter_eq (h : Body (hull v)) (o : v r=0) : detCenter v r = centroid (hull v) := by
  have s := sumWeightPositive h o
  have p := refPos
  rw [centroid,totalWeight h o,totalMoment h o,smul_smul,detCenter]
  congr 1
  field_simp

end V13.Partition
#print V13.Partition.selectedFour
#print V13.Partition.detCenter
#print axioms V13.Partition.sortedCover
#print axioms V13.Partition.sortedSplit
#print axioms V13.Partition.totalWeight
#print axioms V13.Partition.sumWeightPositive
#print axioms V13.Partition.totalMoment
#print axioms V13.Partition.detCenter_eq
