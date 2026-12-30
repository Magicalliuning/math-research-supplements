import Pull

open Set MeasureTheory
noncomputable section
namespace V13.Partition

variable {ι : Type} [Fintype ι] {v : ι → E} {r : ι}

theorem cell_independent (s : Cells v r) :
    AffineIndependent ℝ (fun i : s.val => v i.val) :=
  independent (by simp) s.property.2.1

theorem cell_inter [DecidableEq ι] (s t : Cells v r) :
    region v s.val ∩ region v t.val = region v (s.val ∩ t.val) :=
  overlap (by simp) s.property.2.1 t.property.2.1

theorem null_inter : Pairwise (Function.onFun (AEDisjoint volume)
    (fun s : Cells v r => region v s.val)) := by
  classical
  intro s t ne
  exact separate (by simp) s.property.2.1 t.property.2.1 s.property.2.2 t.property.2.2
    (fun e => ne (Subtype.ext e))

theorem cellBody (s : Cells v r) : Body (region v s.val) :=
  ⟨regionCompact v s.val,convex_convexHull _ _,(spanFull (cell_independent s)).mpr s.property.2.2⟩

theorem integralSplit {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Body (hull v)) (r : ι) (f : E → F) (hf : IntegrableOn f (hull v) volume) :
    (∫ x in hull v, f x) = ∑' s : Cells v r, ∫ x in region v s.val, f x := by
  rw [← cover h r] at hf ⊢
  exact integral_iUnion_ae (fun s : Cells v r =>
    (regionCompact v s.val).measurableSet.nullMeasurableSet) null_inter hf

theorem massSplit (h : Body (hull v)) (r : ι) :
    mass (hull v) = ∑' s : Cells v r, mass (region v s.val) := by
  have hi : IntegrableOn (fun _ : E => (1:ℝ)) (hull v) volume :=
    continuous_const.continuousOn.integrableOn_compact h.compact
  simpa only [mass,setIntegral_const,smul_eq_mul,mul_one] using integralSplit h r _ hi

set_option maxHeartbeats 500000 in
/-- One and the same family of full-dimensional tetrahedra works for
every integrable real function. Every cell includes the requested apex. -/
theorem apexDecomposition [DecidableEq ι] (h : Body (hull v)) (r : ι) :
    ∃ T : Finset (Finset ι),
      (∀ s ∈ T, r ∈ s ∧ s.card = 4 ∧ AffineIndependent ℝ (fun i : s => v i.val) ∧
        0 < mass (region v s)) ∧
      (⋃ s ∈ T, region v s) = hull v ∧
      (∀ s ∈ T, ∀ t ∈ T, region v s ∩ region v t = region v (s ∩ t)) ∧
      (∀ s ∈ T, ∀ t ∈ T, s ≠ t → volume (region v s ∩ region v t) = 0) ∧
      (∀ f : E → ℝ, IntegrableOn f (hull v) volume →
        (∫ x in hull v, f x) = ∑ s ∈ T, ∫ x in region v s, f x) := by
  classical
  let T := Finset.univ.filter (triangulation v r)
  have mem (s) : s ∈ T ↔ triangulation v r s := by simp [T]
  refine ⟨T,?_,?_,?_,?_,?_⟩
  · intro s hs
    let x : Cells v r := ⟨s,(mem _).mp hs⟩
    exact ⟨x.property.1,x.property.2.2,cell_independent x,(cellBody x).pos⟩
  · rw [← cover h r]
    ext x
    simp only [mem_iUnion,exists_prop]
    constructor
    · rintro ⟨s,a,b⟩;exact ⟨⟨s,(mem _).mp a⟩,b⟩
    · rintro ⟨s,b⟩;exact ⟨s.val,(mem _).mpr s.property,b⟩
  · exact fun s hs t ht => cell_inter (v:=v) (r:=r)
      ⟨s,(mem _).mp hs⟩ ⟨t,(mem _).mp ht⟩
  · intro s hs t ht ne
    let a : Cells v r := ⟨s,(mem _).mp hs⟩
    let b : Cells v r := ⟨t,(mem _).mp ht⟩
    have hst : a ≠ b := fun e => ne (congrArg (fun z : Cells v r => z.val) e)
    have q := null_inter (v:=v) (r:=r) hst
    change AEDisjoint volume (region v a.val) (region v b.val) at q
    exact q
  · intro f hf
    let : Fintype (Cells v r) := Fintype.ofFinite _
    rw [integralSplit h r f hf,tsum_fintype]
    exact (Finset.sum_subtype T mem (fun s => ∫ x in region v s, f x)).symm

end V13.Partition
