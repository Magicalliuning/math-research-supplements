import PullInt
import WeightedSpace

open Set MeasureTheory
noncomputable section
namespace V13.Partition

variable {ι : Type} [Fintype ι] {v : ι → E} {r : ι} {x : E} {w : ι → ℝ}

omit [Fintype ι] in
theorem vertex_mem {s : Finset ι} {i : ι} (hi : i ∈ s) : v i ∈ region v s :=
  subset_convexHull ℝ _ ⟨i,hi,rfl⟩

theorem coefficient (s : Cells v r) (hx : x ∈ region v s.val)
    (p : rep v x w) (supp : onSet s.val w) (i : ι) (hi : i ∈ s.val) :
    Weight.space (region v s.val) (v i) x = w i := by
  classical
  let K := region v s.val
  let q := Weight.space K (v i) x
  have mem : v i ∈ K := vertex_mem hi
  obtain ⟨n,l,y,hy,e⟩ := Weight.takeMax (cellBody s) mem hx
  obtain ⟨z,ok,onS⟩ := memRegion.mp hy
  have step (t : ℝ) (ht : 0 ≤ t) (lt : t ≤ 1) (y : E) (hy : y ∈ K)
      (rel : x = t • v i + (1-t) • y) : t ≤ q :=
    Weight.bound (cellBody s) mem ht lt hy rel
  have hq : q ≤ w i := by
    let u (j : ι) := (if j=i then q else 0) + (1-q)*z j
    have pos : 0 ≤ 1-q := sub_nonneg.mpr l
    have P : rep v x u := by
      refine ⟨fun j => add_nonneg (by split;exact n;exact le_rfl)
        (mul_nonneg pos (ok.1 j)),?_,?_⟩
      · unfold u; rw [Finset.sum_add_distrib,← Finset.mul_sum,ok.2.1]
        simp
      · unfold point u
        simp only [add_smul,mul_smul,ite_smul,zero_smul,Finset.sum_add_distrib,
          ← Finset.smul_sum]
        rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ i)]
        change q • v i + (1-q) • point v z = x
        rw [ok.2.2]; exact e.symm
    have sub : onSet s.val u := by
      intro j hj
      have diff : j ≠ i := fun eq => hj (eq.symm ▸ hi)
      simp [u,diff,onS j hj]
    have same := unique (by simp) p P (inheritBest s.property.2.1 supp)
      (inheritBest s.property.2.1 sub)
    rw [same]
    simpa [u] using add_le_add_right (mul_nonneg pos (ok.1 i)) q
  have ub : w i ≤ 1 :=
    (Finset.single_le_sum (f:=w) (fun j _ => p.1 j) (Finset.mem_univ i)).trans_eq p.2.1
  let U := s.val.erase i
  have total : ∑ j ∈ s.val, w j = 1 :=
    (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => supp j hj)).trans p.2.1
  have eq : ∑ j ∈ s.val, w j • v j = x :=
    (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [supp j hj])).trans p.2.2
  have wU : ∑ j ∈ U, w j = 1-w i := by
    rw [eq_sub_iff_add_eq,Finset.sum_erase_add _ _ hi,total]
  have rest : w i • v i + ∑ j ∈ U, w j • v j = x := by
    rw [add_comm,Finset.sum_erase_add _ _ hi,eq]
  apply le_antisymm hq
  rcases ub.eq_or_lt with hit|sm
  · have zero : ∀ j ∈ U, w j = 0 := by
      intro j hj
      have d := Finset.single_le_sum (f:=w) (fun k _ => p.1 k) hj
      linarith only [d,wU,hit,p.1 j]
    rw [Finset.sum_eq_zero (fun j hj => by rw [zero j hj,zero_smul]),add_zero] at rest
    exact step _ (p.1 i) ub (v i) mem (by rw [hit,sub_self,zero_smul,add_zero];simpa [hit] using rest.symm)
  have small : 0 < 1-w i := sub_pos.mpr sm
  have zK : U.centerMass w v ∈ K := U.centerMass_mem_convexHull
    (fun j _ => p.1 j) (by rw [wU];exact small)
    (fun j hj => ⟨j,(Finset.mem_erase.mp hj).2,rfl⟩)
  apply step _ (p.1 i) ub _ zK
  rw [Finset.centerMass,wU,smul_inv_smul₀ small.ne',rest]

theorem expand (s : Cells v r) (hx : x ∈ region v s.val) (b : ℝ) (u : E) :
    aff b u x = ∑ i ∈ s.val, aff b u (v i) * Weight.space (region v s.val) (v i) x := by
  obtain ⟨w,p,supp⟩ := memRegion.mp hx
  calc
    aff b u x = ∑ i, aff b u (v i) * w i := by
      rw [← p.2.2]
      simp only [point,aff,inner_sum,real_inner_smul_right,add_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,p.2.1,mul_one]
      simp [mul_comm]
    _ = ∑ i ∈ s.val, aff b u (v i)*w i :=
      (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [supp j hj])).symm
    _ = _ := Finset.sum_congr rfl fun i hi => by rw [coefficient s hx p supp _ hi]

end V13.Partition
