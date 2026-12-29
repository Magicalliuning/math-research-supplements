import RealDual
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

noncomputable section
namespace V13.Halfspace

variable {ι V : Type} [AddCommGroup V] [Module ℝ V] {s : Finset ι}
    {f : ι → V →ₗ[ℝ] ℝ} {b : V →ₗ[ℝ] ℝ}

theorem dependence (bad : ¬LinearIndependent ℝ (fun i : s => f i)) :
    ∃ d : ι → ℝ, (∀ x, ∑ i ∈ s, d i * f i x = 0) ∧ ∃ i ∈ s, 0 < d i := by
  classical
  obtain ⟨g,h,i,n⟩ := Fintype.not_linearIndependent_iff.mp bad
  let e := fun j => if q : j ∈ s then g ⟨j,q⟩ else 0
  have val (x : V) : ∑ j ∈ s, e j * f j x = 0 := by
    rw [← Finset.sum_attach]
    have eq := congrArg (fun l : V →ₗ[ℝ] ℝ => l x) h
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply,
      Finset.univ_eq_attach] at eq
    simpa only [e,dif_pos (Subtype.property _),Subtype.coe_eta] using eq
  have nz : e i ≠ 0 := by simpa [e] using n
  rcases nz.lt_or_gt with neg|pos
  · refine ⟨fun j => -e j,fun x => ?_,i,i.property,neg_pos.mpr neg⟩
    simp only [neg_mul,Finset.sum_neg_distrib,val,neg_zero]
  exact ⟨e,val,i,i.property,pos⟩

theorem delete [DecidableEq ι] (haveRep : represents s f b)
    (bad : ¬LinearIndependent ℝ (fun i : s => f i)) :
    ∃ j ∈ s, represents (s.erase j) f b := by
  classical
  obtain ⟨w,nn,val⟩ := haveRep
  obtain ⟨d,zero,j,hj,pj⟩ := dependence bad
  obtain ⟨k,hk,low⟩ := Finset.exists_min_image (s.filter (fun i => 0 < d i))
    (fun i => w i / d i) ⟨j,Finset.mem_filter.mpr ⟨hj,pj⟩⟩
  obtain ⟨mem,pos⟩ := Finset.mem_filter.mp hk
  let t := w k / d k
  have tpos : 0 ≤ t := div_nonneg (nn k mem) pos.le
  refine ⟨k,mem,fun i => w i-t*d i,?_,fun x => ?_⟩
  · intro i hi
    have a := Finset.mem_of_mem_erase hi
    rw [sub_nonneg]
    rcases lt_or_ge 0 (d i) with p|q
    · exact (le_div_iff₀ p).mp (low i (Finset.mem_filter.mpr ⟨a,p⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos tpos q).trans (nn i a)
  have off : (w k-t*d k)*f k x = 0 := by
    rw [show t*d k = _ from div_mul_cancel₀ (w k) pos.ne',sub_self,zero_mul]
  rw [Finset.sum_erase s (f:=fun i => (w i-t*d i)*f i x) (a:=k) off,val]
  simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,zero,mul_zero,sub_zero]

theorem thin (haveRep : represents s f b) :
    ∃ t ⊆ s, represents t f b ∧ LinearIndependent ℝ (fun i : t => f i) := by
  classical
  let C := s.powerset.filter fun t => represents t f b
  obtain ⟨t,ht,small⟩ := Finset.exists_min_image C Finset.card
    ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),haveRep⟩⟩
  obtain ⟨mem,yes⟩ := Finset.mem_filter.mp ht
  have sub := Finset.mem_powerset.mp mem
  refine ⟨t,sub,yes,?_⟩
  by_contra bad
  obtain ⟨i,hi,more⟩ := delete yes bad
  exact (Finset.card_erase_lt_of_mem hi).not_ge
    (small _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.erase_subset i t).trans sub),more⟩))

theorem sparse [FiniteDimensional ℝ V] (s : Finset ι) (f : ι → V →ₗ[ℝ] ℝ)
    (b : V →ₗ[ℝ] ℝ) (h : ∀ x, accepts s f x → b x ≤ 0) :
    ∃ t ⊆ s, t.card ≤ Module.finrank ℝ V ∧ represents t f b := by
  obtain ⟨t,sub,rep,good⟩ := thin (dual s f b h)
  refine ⟨t,sub,?_,rep⟩
  have ineq := good.fintype_card_le_finrank
  rw [Fintype.card_coe,Module.finrank_linearMap_self] at ineq
  exact ineq

end V13.Halfspace
