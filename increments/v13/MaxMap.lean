import TightSpan
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Metric
noncomputable section
namespace V13.Orbit

variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}
abbrev End3 := E →L[ℝ] E

def score (v : ι → E) (p : ι → ι) (L : End3) (i : ι) :=
  inner ℝ (L (spoke v i)) (L (v (p i)-v i))

def allowed (v : ι → E) (r : ι) (p : ι → ι) : Set End3 :=
  {L | (∀ i, ‖L (spoke v i)‖ ≤ ‖spoke v r‖) ∧
    (∀ i, i ≠ r → 0 ≤ score v p L i)}

omit [Fintype ι] in
theorem closedMaps (v : ι → E) (r : ι) (p : ι → ι) : IsClosed (allowed v r p) := by
  unfold allowed
  simp only [ofPred_and,ofPred_forall]
  apply IsClosed.inter
  · apply isClosed_iInter;intro i
    exact isClosed_le (by fun_prop) continuous_const
  · apply isClosed_iInter;intro i
    apply isClosed_iInter;intro _
    unfold score
    exact isClosed_le continuous_const (by fun_prop)

theorem compactMaps (h : Shape v) (r : ι) (p : ι → ι) :
    IsCompact (allowed v r p) := by
  let g := centroid (hull v)
  obtain ⟨a,ha,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp h.body.inside)
  let R := ‖spoke v r‖
  apply (isCompact_closedBall (0:End3) (R/a)).of_isClosed_subset (closedMaps v r p)
  intro L hl
  rw [mem_closedBall,dist_zero_right]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg (norm_nonneg _) ha.le)
  intro x hx
  have subset : hull v ⊆ L.toLinearMap ⁻¹' closedBall (L g) R := by
    apply convexHull_min _ ((convex_closedBall _ _).linear_preimage L.toLinearMap)
    rintro _ ⟨i,rfl⟩
    change L (v i) ∈ closedBall (L g) R
    rw [mem_closedBall,dist_eq_norm,← map_sub]
    exact hl.1 i
  have inside : g + a • x ∈ hull v := by
    apply hball
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos ha,hx,mul_one]
  have bound : L (g+a • x) ∈ closedBall (L g) R := subset inside
  rw [mem_closedBall,map_add,map_smul,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos ha,mul_comm] at bound
  exact (le_div_iff₀ ha).mpr bound

theorem rootTop (h : Shape v) (w : works v r p) (i : ι) :
    ‖spoke v i‖ ≤ ‖spoke v r‖ := by
  obtain ⟨m,_,mx⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖spoke v j‖^2) ⟨r,Finset.mem_univ _⟩
  have eq : m = r := by
    by_contra n
    have up : ‖spoke v m‖^2 < ‖spoke v (p m)‖^2 :=
      rise (h.inj.ne (w m n).1) ((arrow_iff h _ _).mp (w m n).2)
    exact up.not_ge (mx _ (Finset.mem_univ _))
  subst m
  exact le_of_sq_le_sq (mx i (Finset.mem_univ _)) (norm_nonneg _)

theorem mapScore (h : Shape v) (p : ι → ι) (L : E ≃ₗ[ℝ] E) (i : ι) :
    slack (L ∘ v) p i = score v p L.toContinuousLinearEquiv.toContinuousLinearMap i := by
  unfold slack spoke score
  simp only [Function.comp_apply,linearHull,linearCentroid h.body,← map_sub]
  rfl

theorem bestMap (h : Shape v) (w : works v r p) :
    ∃ M : End3, M ∈ allowed v r p ∧ 1 ≤ |M.det| ∧
      ∀ L ∈ allowed v r p, |L.det| ≤ |M.det| := by
  let I := ContinuousLinearMap.id ℝ E
  have init : I ∈ allowed v r p := ⟨rootTop h w,fun i n => (arrow_iff h _ _).mp (w i n).2⟩
  obtain ⟨M,hm,top⟩ := (compactMaps h r p).exists_isMaxOn ⟨I,init⟩
    (f:=fun L : End3 => |L.det|) ContinuousLinearMap.continuous_det.abs.continuousOn
  have val : |I.det| = 1 := by
    change |LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)| = 1
    simp
  exact ⟨M,hm,val.ge.trans (top init),fun _ q => top q⟩

end V13.Orbit
