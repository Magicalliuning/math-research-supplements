import MaxMap
open Set
noncomputable section
namespace V13.Orbit
variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}

def maximal (v : ι → E) (r : ι) (p : ι → ι) :=
  ∀ L ∈ allowed v r p, |L.det| ≤ 1

theorem mapSpoke (h : Shape v) (L : E ≃ₗ[ℝ] E) (i : ι) :
    spoke (L ∘ v) i = L (spoke v i) := by
  rw [spoke,Function.comp_apply,linearHull,linearCentroid h.body,spoke,map_sub]

theorem optimize (h : Shape v) (w : works v r p) :
    ∃ L : E ≃ₗ[ℝ] E, Shape (L ∘ v) ∧ works (L ∘ v) r p ∧ maximal (L ∘ v) r p := by
  obtain ⟨M,hm,md,best⟩ := bestMap h w
  have pos : 0 < |M.det| := zero_lt_one.trans_le md
  have nz : IsUnit M.toLinearMap.det := isUnit_iff_ne_zero.mpr (abs_pos.mp pos)
  let L := LinearMap.equivOfIsUnitDet nz
  have eq (x) : L x = M x := LinearMap.equivOfIsUnitDet_apply nz x
  have h' := linearShape h L
  refine ⟨L,h',?_,?_⟩
  · intro i n
    refine ⟨(w i n).1,(arrow_iff h' _ _).mpr ?_⟩
    change 0 ≤ slack (L ∘ v) p i
    unfold slack
    rw [mapSpoke h,Function.comp_apply,Function.comp_apply,← map_sub,eq,eq]
    exact hm.2 i n
  intro K hk
  have hk' : K.comp M ∈ allowed v r p := by
    constructor
    · intro i
      have q := hk.1 i
      rw [mapSpoke h,mapSpoke h,eq,eq] at q
      exact q.trans (hm.1 r)
    · intro i n
      have q := hk.2 i n
      unfold score at q
      rw [mapSpoke h,Function.comp_apply,Function.comp_apply,← map_sub,eq,eq] at q
      exact q
  have val : (K.comp M).det = K.det * M.det := LinearMap.det_comp K.toLinearMap M.toLinearMap
  have b := best _ hk'
  rw [val,abs_mul] at b
  exact (mul_le_mul_iff_left₀ pos).mp (by simpa only [one_mul] using b)

theorem strictRoot (h : Shape v) (w : works v r p) {i : ι} (n : i ≠ r) :
    ‖spoke v i‖ < ‖spoke v r‖ := by
  have up : ‖spoke v i‖^2 < ‖spoke v (p i)‖^2 :=
    rise (h.inj.ne (w i n).1) ((arrow_iff h _ _).mp (w i n).2)
  exact lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) up) (rootTop h w _)

end V13.Orbit
