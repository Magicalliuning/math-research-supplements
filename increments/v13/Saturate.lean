import Stops
open Set
noncomputable section
namespace V13.Orbit

variable {ι : Type} [Fintype ι] {v : ι → E} {p : ι → ι} {r : ι}

def tight (v : ι → E) (r : ι) (p : ι → ι) : Set ι :=
  {i | i ≠ r ∧ slack v p i = 0}

def saturated (v : ι → E) (r : ι) (p : ι → ι) :=
  ∀ u : E, u ≠ 0 → ∃ i ∈ tight v r p, loss v p u i ≠ 0

/-- Stretch along a common zero of the old tight equations until the
first new equality. The selected root and every parent remain fixed. -/
theorem gain (h : Shape v) (w : works v r p) {u : E} (nz : u ≠ 0)
    (zero : ∀ i ∈ tight v r p, loss v p u i = 0) :
    ∃ L : E ≃ₗ[ℝ] E, works (L ∘ v) r p ∧ tight v r p ⊂ tight (L ∘ v) r p := by
  classical
  let B := Finset.univ.filter fun i => i ≠ r ∧ 0 < loss v p u i
  obtain ⟨j,hj⟩ := stops h w nz
  obtain ⟨a,ha,minimal⟩ := Finset.exists_min_image B
    (fun i => slack v p i / loss v p u i)
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨ne,pos⟩ := (Finset.mem_filter.mp ha).2
  have non (i) (n : i ≠ r) : 0 ≤ slack v p i := (arrow_iff h _ _).mp (w i n).2
  let t := slack v p a / loss v p u a
  have ht : 0 ≤ t := div_nonneg (non a ne) pos.le
  obtain ⟨L,e⟩ := stretch u ht
  have eq := slope h L u t e p
  refine ⟨L,?_,?_,?_⟩
  · intro i n
    refine ⟨(w i n).1,(arrow_iff (linearShape h L) _ _).mpr ?_⟩
    change 0 ≤ slack (L ∘ v) p i
    rw [eq,sub_nonneg]
    rcases lt_or_ge 0 (loss v p u i) with bad|ok
    · exact (le_div_iff₀ bad).mp (minimal i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n,bad⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos ht ok).trans (non i n)
  · intro i hi
    refine ⟨hi.1,?_⟩
    rw [eq,zero i hi,hi.2,mul_zero,sub_zero]
  · intro back
    have new : a ∈ tight (L ∘ v) r p := by
      refine ⟨ne,?_⟩
      rw [eq,show t * loss v p u a = _ from div_mul_cancel₀ (slack v p a) pos.ne',sub_self]
    exact pos.ne' (zero a (back new))

theorem normalize (h : Shape v) (w : works v r p) :
    ∃ L : E ≃ₗ[ℝ] E, Shape (L ∘ v) ∧ works (L ∘ v) r p ∧
      tight v r p ⊆ tight (L ∘ v) r p ∧ saturated (L ∘ v) r p := by
  classical
  let S : Set (Set ι) := {s | tight v r p ⊆ s ∧
    ∃ L : E ≃ₗ[ℝ] E, works (L ∘ v) r p ∧ s = tight (L ∘ v) r p}
  have init : S.Nonempty :=
    ⟨tight v r p,Subset.rfl,LinearEquiv.refl ℝ E,w,rfl⟩
  obtain ⟨s,⟨base,L,valid,eq⟩,maximal⟩ := S.toFinite.exists_maximalFor id _ init
  subst s
  refine ⟨L,linearShape h L,valid,base,?_⟩
  intro u nz
  by_contra! zero
  obtain ⟨M,good,strict⟩ := gain (linearShape h L) valid nz zero
  have mem : tight (M ∘ (L ∘ v)) r p ∈ S :=
    ⟨base.trans strict.1,L.trans M,good,rfl⟩
  exact strict.2 (maximal mem strict.1)

end V13.Orbit
