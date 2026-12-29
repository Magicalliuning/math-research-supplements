import ThroughAudit
open Set Matrix Submodule
noncomputable section
namespace V13.Orbit

variable {ι : Type} {v : ι → E} {p : ι → ι} {r : ι}

theorem fiveIndependent {t : Finset ι} {f : ι → Six →ₗ[ℝ] ℝ}
    (ind : LinearIndependent ℝ (fun i : t => f i))
    {z : Six} (nz : z ≠ 0) (zero : ∀ i ∈ t, f i z = 0) : t.card ≤ 5 := by
  classical
  by_contra! large
  obtain ⟨i₀,hi₀⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
  have one : Nonempty t := ⟨⟨i₀,hi₀⟩⟩
  have eq : Module.finrank ℝ (Six →ₗ[ℝ] ℝ) = 6 := by
    rw [Module.finrank_linearMap_self,Module.finrank_pi,Fintype.card_fin]
  have bound := ind.fintype_card_le_finrank
  rw [Fintype.card_coe,eq] at bound
  have top := ind.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_coe,eq];omega)
  let L : (Six →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v z
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  have sub : span ℝ (range (fun i : t => f i)) ≤ LinearMap.ker L := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact zero i i.property
  rw [top] at sub
  apply nz
  ext i
  have mem : LinearMap.proj i ∈ LinearMap.ker L := sub (mem_top (R:=ℝ))
  exact mem

def activeReject (v : ι → E) (r : ι) (p : ι → ι) (z : Six) :=
  ∃ (t : Finset ι) (w : ι → ℝ), t.card ≤ 5 ∧
    (∀ i ∈ t, i ≠ r ∧ testRow v p i z = 0 ∧ 0 ≤ w i) ∧
    (0 < ∑ i ∈ t, w i * inner ℝ (spoke v i) (v i-v (p i))) ∧
    ∀ u : E, 0 ≤ ∑ i ∈ t, w i * loss v p u i

theorem active_iff {z : Six} (nz : z ≠ 0)
    (ok : ∀ i, i ≠ r → testRow v p i z ≤ 0)
    (pos : ∀ (s : Finset ι) (q : ι → ℝ),
      (∀ u, 0 ≤ ∑ i ∈ s, q i * loss v p u i) →
      0 ≤ ∑ i ∈ s, q i * testRow v p i z) :
    excludes v r p ↔ activeReject v r p z := by
  classical
  constructor
  · rintro ⟨s,q,_,nn,tr,ray⟩
    have terms (i) (hi : i ∈ s) : q i * testRow v p i z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (nn i hi).2 (ok _ (nn i hi).1)
    have eq := (Finset.sum_eq_zero_iff_of_nonpos terms).mp
      (le_antisymm (Finset.sum_nonpos terms) (pos s q ray))
    let f := testRow v p
    let T := s.filter fun i => f i z = 0
    let g : Six →ₗ[ℝ] ℝ := ∑ i ∈ s, q i • f i
    have row (x : Six) : g x = ∑ i ∈ s, q i * f i x := by
      simp only [g,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    have rep : Halfspace.represents T f g := by
      refine ⟨q,fun i hi => (nn _ (Finset.mem_filter.mp hi).1).2,fun x => ?_⟩
      rw [row]
      symm
      apply Finset.sum_filter_of_ne
      intro i hi notZero
      exact (mul_eq_zero.mp (eq i hi)).resolve_left (fun h => notZero (by rw [h,zero_mul]))
    obtain ⟨t,sub,⟨w,wn,val⟩,ind⟩ := Halfspace.thin rep
    have tight (i) (mem : i ∈ t) := Finset.mem_filter.mp (sub mem)
    have card := fiveIndependent ind nz (fun i hi => (tight _ hi).2)
    refine ⟨t,w,card,fun i hi => ⟨(nn _ (tight _ hi).1).1,(tight _ hi).2,wn i hi⟩,?_,?_⟩
    · have d := (val eye).symm.trans (row eye)
      simp only [f,testRow,eyePair] at d
      exact d.symm ▸ tr
    intro u
    have d := (val (projCoord u)).symm.trans (row (projCoord u))
    simp only [f,testRow,evalProj] at d
    unfold loss
    rw [d]
    exact ray u
  rintro ⟨s,q,card,nn,tr,ray⟩
  exact ⟨s,q,by omega,fun i hi => ⟨(nn i hi).1,(nn i hi).2.2⟩,tr,ray⟩

end V13.Orbit
