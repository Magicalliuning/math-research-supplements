import Tiles
open MeasureTheory Set Metric Filter
open scoped Pointwise NNReal ENNReal

noncomputable section
namespace V13
variable {K : Set E}

/-- Even the boundary points can serve as centers. -/
theorem cover (h : Body K) :
    ∃ s : Set Tile, (∀ a ∈ s, valid K a ∧ a.2 ≤ 1/2) ∧ s.Countable ∧
    s.PairwiseDisjoint (tile K) ∧ volume (K \ ⋃ a ∈ s, tile K a) = 0 := by
  obtain ⟨R,hR,bnd⟩ := h.compact.isBounded.exists_pos_norm_le
  let r (a : Tile) := a.2 * (2*R)
  let T := {a : Tile | valid K a ∧ a.2 ≤ 1/2}
  let C := (6*R)^3 * volume.real (ball (0 : E) 1) / mass K
  have hp := h.pos
  have cpos : 0 ≤ C := by unfold C; positivity
  refine Vitali.exists_disjoint_covering_ae volume K T ⟨C,cpos⟩ r Prod.fst
    (tile K) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rcases ha with ⟨⟨ha,ht,_⟩,_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall,dist_eq_norm]
    have eq : H a x - a.1 = a.2 • (x-a.1) := by
      unfold H; rw [sub_smul,one_smul,smul_sub]; abel
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    apply mul_le_mul_of_nonneg_left _ ht.le
    linarith [norm_sub_le x a.1, bnd x hx,bnd a.1 ha]
  · intro a ha
    have ht : 0 < a.2 := ha.1.2.1
    have eq : volume.real (closedBall a.1 (3*r a)) = C * mass (tile K a) := by
      rw [Measure.addHaar_real_closedBall volume _ (by unfold r; positivity),
        finrank_euclideanSpace_fin, tileMass K a ht]
      unfold C r
      field_simp
      ring
    have e := congrArg ENNReal.ofReal eq
    rw [ENNReal.ofReal_mul cpos, mass, Measure.real, Measure.real,
      ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_ne_top,
      ENNReal.ofReal_toReal (tileCompact h a).measure_ne_top] at e
    rw [e, ENNReal.ofReal_eq_coe_nnreal cpos]
    exact le_rfl
  · intro a ha
    have ht : 0 < a.2 := ha.1.2.1
    let L : E ≃ₜ E := (Homeomorph.smul (Units.mk0 a.2 ht.ne')).trans
      (Homeomorph.addLeft ((1-a.2) • a.1))
    exact (h.full.image L).mono (L.isOpenMap.image_interior_subset K)
  · exact fun a _ => (tileCompact h a).isClosed
  · intro x hx ε hε
    let t := min (1/2 : ℝ) (ε/(2*R))
    have ht : 0 < t := by unfold t; positivity
    have hs : t ≤ 1/2 := min_le_left _ _
    exact ⟨(x,t), ⟨⟨hx,ht,lt_of_le_of_lt hs (by norm_num)⟩,hs⟩,
      (le_div_iff₀ (by positivity : 0 < 2*R)).mp (min_le_right _ _),rfl⟩

/-- A signed integral is bounded if every finite packing has bounded total.
No sign restriction on the integrand. -/
theorem boundFromPacks (h : Body K) (f : E → ℝ) (hi : IntegrableOn f K volume)
    (M : ℝ) (hs : ∀ s, pack K s → (∀ a ∈ s, a.2 ≤ 1/2) →
      ∑ a ∈ s, (∫ x in tile K a, f x) ≤ M) :
    (∫ x in K, f x) ≤ M := by
  classical
  obtain ⟨U,hu,hc,hd,hm⟩ := cover h
  let : Countable U := hc.to_subtype
  let S (a : U) := tile K a
  have sub : (⋃ a : U, S a) ⊆ K :=
    iUnion_subset fun a => tileSub h (hu _ a.property).1
  have eq : K =ᵐ[volume] (⋃ a : U, S a) := by
    rw [ae_eq_set,sdiff_eq_empty.mpr sub,measure_empty]
    exact ⟨by simpa [S,iUnion_subtype] using hm,rfl⟩
  have hd' : Pairwise (Function.onFun Disjoint S) :=
    fun a b ne => hd a.property b.property (fun e => ne (Subtype.ext e))
  have lim := hasSum_integral_iUnion (fun a : U => (tileCompact h a.val).measurableSet)
    hd' (hi.mono_set sub)
  rw [setIntegral_congr_set eq]
  refine le_of_tendsto' lim ?_
  intro s
  let T := s.image (fun a : U => a.val)
  have incl : ∀ a ∈ T, a ∈ U := by
    intro a ha; obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha; exact b.property
  have p : pack K T :=
    ⟨fun a ha => (hu _ (incl a ha)).1, fun _ ha _ hb ne => hd (incl _ ha) (incl _ hb) ne⟩
  have hv := hs T p (fun a ha => (hu _ (incl a ha)).2)
  unfold T at hv
  rw [Finset.sum_image (fun _ _ _ _ e => Subtype.ext e)] at hv
  exact hv

end V13
