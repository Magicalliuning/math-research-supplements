import CutGeometry
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace V13.Cut
variable {K S : Set E} {X R u : E} {b : ℝ}

theorem nullSide (cv : Convex ℝ K) (empty : interior K = ∅) :
    mass K = 0 ∧ (∫ x in K, aff b u x) = 0 := by
  have z : volume K = 0 := measure_mono_null
    (show K ⊆ frontier K from fun _ h => ⟨subset_closure h,by simp [empty]⟩)
    (cv.addHaar_frontier volume)
  simp [mass,Measure.real,z,Measure.restrict_eq_zero.mpr z]

theorem highMoment (cv : Convex ℝ K) (c : IsCompact K) (hr : R ∈ K)
    (non : ∀ x ∈ K, 0 ≤ aff b u x) :
    mass K * aff b u R ≤ 4 * ∫ x in K, aff b u x := by
  rcases eq_empty_or_nonempty (interior K) with e|e
  · obtain ⟨z,w⟩ := nullSide (b:=b) (u:=u) cv e
    simp [z,w]
  have body : Body K := ⟨c,cv,e⟩
  rw [affMean body]
  linarith only [mul_le_mul_of_nonneg_left (onePoint body non hr) body.pos.le]

theorem shellIntegral (h : Body K) (hx : X ∈ K) {t : ℝ} (ht : 0 < t) (lt : t < 1)
    (bound : ∀ x ∈ K, x ∉ tile K (X,t) → (1-t)*aff b u X ≤ aff b u x) :
    aff b u X ≤ (1+t+t^2+t^3) * aff b u (centroid K) := by
  let W := tile K (X,t)
  let d := (1-t)*aff b u X
  have sub : W ⊆ K := tileSub h (a := (X,t)) ⟨hx,ht,lt⟩
  have mw : MeasurableSet W := (tileCompact h _).measurableSet
  have ms := h.compact.measurableSet.diff mw
  have int : IntegrableOn (fun _ : E => d) K volume :=
    continuous_const.continuousOn.integrableOn_compact h.compact
  have cut : (∫ _ in K \ W, d) ≤ ∫ x in K \ W, aff b u x :=
    setIntegral_mono_on (int.mono_set sdiff_subset)
      ((affInt h.compact _ _).mono_set sdiff_subset) ms (fun x p => bound x p.1 p.2)
  rw [setIntegral_const,smul_eq_mul,measureReal_sdiff sub mw h.compact.measure_ne_top,
    setIntegral_sdiff mw (affInt h.compact _ _) sub,affMean h] at cut
  change (mass K - mass (tile K (X,t))) * ((1-t)*aff b u X) ≤
    mass K * aff b u (centroid K) - ∫ x in tile K (X,t), aff b u x at cut
  rw [tileMass _ _ ht,pieceMean h _ ht] at cut
  apply (mul_le_mul_iff_right₀ (mul_pos h.pos (sub_pos.mpr lt))).mp
  linarith only [cut]

theorem lowMoment (c : IsCompact (convexHull ℝ S))
    (hx : X ∈ S) (other : (S \ {X}).Nonempty)
    (ok : ∀ x ∈ S, x ≠ X → 0 ≤ aff b u x) (neg : aff b u X < 0) :
    mass (left (convexHull ℝ S) b u) * aff b u X ≤
      4 * ∫ x in left (convexHull ℝ S) b u, aff b u x := by
  let L := left (convexHull ℝ S) b u
  have cv : Convex ℝ L := leftC (convex_convexHull _ _)
  rcases eq_empty_or_nonempty (interior L) with e|e
  · obtain ⟨z,w⟩ := nullSide (b:=b) (u:=u) cv e
    change mass L * _ ≤ 4 * ∫ x in L, aff b u x
    rw [z,w];simp
  have body : Body L := ⟨closedL c,cv,e⟩
  have mem : X ∈ L := ⟨subset_convexHull ℝ _ hx,neg.le⟩
  let f (t : ℝ) := aff b u X - (1+t+t^2+t^3)*aff b u (centroid L)
  have lim : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) :=
    (show Continuous f by unfold f; fun_prop).continuousWithinAt
  have inequality : f 1 ≤ 0 := by
    apply le_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
    exact sub_nonpos.mpr (shellIntegral body mem ht.1 ht.2
      (fun _ p no => shell hx other ok neg ht.1 p no))
  change mass L * _ ≤ 4 * ∫ x in L, aff b u x
  rw [affMean body]
  unfold f at inequality
  linarith only [mul_nonpos_of_nonneg_of_nonpos body.pos.le inequality]

end V13.Cut
