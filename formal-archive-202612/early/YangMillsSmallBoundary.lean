import YangMillsBoundaryHarnack
import YangMillsCycleScale
import YangMillsLeafActivity

namespace YangMillsSmallBoundary
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonSlab YangMillsWilsonTransfer YangMillsBoundaryHarnack
open YangMillsPlaquette YangMillsLeafActivity MeasureTheory Filter Set
open scoped BigOperators Topology Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

private theorem compact_move {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (F : G → ℝ) (hf : Continuous F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : Set G, IsOpen W ∧ 1 ∈ W ∧ ∀ x ∈ W, ∀ z : G, |F (x*z) - F z| ≤ δ := by
  let O : Set (G × G) := {p | |F (p.2*p.1)-F p.1| < δ}
  have cm : Continuous (fun p : G × G => p.2*p.1) := continuous_snd.mul continuous_fst
  have ho : IsOpen O := isOpen_lt (((hf.comp cm).sub (hf.comp continuous_fst)).abs) continuous_const
  have inc : (univ : Set G) ×ˢ ({1}:Set G) ⊆ O := by
    rintro ⟨z,x⟩ hx
    have hx1 : x = 1 := hx.2
    change |F (x*z) - F z| < δ
    simpa only [hx1,one_mul,sub_self,abs_zero] using hδ
  obtain ⟨S,W,_,ow,hs,hw,hcov⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton ho inc
  refine ⟨W,ow,hw (mem_singleton 1),?_⟩
  intro x hx z
  have h : (z,x) ∈ S ×ˢ W := ⟨hs (mem_univ z),hx⟩
  exact (hcov h : |F (x*z)-F z| < δ).le

private theorem short_cost (g : GaugeGroup) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : Set g.image, IsOpen W ∧ 1 ∈ W ∧
      ∀ x ∈ W, ∀ z : g.image, |penalty (x*z) - penalty z| ≤ δ := by
  let : CompactSpace g.image := YangMillsCut.compact_image g
  exact compact_move (penalty (g := g)) penalty_cont hδ

private theorem energy_step (U V : Slice g l) (τ : Temporal g l) (e : SpatialEdge l)
    (x : g.image) {δ : ℝ} (hx : ∀ z : g.image, |penalty (x*z)-penalty z| ≤ δ) :
    |temporalEnergy (Function.update U e (x*U e)) V τ - temporalEnergy U V τ| ≤ δ := by
  let W := Function.update U e (x*U e)
  change |(∑ j, penalty (mixed W V τ j)) - (∑ j, penalty (mixed U V τ j))| ≤ _
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single e]
  · have he : mixed W V τ e = x*mixed U V τ e := by simp [W,mixed,mul_assoc]
    rw [he]
    exact hx _
  · intro j _ hj
    simp [W,mixed,Function.update_of_ne hj]
  · simp

private theorem slab_order (C : WilsonFamily g) {β : ℝ} (hb : 0 ≤ β)
    (U W V : Slice g l) {δ : ℝ}
    (h : ∀ τ, temporalEnergy W V τ - temporalEnergy U V τ ≤ δ) :
    slabWeight C β U V ≤ Real.exp (β*δ) * slabWeight C β W V := by
  have hi (A : Slice g l) : Integrable (fun τ => Real.exp (-β*temporalEnergy A V τ)) (timeHaar C l) := by
    by_contra hn
    have hh := (slabWeight_bounds C hb A V).1
    change Real.exp _ ≤ (∫ τ, Real.exp (-β*temporalEnergy A V τ) ∂timeHaar C l) at hh
    rw [integral_undef hn] at hh
    exact (Real.exp_pos _).not_ge hh
  unfold slabWeight
  rw [← integral_const_mul]
  apply integral_mono (hi U) ((hi W).const_mul _)
  intro τ
  dsimp only
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (h τ) hb]

def rowDensity (C : WilsonFamily g) (β : ℝ) (J : Slice g l → ℝ) (U V : Slice g l) :=
  slabWeight C β U V * J V / future C β J U

/-- Uniform physical-mesh lower comparison for nearby input rows of the fully
future-tilted Wilson kernel. The neighborhood works for every fixed M, all
volumes, and all admissible future weights, including the Perron tilt. -/
theorem running_nearby_rows (C : WilsonFamily g) (R : WilsonRegularity C) :
    ∃ W : Set g.image, IsOpen W ∧ 1 ∈ W ∧ ∀ M : ℝ, 0 < M →
      ∀ᶠ N : ℕ in atTop, ∀ p (l : ℕ+) (J : Slice g l → ℝ),
        (∀ V, 0 ≤ J V) →
        (∀ S, Integrable (fun V => slabWeight C (C.beta N p) S V * J V) (boundaryHaar C l)) →
        (∀ S, 0 < future C (C.beta N p) J S) →
        ∀ (U V : Slice g l) (e : SpatialEdge l) (x : g.image), x ∈ W →
          M*C.mesh N * rowDensity C (C.beta N p) J U V ≤
            rowDensity C (C.beta N p) J (Function.update U e (x*U e)) V := by
  obtain ⟨δ,hd,rate⟩ := YangMillsCycle.arbitrarily_large_physical_rate R
  obtain ⟨W,wo,w1,short⟩ := short_cost g (show 0 < δ/2 by linarith)
  refine ⟨W,wo,w1,?_⟩
  intro M hM
  filter_upwards [rate 1 zero_lt_one M hM, YangMillsInfrared.beta_eventually_exceeds R 0] with N hN hβ
  intro p l J hn hi hz U V e x hx
  let β := C.beta N p
  let A := Function.update U e (x*U e)
  let c := Real.exp (β*(δ/2))
  have cp : 0 < c := Real.exp_pos _
  have h1 (Y : Slice g l) : slabWeight C β U Y ≤ c*slabWeight C β A Y :=
    slab_order C (hβ p).le U A Y fun τ => (abs_le.mp (energy_step U Y τ e x (short x hx))).2
  have h2 (Y : Slice g l) : slabWeight C β A Y ≤ c*slabWeight C β U Y :=
    slab_order C (hβ p).le A U Y fun τ => by
      have h := (abs_le.mp (energy_step U Y τ e x (short x hx))).1
      dsimp only [A]
      linarith
  have ha : future C β J A ≤ c * future C β J U := by
    unfold future
    rw [← integral_const_mul]
    exact integral_mono (hi A) ((hi U).const_mul c) (fun Y => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (h2 Y) (hn Y))
  have nn : 0 ≤ slabWeight C β A V * J V := mul_nonneg
    ((Real.exp_pos _).le.trans (slabWeight_bounds C (hβ p).le A V).1) (hn _)
  have cn : slabWeight C β U V * J V ≤ c * (slabWeight C β A V * J V) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (h1 V) (hn V)
  have hmain : rowDensity C β J U V ≤ (c*c) * rowDensity C β J A V := by
    unfold rowDensity
    rw [← mul_div_assoc, div_le_div_iff₀ (hz U) (hz A)]
    calc
      _ ≤ (c * (slabWeight C β A V * J V)) * (c * future C β J U) :=
        mul_le_mul cn ha (hz A).le (mul_nonneg cp.le nn)
      _ = _ := by ring
  have hc : (c*c)⁻¹ = Real.exp (-β*δ) := by
    dsimp [c]
    rw [← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  have small : M*C.mesh N ≤ (c*c)⁻¹ := by simpa only [hc,one_mul,β] using hN p
  have rn : 0 ≤ rowDensity C β J U V := div_nonneg (mul_nonneg
    ((Real.exp_pos _).le.trans (slabWeight_bounds C (hβ p).le U V).1) (hn _)) (hz U).le
  calc
    _ ≤ (c*c)⁻¹ * rowDensity C β J U V := mul_le_mul_of_nonneg_right small rn
    _ ≤ (c*c)⁻¹ * ((c*c)*rowDensity C β J A V) := mul_le_mul_of_nonneg_left hmain (inv_pos.mpr (mul_pos cp cp)).le
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ (mul_pos cp cp).ne',one_mul]

end
end YangMillsSmallBoundary
