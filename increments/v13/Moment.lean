import Cover
open MeasureTheory Set Filter
noncomputable section
namespace V13

/-- Only positions, scales and disjointness enter this test. -/
def budget (K : Set E) (b : ℝ) (u : E) (M : ℝ) : Prop :=
  ∀ s, pack K s →
    ∑ a ∈ s, a.2^3 * ((1-a.2)*aff b u a.1 + a.2*M) ≤ M

variable {K : Set E}

theorem packIntegral (h : Body K) {s : Finset Tile} (p : pack K s)
    (b : ℝ) (u : E) (h0 : ∀ x ∈ K, 0 ≤ aff b u x) :
    ∑ a ∈ s, (∫ x in tile K a, aff b u x) ≤ mass K * aff b u (centroid K) := by
  have sub : (⋃ a ∈ s, tile K a) ⊆ K :=
    iUnion₂_subset fun a ha => tileSub h (p.1 a ha)
  have e := integral_biUnion_finset (μ := volume) (f := aff b u) s
    (fun a _ => (tileCompact h a).measurableSet) p.2
    (fun a _ => affInt (tileCompact h a) b u)
  rw [← e,← affMean h]
  exact setIntegral_mono_set (affInt h.compact b u)
    ((ae_restrict_mem h.compact.measurableSet).mono h0)
    (Eventually.of_forall (fun _ hx => sub hx))

theorem budget_of_mean (h : Body K) {b M : ℝ} {u : E}
    (h0 : ∀ x ∈ K, 0 ≤ aff b u x) (good : aff b u (centroid K) ≤ M) :
    budget K b u M := by
  intro s p
  let d := M - aff b u (centroid K)
  have hd : 0 ≤ d := sub_nonneg.mpr good
  have shift (x) : aff (b+d) u x = aff b u x + d := by unfold aff; ring
  have eq : aff (b+d) u (centroid K) = M := by rw [shift]; unfold d; ring
  have total := packIntegral h p (b+d) u (fun x hx => by
    rw [shift]; exact add_nonneg (h0 x hx) hd)
  rw [eq] at total
  apply (mul_le_mul_iff_right₀ h.pos).mp
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) total
  intro a ha
  have ht := p.1 a ha
  rw [pieceMean h a ht.2.1,eq,shift]
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.2.1.le 3)
  linarith only [mul_nonneg (sub_nonneg.mpr ht.2.2.le) hd]

theorem mean_of_budget (h : Body K) {b M : ℝ} {u : E}
    (good : budget K b u M) : aff b u (centroid K) ≤ M := by
  by_contra! bad
  let d := (aff b u (centroid K) - M)/2
  have hd : 0 < d := by unfold d; linarith
  have shift (x) : aff (b-d) u x = aff b u x - d := by unfold aff; ring
  have eq : aff (b-d) u (centroid K) = M + d := by rw [shift]; unfold d; ring
  have step (s : Finset Tile) (p : pack K s) (small : ∀ a ∈ s, a.2 ≤ 1/2) :
      ∑ a ∈ s, (∫ x in tile K a, aff (b-d) u x) ≤ mass K * M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (good s p) h.pos.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have ht := p.1 a ha
    rw [pieceMean h a ht.2.1,eq,shift]
    apply mul_le_mul_of_nonneg_left _ h.pos.le
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.2.1.le 3)
    linarith only [mul_nonneg (sub_nonneg.mpr (small a ha)) hd.le]
  have g := boundFromPacks h _ (affInt h.compact (b-d) u) _ step
  rw [affMean h,eq] at g
  linarith only [g,mul_pos h.pos hd]

theorem budget_iff (h : Body K) {b M : ℝ} {u : E}
    (h0 : ∀ x ∈ K, 0 ≤ aff b u x) :
    budget K b u M ↔ aff b u (centroid K) ≤ M :=
  ⟨mean_of_budget h,budget_of_mean h h0⟩

end V13
