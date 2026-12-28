import PositiveRay
import Purity

/-! Witness eigenvalue bounds and a proof of the two-qutrit
box bound from individual witness roots. See Gershgorin.lean for the stronger linear test. -/
noncomputable section
namespace Qutrit

theorem price_lower {V : Frame} (hv : Unitary V) {w : Spec} (hb : Block V w)
    (i : Fin 9) : 0 ≤ total w + 2 * w i := by
  have h := (positive_endpoint _ (column_mass hv i)).evaluate ((block_iff V w).mp hb)
  have hp : pairing (orbit V w) (outer (V.col i)) = w i := congrFun (exact_prices hv w) i
  have ht : pairing (orbit V w) 1 = total w := by
    change tr (orbit V w * 1) = _
    rw [Matrix.mul_one,trace_orbit hv]; rfl
  rwa [map_add, map_smul, hp, ht, smul_eq_mul] at h

theorem price_upper {V : Frame} (hv : Unitary V) {w : Spec} (hb : Block V w)
    (i : Fin 9) : w i ≤ total w := by
  have h := (column_complement hv i).evaluate ((block_iff V w).mp hb)
  have hp : pairing (orbit V w) (outer (V.col i)) = w i := congrFun (exact_prices hv w) i
  have ht : pairing (orbit V w) 1 = total w := by
    change tr (orbit V w * 1) = _
    rw [Matrix.mul_one,trace_orbit hv]; rfl
  rw [map_sub, hp, ht] at h
  exact sub_nonneg.mp h

def innerSlack (x : Spec) : ℝ :=
  x 5 + 2*(x 6 + x 7 + x 8) - (x 0 + x 1 + x 2 + x 3 + x 4)

theorem inner_lower {x : Spec} (ho : Antitone x) {V : Frame} (hv : Unitary V)
    {w : Spec} (hw : total w = 1) (hb : Block V w) :
    innerSlack x ≤ 2 * price x w := by
  have hl (i : Fin 9) (hi : i ≤ 5) : 0 ≤ (x i - x 5) * (1 + 2*w i) := by
    have h := price_lower hv hb i
    rw [hw] at h
    exact mul_nonneg (sub_nonneg.mpr (ho hi)) h
  have hu (i : Fin 9) (hi : 5 ≤ i) : 0 ≤ (x 5 - x i) * (1 - w i) := by
    have h := price_upper hv hb i
    rw [hw] at h
    exact mul_nonneg (sub_nonneg.mpr (ho hi)) (sub_nonneg.mpr h)
  have sum_eq (f : Spec) : ∑ k, f k =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]; rfl
  unfold total at hw
  rw [sum_eq] at hw
  unfold price innerSlack
  rw [sum_eq (fun i => x i * w i)]
  linarith only [hl 0 (by decide), hl 1 (by decide), hl 2 (by decide),
    hl 3 (by decide), hl 4 (by decide), hu 6 (by decide), hu 7 (by decide),
    hu 8 (by decide), congrArg (fun r => x 5 * r) hw]

theorem basic_inner {x : Spec} (hx : Feasible x) (hi : 0 ≤ innerSlack x) : ASep x := by
  apply (spectral_iff hx).mpr
  intro V w hv _ hw hb
  change 0 ≤ price x w
  linarith [inner_lower hx.1 hv hw hb]

theorem spike {x : Spec} (hx : Feasible x) (he : x 1 = x 8) : ASep x := by
  have h (i : Fin 9) (hi : 1 ≤ i) : x i = x 8 :=
    le_antisymm ((hx.1 hi).trans_eq he) (hx.1 (Fin.le_last i))
  have hh := (psd_iff hx.2.2.1.1).mp hx.2.2.1 ![1,1,0]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, H,h 6 (by decide),h 7 (by decide)] at hh
  apply basic_inner hx
  unfold innerSlack
  rw [he,h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),
    h 7 (by decide)]
  linarith

#print axioms price_lower
#print axioms basic_inner
#print axioms spike
end Qutrit
