import Boundary
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Metric Filter
open scoped Pointwise NNReal ENNReal

noncomputable section
namespace V13

def mass (K : Set E) := volume.real K
def centroid (K : Set E) : E := (mass K)⁻¹ • ∫ x in K, x

structure Body (K : Set E) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  full : (interior K).Nonempty

variable {K : Set E}
theorem Body.pos (h : Body K) : 0 < mass K :=
  ENNReal.toReal_pos (ne_of_gt ((isOpen_interior.measure_pos volume h.full).trans_le
    (measure_mono interior_subset))) h.compact.measure_ne_top

abbrev Tile := E × ℝ
def valid (K : Set E) (a : Tile) := a.1 ∈ K ∧ 0 < a.2 ∧ a.2 < 1
def H (a : Tile) (x : E) := (1-a.2) • a.1 + a.2 • x
def tile (K : Set E) (a : Tile) := H a '' K
def pack (K : Set E) (s : Finset Tile) :=
  (∀ a ∈ s, valid K a) ∧ (s : Set Tile).PairwiseDisjoint (tile K)

theorem tileSub (h : Body K) {a : Tile} (ha : valid K a) : tile K a ⊆ K := by
  rintro _ ⟨x,hx,rfl⟩
  exact h.convex ha.1 hx (sub_nonneg.mpr ha.2.2.le) ha.2.1.le (sub_add_cancel _ _)

theorem tileCompact (h : Body K) (a : Tile) : IsCompact (tile K a) :=
  h.compact.image (show Continuous (H a) from by unfold H; fun_prop)

theorem rescale (K : Set E) (a : Tile) (ht : 0 < a.2) (f : E → ℝ) :
    (∫ x in tile K a, f x) = a.2 ^ 3 * ∫ x in K, f (H a x) := by
  let b := (1-a.2) • a.1
  have e : tile K a = (fun x => b+x) '' (a.2 • K) := by
    change ((fun x => b+x) ∘ (fun x : E => a.2 • x)) '' K = _
    rw [Set.image_comp]; rfl
  rw [e,(measurePreserving_add_left volume b).setIntegral_image_emb
    (Homeomorph.addLeft b).measurableEmbedding f]
  have j := Measure.setIntegral_comp_smul_of_pos volume (fun x : E => f (b+x)) K ht
  simp only [finrank_euclideanSpace_fin,smul_eq_mul] at j
  change _ = a.2 ^ 3 * ∫ x in K, f (b+a.2 • x)
  rw [j,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ht.ne'),one_mul]

theorem tileMass (K : Set E) (a : Tile) (ht : 0 < a.2) :
    mass (tile K a) = a.2^3 * mass K := by
  simpa [mass,setIntegral_const] using rescale K a ht (fun _ => 1)

def aff (b : ℝ) (u : E) (x : E) := b + inner ℝ u x

theorem affInt {S : Set E} (hs : IsCompact S) (b : ℝ) (u : E) :
    IntegrableOn (aff b u) S volume :=
  ContinuousOn.integrableOn_compact hs
    (continuous_const.add (continuous_const.inner continuous_id)).continuousOn

theorem affMean (h : Body K) (b : ℝ) (u : E) :
    (∫ x in K, aff b u x) = mass K * aff b u (centroid K) := by
  have idInt : Integrable (fun x : E => x) (volume.restrict K) :=
    continuous_id.continuousOn.integrableOn_compact h.compact
  have linInt : Integrable (fun x : E => inner ℝ u x) (volume.restrict K) :=
    (continuous_const.inner continuous_id).continuousOn.integrableOn_compact h.compact
  have constInt : Integrable (fun _ : E => b) (volume.restrict K) :=
    continuous_const.continuousOn.integrableOn_compact h.compact
  unfold aff centroid
  rw [integral_add constInt linInt, setIntegral_const,
    integral_inner idInt u, real_inner_smul_right, mul_add, ← mul_assoc,
    mul_inv_cancel₀ h.pos.ne', one_mul, smul_eq_mul]
  rfl

theorem pieceMean (h : Body K) (a : Tile) (ht : 0 < a.2) (b : ℝ) (u : E) :
    (∫ x in tile K a, aff b u x) =
      mass K * (a.2^3 * ((1-a.2)*aff b u a.1 + a.2*aff b u (centroid K))) := by
  rw [rescale K a ht]
  have eq (x : E) : aff b u (H a x) =
      aff (b+(1-a.2)*inner ℝ u a.1) (a.2 • u) x := by
    simp only [aff,H,inner_add_right,real_inner_smul_right,real_inner_smul_left]; ring
  simp_rw [eq]
  rw [affMean h]
  simp only [aff,real_inner_smul_left]
  ring

end V13
