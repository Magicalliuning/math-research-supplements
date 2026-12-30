import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import TailQuadrature
import PolyhedronBridge

/-!
# End-to-End 3D `convexHull ℝ V` Exact One-Point Tail Quadrature (`0thomas-2` Eq. 8)

Zero-triangulation, completely self-contained proof of Eq. (8) on genuine 3D Lebesgue measure
`MeasureTheory.volume` for ANY finite vertex set `V : Finset R3` with at most 2 vertices strictly
beyond `{ x = a }` (`0 ≤ a ≤ d`):

1. `convexHull_finset_mem_iff`: explicit convex-combination characterization of `convexHull ℝ V`.
2. `affine_homothet_mem_convexHull` & `sliceAt_convexHull_top`: for `E < t < D`, `sliceAt K t`
   is the exact homothety of `B_E` toward `P.2`, so `sliceArea K t = (|B_E| / (D - E)²) * (D - t)²`.
3. `sliceAt_convexHull_mid`: for `a < t ≤ E ≤ D`,
   `sliceAt K t = convexHull ℝ (phi a D t P.2 '' B_a ∪ phi a E t Q.2 '' B_a)`.
4. `cap_convexHull_sdiff`: for ANY closed convex set `B ⊆ ℝ²`, ANY `X ∈ ℝ²`, and ANY `ρ ∈ (0, 1)`,
   with `H = convexHull ℝ (B ∪ {X})`,
   `convexHull ℝ (B ∪ ((fun b => (1 - ρ) • b + ρ • X) '' B)) = H \ ((fun u => (1 - ρ) • u + ρ • X) '' (H \ B))`
   (proved directly via Hahn-Banach separation `geometric_hahn_banach_point_closed`, valid for BOTH
   `X ∈ B` and `X ∉ B`!).
5. `convexHull_tail_quadRule_distinct`: for ANY `V : Finset R3` with `P, Q ∈ V` (`a < Q.1 < P.1 ≤ d`,
   `0 ≤ a`, and every other `v ∈ V` satisfying `v.1 ≤ a`),
   `∫ t in a..d, t * sliceArea (convexHull ℝ (V : Set R3)) t =`
   `quadWeight a Q.1 P.1 * sliceArea (convexHull ℝ (V : Set R3)) (secIntercept a Q.1 P.1)`!
6. `convexHull_tail_volume_moment_distinct`: connects directly to the 3D Lebesgue set integral
   `∫ p in convexHull ℝ (V : Set R3) ∩ {p | a ≤ p.1}, p.1`!
7. `convexHull_tail_quadRule_one_vertex`: exact 1-vertex case (`P ∈ V`, all other `v.1 ≤ a`).
-/

noncomputable section
namespace Lean13.FullQuad

open Real Set MeasureTheory intervalIntegral
open scoped Pointwise
open Lean13.TailQuad Lean13.Bridge

/-- Affine homothety `φ(b) = ((D - t)/(D - a)) • b + ((t - a)/(D - a)) • p` on `ℝ²`. -/
def phi (a D t : ℝ) (p : R2) (b : R2) : R2 :=
  ((D - t) / (D - a)) • b + ((t - a) / (D - a)) • p

/-- `R2 ≃ₗ[ℝ] (Fin 2 → ℝ)` helper for Haar scaling/translation on `ℝ × ℝ`. -/
private def r2Pi : R2 ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  { toFun := fun p i => if i = 0 then p.1 else p.2
    invFun := fun f => (f 0, f 1)
    left_inv := fun ⟨a, b⟩ => by simp
    right_inv := fun f => by funext i; fin_cases i <;> simp
    map_add' := fun p q => by funext i; fin_cases i <;> simp
    map_smul' := fun r p => by funext i; fin_cases i <;> simp }

private lemma vol_r2_eq_pi (S : Set R2) :
    (volume : Measure R2) S = (volume : Measure (Fin 2 → ℝ)) (r2Pi '' S) := by
  have hmp := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hpre : (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹' S = r2Pi '' S := by
    ext f; simp only [mem_preimage, mem_image]
    constructor
    · intro hf; exact ⟨(f 0, f 1), hf, by funext i; fin_cases i <;> simp [r2Pi]⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩; simpa [r2Pi] using hab
  rw [← hpre]
  exact (hmp.measure_preimage_emb (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding S).symm

/-- Exact 2D area scaling of ANY affine homothety `b ↦ s • b + c` (`s ≥ 0`). -/
lemma volume_real_affine_homothet {s : ℝ} (_hs : 0 ≤ s) (c : R2) (S : Set R2) :
    volume.real ((fun b : R2 => s • b + c) '' S) = s ^ 2 * volume.real S := by
  have himg : r2Pi '' ((fun b : R2 => s • b + c) '' S) =
      (fun y : Fin 2 → ℝ => -(r2Pi c) + y) ⁻¹' (s • (r2Pi '' S)) := by
    ext y; simp only [mem_image, mem_preimage, mem_smul_set]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨r2Pi b, ⟨b, hb, rfl⟩, ?_⟩
      rw [map_add r2Pi, r2Pi.map_smul s b]; abel
    · rintro ⟨_, ⟨b, hb, rfl⟩, hEq⟩
      refine ⟨s • b + c, ⟨b, hb, rfl⟩, ?_⟩
      rw [map_add r2Pi, r2Pi.map_smul s b]
      have h := congrArg (fun z => r2Pi c + z) hEq
      have h' : r2Pi c + s • r2Pi b = y := by simpa [← add_assoc] using h
      rw [add_comm] at h'
      exact h'
  change ((volume : Measure R2) ((fun b : R2 => s • b + c) '' S)).toReal =
    s ^ 2 * ((volume : Measure R2) S).toReal
  rw [vol_r2_eq_pi, vol_r2_eq_pi S, himg, measure_preimage_add,
    Measure.addHaar_smul (volume : Measure (Fin 2 → ℝ)) s (r2Pi '' S)]
  simp [abs_of_nonneg (sq_nonneg s), ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg s)]

lemma volume_real_phi_image {a D t : ℝ} (haD : a < D) (htD : t ≤ D) (p : R2) (S : Set R2) :
    volume.real (phi a D t p '' S) = ((D - t) / (D - a)) ^ 2 * volume.real S :=
  volume_real_affine_homothet (div_nonneg (sub_nonneg.mpr htD) (sub_pos.mpr haD).le)
    (((t - a) / (D - a)) • p) S

/-- Explicit finite convex-combination characterization of `convexHull ℝ (V : Set R3)`. -/
theorem convexHull_finset_mem_iff (V : Finset R3) (x : R3) :
    x ∈ convexHull ℝ (V : Set R3) ↔
      ∃ w : R3 → ℝ, (∀ v ∈ V, 0 ≤ w v) ∧ (∑ v ∈ V, w v = 1) ∧ ∑ v ∈ V, w v • v = x := by
  classical
  constructor
  · intro hx
    let C : Set R3 := { p | ∃ w : R3 → ℝ, (∀ v ∈ V, 0 ≤ w v) ∧ (∑ v ∈ V, w v = 1) ∧ ∑ v ∈ V, w v • v = p }
    have hsub : (V : Set R3) ⊆ C := by
      intro v₀ hv₀
      simp only [Finset.mem_coe] at hv₀
      refine ⟨fun v => if v = v₀ then 1 else 0, fun v _ => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
      · simp [hv₀]
      · simp [hv₀]
    have hconv : Convex ℝ C := by
      rintro p₁ ⟨w₁, h10, h11, rfl⟩ p₂ ⟨w₂, h20, h21, rfl⟩ α β hα hβ hαβ
      refine ⟨fun v => α * w₁ v + β * w₂ v,
        fun v hv => add_nonneg (mul_nonneg hα (h10 v hv)) (mul_nonneg hβ (h20 v hv)), ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h11, h21]; linarith
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    exact convexHull_min hsub hconv hx
  · rintro ⟨w, hw0, hw1, rfl⟩
    exact (convex_convexHull ℝ (V : Set R3)).sum_mem hw0 hw1 fun v hv => subset_convexHull ℝ _ hv

lemma sliceAt_convex {K : Set R3} (hK : Convex ℝ K) (t : ℝ) :
    Convex ℝ (sliceAt K t) := by
  intro x hx y hy α β hα hβ hαβ
  have hm := hK hx hy hα hβ hαβ
  have hEq : α • (t, x) + β • (t, y) = (t, α • x + β • y) := by
    ext
    · change α * t + β * t = t; rw [← add_mul, hαβ, one_mul]
    · rfl
    · rfl
  change (t, α • x + β • y) ∈ K
  rwa [hEq] at hm

lemma sliceAt_isClosed_of_isClosed {K : Set R3} (hK : IsClosed K) (t : ℝ) :
    IsClosed (sliceAt K t) :=
  hK.preimage (continuous_const.prodMk continuous_id)

lemma sliceAt_bounded_of_finset (V : Finset R3) :
    ∃ M : ℝ, 0 ≤ M ∧ convexHull ℝ (V : Set R3) ⊆
      Icc (-(M)) M ×ˢ (Icc (-M) M ×ˢ Icc (-M) M) := by
  let M : ℝ := ∑ v ∈ V, (|v.1| + |v.2.1| + |v.2.2|)
  have hM : 0 ≤ M := Finset.sum_nonneg fun v _ => by positivity
  refine ⟨M, hM, convexHull_min ?_ ?_⟩
  · intro v hv
    have hvM : |v.1| + |v.2.1| + |v.2.2| ≤ M :=
      Finset.single_le_sum (f := fun u : R3 => |u.1| + |u.2.1| + |u.2.2|)
        (fun u _ => by positivity) hv
    exact ⟨abs_le.mp (by linarith [abs_nonneg v.2.1, abs_nonneg v.2.2]),
      abs_le.mp (by linarith [abs_nonneg v.1, abs_nonneg v.2.2]),
      abs_le.mp (by linarith [abs_nonneg v.1, abs_nonneg v.2.1])⟩
  · exact (convex_Icc (-M) M).prod ((convex_Icc (-M) M).prod (convex_Icc (-M) M))

private lemma isCompact_convexHull_finset (V : Finset R3) :
    IsCompact (convexHull ℝ (V : Set R3)) := by
  let S : Set (V → ℝ) := { w | (∀ v : V, 0 ≤ w v) ∧ ∑ v : V, w v = 1 }
  have hSsub : S ⊆ Set.pi Set.univ fun _ : V => Icc (0 : ℝ) 1 := by
    intro w hw v _
    refine ⟨hw.1 v, ?_⟩
    calc w v ≤ ∑ u : V, w u := Finset.single_le_sum (fun u _ => hw.1 u) (Finset.mem_univ v)
      _ = 1 := hw.2
  have hScl : IsClosed S := by
    have h1 : IsClosed { w : V → ℝ | ∀ v : V, 0 ≤ w v } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun v : V => isClosed_le continuous_const (continuous_apply v)
    have h2 : IsClosed { w : V → ℝ | ∑ v : V, w v = 1 } :=
      isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
    exact h1.inter h2
  have hScomp : IsCompact S := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hScl hSsub
  let f : (V → ℝ) → R3 := fun w => ∑ v : V, w v • (v : R3)
  have hcont : Continuous f :=
    continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const
  have himg : convexHull ℝ (V : Set R3) = f '' S := by
    ext x
    rw [convexHull_finset_mem_iff]
    constructor
    · rintro ⟨w, hw0, hw1, rfl⟩
      refine ⟨fun v => w v.1, ⟨fun v => hw0 v.1 v.2, ?_⟩, ?_⟩
      · exact (Finset.sum_coe_sort V w).trans hw1
      · exact Finset.sum_coe_sort V (fun v => w v • v)
    · rintro ⟨w, hw, rfl⟩
      classical
      refine ⟨fun x => if h : x ∈ V then w ⟨x, h⟩ else 0, ?_, ?_, ?_⟩
      · intro x hx; simp [hx, hw.1 ⟨x, hx⟩]
      · have heq := Finset.sum_coe_sort V (fun x => if h : x ∈ V then w ⟨x, h⟩ else 0)
        rw [← heq]
        convert hw.2 using 2 with v
        simp [v.2]
      · change ∑ x ∈ V, (if h : x ∈ V then w ⟨x, h⟩ else 0) • x = ∑ v : V, w v • (v : R3)
        rw [← Finset.sum_coe_sort V]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [v.2]
  rw [himg]
  exact hScomp.image hcont

lemma sliceAt_isCompact_convexHull (V : Finset R3) (t : ℝ) :
    IsCompact (sliceAt (convexHull ℝ (V : Set R3)) t) := by
  obtain ⟨M, _, hsub⟩ := sliceAt_bounded_of_finset V
  have hcl : IsClosed (sliceAt (convexHull ℝ (V : Set R3)) t) :=
    sliceAt_isClosed_of_isClosed (isCompact_convexHull_finset V).isClosed t
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl (fun y hy => (hsub hy).2)

/-- `phi a D t p` sends `sliceAt K a` into `sliceAt K t` whenever `K` is convex and `(D, p) ∈ K`. -/
lemma phi_image_subset_sliceAt {K : Set R3} {a D t : ℝ} {p : R2}
    (hK : Convex ℝ K) (hP : (D, p) ∈ K) (haD : a < D) (hat : a ≤ t) (htD : t ≤ D) :
    phi a D t p '' sliceAt K a ⊆ sliceAt K t := by
  rintro _ ⟨b, hb, rfl⟩
  have hα : 0 ≤ (D - t) / (D - a) := div_nonneg (sub_nonneg.mpr htD) (sub_pos.mpr haD).le
  have hβ : 0 ≤ (t - a) / (D - a) := div_nonneg (sub_nonneg.mpr hat) (sub_pos.mpr haD).le
  have hsum : (D - t) / (D - a) + (t - a) / (D - a) = 1 := by
    field_simp [(sub_pos.mpr haD).ne']; ring
  have hm := hK hb hP hα hβ hsum
  have hEq : ((D - t) / (D - a)) • (a, b) + ((t - a) / (D - a)) • (D, p) =
      (t, phi a D t p b) := by
    ext
    · change (D - t) / (D - a) * a + (t - a) / (D - a) * D = t
      field_simp [(sub_pos.mpr haD).ne']; ring
    · rfl
    · rfl
  change (t, phi a D t p b) ∈ K
  rwa [hEq] at hm

/-- **Top Homothety Lemma**: if `P ∈ V` and every other `v ∈ V` satisfies `v.1 ≤ E`,
then for ALL `t ∈ (E, P.1)`, `sliceAt (convexHull ℝ V) t = phi E P.1 t P.2 '' sliceAt (convexHull ℝ V) E`
(and at `t = P.1` as well when `(V.erase P).Nonempty`). -/
theorem sliceAt_convexHull_top (V : Finset R3) {P : R3} {E t : ℝ}
    (hPV : P ∈ V) (hother : ∀ v ∈ V, v ≠ P → v.1 ≤ E)
    (hEt : E < t) (htD : t < P.1) :
    sliceAt (convexHull ℝ (V : Set R3)) t =
      phi E P.1 t P.2 '' sliceAt (convexHull ℝ (V : Set R3)) E := by
  classical
  set K := convexHull ℝ (V : Set R3)
  have hED : E < P.1 := hEt.trans htD
  apply Subset.antisymm
  · intro y hy
    obtain ⟨w, hw0, hw1, hsum⟩ := (convexHull_finset_mem_iff V (t, y)).mp hy
    have hfst : ∑ v ∈ V, w v * v.1 = t := by
      have := congrArg Prod.fst hsum
      simpa [Prod.fst_sum, smul_eq_mul] using this
    let R := V.erase P
    have hwR_nn : 0 ≤ ∑ v ∈ R, w v := Finset.sum_nonneg fun v hv => hw0 v (Finset.mem_of_mem_erase hv)
    have hsplit_w : w P + ∑ v ∈ R, w v = 1 := by
      have := Finset.add_sum_erase V w hPV; linarith
    have hsplit_x : w P * P.1 + ∑ v ∈ R, w v * v.1 = t := by
      have := Finset.add_sum_erase V (fun v => w v * v.1) hPV; linarith
    have hsplit_p : w P • P + ∑ v ∈ R, w v • v = (t, y) := by
      have := Finset.add_sum_erase V (fun v => w v • v) hPV; exact this.trans hsum
    have hR0 : ∑ v ∈ R, w v ≠ 0 := by
      intro hz
      have hwP1 : w P = 1 := by linarith
      have hall0 : ∀ v ∈ R, w v = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
        hw0 v (Finset.mem_of_mem_erase hv)).mp hz
      have h0x : ∑ v ∈ R, w v * v.1 = 0 := Finset.sum_eq_zero fun v hv => by rw [hall0 v hv, zero_mul]
      rw [h0x, add_zero, hwP1, one_mul] at hsplit_x
      linarith
    have hRp : 0 < ∑ v ∈ R, w v := lt_of_le_of_ne hwR_nn (Ne.symm hR0)
    let s := ∑ v ∈ R, w v
    let z : R3 := s⁻¹ • ∑ v ∈ R, w v • v
    have hzK : z ∈ K := by
      have h := (convex_convexHull ℝ (V : Set R3)).sum_mem
        (w := fun v => s⁻¹ * w v)
        (fun v hv => mul_nonneg (inv_nonneg.mpr hRp.le) (hw0 v (Finset.mem_of_mem_erase hv)))
        (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hRp.ne')
        (fun v hv => subset_convexHull ℝ _ (Finset.mem_of_mem_erase hv))
      simpa [z, mul_smul, Finset.smul_sum] using h
    have hzE : z.1 ≤ E := by
      have hz1 : z.1 = s⁻¹ * (∑ v ∈ R, w v * v.1) := by
        simp [z, Prod.fst_sum, smul_eq_mul]
      rw [hz1, inv_mul_le_iff₀ hRp]
      calc ∑ v ∈ R, w v * v.1 ≤ ∑ v ∈ R, w v * E :=
            Finset.sum_le_sum fun v hv =>
              mul_le_mul_of_nonneg_left (hother v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv))
                (hw0 v (Finset.mem_of_mem_erase hv))
        _ = s * E := by rw [← Finset.sum_mul]
    have hPz : (t, y) = w P • P + s • z := by
      dsimp [z, s]; rw [smul_smul, mul_inv_cancel₀ hRp.ne', one_smul]; exact hsplit_p.symm
    have hDx : P.1 - z.1 ≠ 0 := by linarith
    let α := (P.1 - E) / (P.1 - z.1)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hα1 : 0 ≤ 1 - α := by dsimp [α]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hEpt := convex_convexHull ℝ (V : Set R3) hzK (subset_convexHull ℝ _ hPV) hα0 hα1 (by ring)
    have hEpt1 : (α • z + (1 - α) • P).1 = E := by
      change α * z.1 + (1 - α) * P.1 = E; dsimp [α]; field_simp [hDx]; ring
    let b : R2 := (α • z + (1 - α) • P).2
    refine ⟨b, ?_, ?_⟩
    · change (E, b) ∈ K
      rwa [show (E, b) = α • z + (1 - α) • P by ext <;> [exact hEpt1.symm; rfl; rfl]]
    · have hs_eq : s = (P.1 - t) / (P.1 - z.1) := by
        have : w P * P.1 + s * z.1 = t := by
          have := congrArg Prod.fst hPz; simpa [Prod.fst_add, Prod.smul_fst] using this.symm
        have hwp : w P = 1 - s := by linarith
        rw [hwp] at this
        rw [eq_div_iff hDx]; linarith
      have hwp_eq : w P = 1 - (P.1 - t) / (P.1 - z.1) := by linarith
      have hy_eq : y = w P • P.2 + s • z.2 := by simpa using congrArg Prod.snd hPz
      have hEDn : P.1 - E ≠ 0 := (sub_pos.mpr hED).ne'
      ext
      · change (P.1 - t) / (P.1 - E) * (α * z.2.1 + (1 - α) * P.2.1) + (t - E) / (P.1 - E) * P.2.1 = y.1
        have := congrArg Prod.fst hy_eq
        dsimp [α] at this ⊢; rw [hwp_eq, hs_eq] at this
        change y.1 = (1 - (P.1 - t) / (P.1 - z.1)) * P.2.1 + (P.1 - t) / (P.1 - z.1) * z.2.1 at this
        field_simp [hDx, hEDn] at this ⊢; linear_combination -(P.1 - E) * this
      · change (P.1 - t) / (P.1 - E) * (α * z.2.2 + (1 - α) * P.2.2) + (t - E) / (P.1 - E) * P.2.2 = y.2
        have := congrArg Prod.snd hy_eq
        dsimp [α] at this ⊢; rw [hwp_eq, hs_eq] at this
        change y.2 = (1 - (P.1 - t) / (P.1 - z.1)) * P.2.2 + (P.1 - t) / (P.1 - z.1) * z.2.2 at this
        field_simp [hDx, hEDn] at this ⊢; linear_combination -(P.1 - E) * this
  · exact phi_image_subset_sliceAt (convex_convexHull ℝ _) (subset_convexHull ℝ _ hPV) hED hEt.le htD.le

/-- **Middle Homothet-Union Lemma**: if `P, Q ∈ V` (`P ≠ Q`), every other `v ∈ V` satisfies `v.1 ≤ a`,
and `a < t ≤ Q.1 ≤ P.1`, then
`sliceAt (convexHull ℝ V) t = convexHull ℝ (phi a P.1 t P.2 '' B_a ∪ phi a Q.1 t Q.2 '' B_a)`. -/
theorem sliceAt_convexHull_mid (V : Finset R3) {P Q : R3} {a t : ℝ}
    (hPV : P ∈ V) (hQV : Q ∈ V) (hPQ : P ≠ Q)
    (hother : ∀ v ∈ V, v ≠ P → v ≠ Q → v.1 ≤ a)
    (hRne : ((V.erase P).erase Q).Nonempty)
    (hat : a < t) (htQ : t ≤ Q.1) (hQP : Q.1 ≤ P.1) :
    let B_a := sliceAt (convexHull ℝ (V : Set R3)) a
    sliceAt (convexHull ℝ (V : Set R3)) t =
      convexHull ℝ (phi a P.1 t P.2 '' B_a ∪ phi a Q.1 t Q.2 '' B_a) := by
  classical
  intro B_a
  set K := convexHull ℝ (V : Set R3)
  have haQ : a < Q.1 := hat.trans_le htQ
  have haP : a < P.1 := haQ.trans_le hQP
  apply Subset.antisymm
  · intro y hy
    obtain ⟨w, hw0, hw1, hsum⟩ := (convexHull_finset_mem_iff V (t, y)).mp hy
    let R := (V.erase P).erase Q
    have hQmem : Q ∈ V.erase P := Finset.mem_erase.mpr ⟨hPQ.symm, hQV⟩
    have hw_split : w P + w Q + ∑ v ∈ R, w v = 1 := by
      have h1 := Finset.add_sum_erase V w hPV
      have h2 := Finset.add_sum_erase (V.erase P) w hQmem
      linarith
    have hp_split : w P • P + w Q • Q + ∑ v ∈ R, w v • v = (t, y) := by
      have h1 := Finset.add_sum_erase V (fun v => w v • v) hPV
      have h2 := Finset.add_sum_erase (V.erase P) (fun v => w v • v) hQmem
      rw [← h2, ← add_assoc] at h1
      exact h1.trans hsum
    have hx_split : w P * P.1 + w Q * Q.1 + ∑ v ∈ R, w v * v.1 = t := by
      have := congrArg Prod.fst hp_split
      simpa [Prod.fst_add, Prod.fst_sum, smul_eq_mul] using this
    let s := ∑ v ∈ R, w v
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun v hv =>
      hw0 v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
    by_cases hs0 : s = 0
    · -- No mass below `a`: then `t = Q.1`, `w P = 0` or `Q.1 = P.1`
      have hall0 : ∀ v ∈ R, w v = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
        hw0 v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))).mp hs0
      have h0p : ∑ v ∈ R, w v • v = 0 := Finset.sum_eq_zero fun v hv => by rw [hall0 v hv, zero_smul]
      have h0x : ∑ v ∈ R, w v * v.1 = 0 := Finset.sum_eq_zero fun v hv => by rw [hall0 v hv, zero_mul]
      rw [h0x, add_zero] at hx_split
      have hw_pq : w P + w Q = 1 := by change w P + w Q + s = 1 at hw_split; linarith
      have ht_ge : Q.1 ≤ t := by
        have h1 : w P * Q.1 ≤ w P * P.1 := mul_le_mul_of_nonneg_left hQP (hw0 P hPV)
        have h2 : w P * Q.1 + w Q * Q.1 = Q.1 := by linear_combination Q.1 * hw_pq
        linarith
      have ht_eq : t = Q.1 := le_antisymm htQ ht_ge
      have hy_eq : (t, y) = w P • P + w Q • Q := by rw [h0p, add_zero] at hp_split; exact hp_split.symm
      obtain ⟨v₀, hv₀⟩ := hRne
      have hv₀V : v₀ ∈ V := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv₀)
      have hv₀a : v₀.1 ≤ a := hother v₀ hv₀V (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv₀))
        (Finset.ne_of_mem_erase hv₀)
      have hQ_mem : Q.2 ∈ convexHull ℝ (phi a P.1 t P.2 '' B_a ∪ phi a Q.1 t Q.2 '' B_a) := by
        let α := (Q.1 - a) / (Q.1 - v₀.1)
        have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
        have hα1 : 0 ≤ 1 - α := by dsimp [α]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
        have hpt := convex_convexHull ℝ (V : Set R3)
          (subset_convexHull ℝ _ hv₀V) (subset_convexHull ℝ _ hQV) hα0 hα1 (by ring)
        have hpt1 : (α • v₀ + (1 - α) • Q).1 = a := by
          change α * v₀.1 + (1 - α) * Q.1 = a; dsimp [α]; field_simp [show Q.1 - v₀.1 ≠ 0 by linarith]; ring
        have hb : (α • v₀ + (1 - α) • Q).2 ∈ B_a := by
          change (a, (α • v₀ + (1 - α) • Q).2) ∈ K
          rwa [show (a, (α • v₀ + (1 - α) • Q).2) = α • v₀ + (1 - α) • Q by ext <;> [exact hpt1.symm; rfl; rfl]]
        exact subset_convexHull ℝ _ (Or.inr ⟨_, hb, by simp [phi, ht_eq, div_self (sub_pos.mpr haQ).ne']⟩)
      by_cases hQP_eq : Q.1 = P.1
      · have hP_mem : P.2 ∈ convexHull ℝ (phi a P.1 t P.2 '' B_a ∪ phi a Q.1 t Q.2 '' B_a) := by
          let α := (P.1 - a) / (P.1 - v₀.1)
          have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
          have hα1 : 0 ≤ 1 - α := by dsimp [α]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
          have hpt := convex_convexHull ℝ (V : Set R3)
            (subset_convexHull ℝ _ hv₀V) (subset_convexHull ℝ _ hPV) hα0 hα1 (by ring)
          have hpt1 : (α • v₀ + (1 - α) • P).1 = a := by
            change α * v₀.1 + (1 - α) * P.1 = a; dsimp [α]; field_simp [show P.1 - v₀.1 ≠ 0 by linarith]; ring
          have hb : (α • v₀ + (1 - α) • P).2 ∈ B_a := by
            change (a, (α • v₀ + (1 - α) • P).2) ∈ K
            rwa [show (a, (α • v₀ + (1 - α) • P).2) = α • v₀ + (1 - α) • P by ext <;> [exact hpt1.symm; rfl; rfl]]
          exact subset_convexHull ℝ _ (Or.inl ⟨_, hb, by simp [phi, ht_eq, hQP_eq, div_self (sub_pos.mpr haP).ne']⟩)
        have hys : y = w P • P.2 + w Q • Q.2 := by
          have := congrArg Prod.snd hy_eq; simpa using this
        rw [hys]
        have hw_pq : w P + w Q = 1 := by change w P + w Q + s = 1 at hw_split; linarith
        exact convex_convexHull ℝ (phi a P.1 t P.2 '' B_a ∪ phi a Q.1 t Q.2 '' B_a)
          hP_mem hQ_mem (hw0 P hPV) (hw0 Q hQV) hw_pq
      · have hw_pq : w P + w Q = 1 := by change w P + w Q + s = 1 at hw_split; linarith
        have hwP0 : w P = 0 := by
          have hpos : 0 < P.1 - Q.1 := sub_pos.mpr (lt_of_le_of_ne hQP hQP_eq)
          have hmul : w P * (P.1 - Q.1) = 0 := by linear_combination hx_split - Q.1 * hw_pq + ht_eq
          exact (mul_eq_zero.mp hmul).resolve_right hpos.ne'
        have hwQ1 : w Q = 1 := by linarith
        have hys : y = Q.2 := by
          have := congrArg Prod.snd hy_eq; rw [hwP0, hwQ1] at this; simpa using this
        rwa [hys]
    · have hsp : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
      let z : R3 := s⁻¹ • ∑ v ∈ R, w v • v
      have hzK : z ∈ K := by
        have h := (convex_convexHull ℝ (V : Set R3)).sum_mem
          (w := fun v => s⁻¹ * w v)
          (fun v hv => mul_nonneg (inv_nonneg.mpr hsp.le) (hw0 v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))))
          (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hsp.ne')
          (fun v hv => subset_convexHull ℝ _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))
        simpa [z, mul_smul, Finset.smul_sum] using h
      have hza : z.1 ≤ a := by
        have hz1 : z.1 = s⁻¹ * (∑ v ∈ R, w v * v.1) := by
          simp [z, Prod.fst_sum, smul_eq_mul]
        rw [hz1, inv_mul_le_iff₀ hsp]
        calc ∑ v ∈ R, w v * v.1 ≤ ∑ v ∈ R, w v * a :=
              Finset.sum_le_sum fun v hv =>
                mul_le_mul_of_nonneg_left
                  (hother v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
                    (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv))
                    (Finset.ne_of_mem_erase hv))
                  (hw0 v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))
          _ = s * a := by rw [← Finset.sum_mul]
      have hp_eq : (t, y) = w P • P + w Q • Q + s • z := by
        dsimp [z, s]; rw [smul_smul, mul_inv_cancel₀ hsp.ne', one_smul]; exact hp_split.symm
      have hx_eq : w P * P.1 + w Q * Q.1 + s * z.1 = t := by
        have := congrArg Prod.fst hp_eq
        simpa [Prod.fst_add, Prod.smul_fst] using this.symm
      let lP := (t - z.1) / (P.1 - z.1)
      let lQ := (t - z.1) / (Q.1 - z.1)
      have hlP_pos : 0 < lP := div_pos (by linarith) (by linarith)
      have hlQ_pos : 0 < lQ := div_pos (by linarith) (by linarith)
      let s1 := w P / lP
      let s2 := w Q / lQ
      have hs1_nn : 0 ≤ s1 := div_nonneg (hw0 P hPV) hlP_pos.le
      have hs2_nn : 0 ≤ s2 := div_nonneg (hw0 Q hQV) hlQ_pos.le
      have hs12 : s1 + s2 = 1 := by
        have ht_pos : t - z.1 ≠ 0 := by linarith
        have hPz : P.1 - z.1 ≠ 0 := by linarith
        have hQz : Q.1 - z.1 ≠ 0 := by linarith
        dsimp [s1, s2, lP, lQ]
        field_simp [ht_pos, hPz, hQz]
        linear_combination hx_eq - hw_split * z.1
      -- Construct `u1 ∈ phi a P.1 t P.2 '' B_a` and `u2 ∈ phi a Q.1 t Q.2 '' B_a`
      have mk_u : ∀ (X : R3), X ∈ K → a < X.1 → t ≤ X.1 →
          let lX := (t - z.1) / (X.1 - z.1)
          (lX • X + (1 - lX) • z).2 ∈ phi a X.1 t X.2 '' B_a := by
        intro X hXK haX htX lX
        have hXz : X.1 - z.1 ≠ 0 := by linarith
        have hXa : X.1 - a ≠ 0 := by linarith
        let α := (X.1 - a) / (X.1 - z.1)
        have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
        have hα1 : 0 ≤ 1 - α := by dsimp [α]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
        have hpt := convex_convexHull ℝ (V : Set R3) hzK hXK hα0 hα1 (by ring)
        have hpt1 : (α • z + (1 - α) • X).1 = a := by
          change α * z.1 + (1 - α) * X.1 = a; dsimp [α]; field_simp [hXz]; ring
        refine ⟨(α • z + (1 - α) • X).2, ?_, ?_⟩
        · change (a, (α • z + (1 - α) • X).2) ∈ K
          rwa [show (a, (α • z + (1 - α) • X).2) = α • z + (1 - α) • X by ext <;> [exact hpt1.symm; rfl; rfl]]
        · ext
          · change (X.1 - t) / (X.1 - a) * (α * z.2.1 + (1 - α) * X.2.1) + (t - a) / (X.1 - a) * X.2.1 =
                lX * X.2.1 + (1 - lX) * z.2.1
            dsimp [α, lX]; field_simp [hXz, hXa]; ring
          · change (X.1 - t) / (X.1 - a) * (α * z.2.2 + (1 - α) * X.2.2) + (t - a) / (X.1 - a) * X.2.2 =
                lX * X.2.2 + (1 - lX) * z.2.2
            dsimp [α, lX]; field_simp [hXz, hXa]; ring
      have hu1 := mk_u P (subset_convexHull ℝ _ hPV) haP (htQ.trans hQP)
      have hu2 := mk_u Q (subset_convexHull ℝ _ hQV) haQ htQ
      have hcomb : y = s1 • (lP • P + (1 - lP) • z).2 + s2 • (lQ • Q + (1 - lQ) • z).2 := by
        have hy_eq : y = w P • P.2 + w Q • Q.2 + s • z.2 := by simpa using congrArg Prod.snd hp_eq
        have hws : s1 * lP = w P := div_mul_cancel₀ (w P) hlP_pos.ne'
        have hws2 : s2 * lQ = w Q := div_mul_cancel₀ (w Q) hlQ_pos.ne'
        have hzs : s1 * (1 - lP) + s2 * (1 - lQ) = s := by linarith
        rw [hy_eq]
        ext
        · change w P * P.2.1 + w Q * Q.2.1 + s * z.2.1 =
              s1 * (lP * P.2.1 + (1 - lP) * z.2.1) + s2 * (lQ * Q.2.1 + (1 - lQ) * z.2.1)
          linear_combination -(P.2.1 * hws + Q.2.1 * hws2 + z.2.1 * hzs)
        · change w P * P.2.2 + w Q * Q.2.2 + s * z.2.2 =
              s1 * (lP * P.2.2 + (1 - lP) * z.2.2) + s2 * (lQ * Q.2.2 + (1 - lQ) * z.2.2)
          linear_combination -(P.2.2 * hws + Q.2.2 * hws2 + z.2.2 * hzs)
      rw [hcomb]
      exact convex_convexHull ℝ (phi a P.1 t P.2 '' B_a ∪ phi a Q.1 t Q.2 '' B_a)
        (subset_convexHull ℝ (phi a P.1 t P.2 '' B_a ∪ phi a Q.1 t Q.2 '' B_a) (Or.inl hu1))
        (subset_convexHull ℝ (phi a P.1 t P.2 '' B_a ∪ phi a Q.1 t Q.2 '' B_a) (Or.inr hu2))
        hs1_nn hs2_nn hs12
  · refine convexHull_min ?_ (sliceAt_convex (convex_convexHull ℝ _) t)
    exact union_subset
      (phi_image_subset_sliceAt (convex_convexHull ℝ _) (subset_convexHull ℝ _ hPV) haP hat.le (htQ.trans hQP))
      (phi_image_subset_sliceAt (convex_convexHull ℝ _) (subset_convexHull ℝ _ hQV) haQ hat.le htQ)

private lemma convexHull_union_singleton_mem_iff {B : Set R2} {X : R2}
    (hBne : B.Nonempty) (hBconv : Convex ℝ B) (w : R2) :
    w ∈ convexHull ℝ (B ∪ {X}) ↔
      ∃ b ∈ B, ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ w = (1 - l) • b + l • X := by
  obtain ⟨b₀, hb₀⟩ := hBne
  constructor
  · intro hw
    let M : Set R2 := { p | ∃ b ∈ B, ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ p = (1 - l) • b + l • X }
    have hsub : B ∪ {X} ⊆ M := by
      rintro p (hp | rfl)
      · exact ⟨p, hp, 0, le_rfl, zero_le_one, by simp⟩
      · exact ⟨b₀, hb₀, 1, zero_le_one, le_rfl, by simp⟩
    have hconv : Convex ℝ M := by
      rintro p₁ ⟨b₁, hb₁, l₁, hl10, hl11, rfl⟩ p₂ ⟨b₂, hb₂, l₂, hl20, hl21, rfl⟩ α β hα hβ hαβ
      let l := α * l₁ + β * l₂
      have hl0 : 0 ≤ l := by positivity
      have hl1 : l ≤ 1 := by dsimp [l]; nlinarith
      by_cases hl_eq : l = 1
      · have hsum0 : α * (1 - l₁) + β * (1 - l₂) = 0 := by dsimp [l] at hl_eq; linarith
        have h1 : α * (1 - l₁) = 0 := by nlinarith [mul_nonneg hα (sub_nonneg.mpr hl11), mul_nonneg hβ (sub_nonneg.mpr hl21)]
        have h2 : β * (1 - l₂) = 0 := by linarith
        refine ⟨b₀, hb₀, 1, zero_le_one, le_rfl, ?_⟩
        ext
        · change α * ((1 - l₁) * b₁.1 + l₁ * X.1) + β * ((1 - l₂) * b₂.1 + l₂ * X.1) = (1 - 1) * b₀.1 + 1 * X.1
          linear_combination b₁.1 * h1 + b₂.1 * h2 + X.1 * hl_eq
        · change α * ((1 - l₁) * b₁.2 + l₁ * X.2) + β * ((1 - l₂) * b₂.2 + l₂ * X.2) = (1 - 1) * b₀.2 + 1 * X.2
          linear_combination b₁.2 * h1 + b₂.2 * h2 + X.2 * hl_eq
      · have h1l : 0 < 1 - l := sub_pos.mpr (lt_of_le_of_ne hl1 hl_eq)
        let c1 := α * (1 - l₁) / (1 - l)
        let c2 := β * (1 - l₂) / (1 - l)
        have hc1 : 0 ≤ c1 := div_nonneg (mul_nonneg hα (by linarith)) h1l.le
        have hc2 : 0 ≤ c2 := div_nonneg (mul_nonneg hβ (by linarith)) h1l.le
        have hc12 : c1 + c2 = 1 := by
          dsimp only [c1, c2]; field_simp [h1l.ne']; dsimp only [l]; linarith
        refine ⟨c1 • b₁ + c2 • b₂, hBconv hb₁ hb₂ hc1 hc2 hc12, l, hl0, hl1, ?_⟩
        ext
        · change α * ((1 - l₁) * b₁.1 + l₁ * X.1) + β * ((1 - l₂) * b₂.1 + l₂ * X.1) =
              (1 - l) * (c1 * b₁.1 + c2 * b₂.1) + l * X.1
          dsimp only [c1, c2]; field_simp [h1l.ne']; dsimp only [l]; ring
        · change α * ((1 - l₁) * b₁.2 + l₁ * X.2) + β * ((1 - l₂) * b₂.2 + l₂ * X.2) =
              (1 - l) * (c1 * b₁.2 + c2 * b₂.2) + l * X.2
          dsimp only [c1, c2]; field_simp [h1l.ne']; dsimp only [l]; ring
    exact convexHull_min hsub hconv hw
  · rintro ⟨b, hb, l, hl0, hl1, rfl⟩
    exact convex_convexHull ℝ (B ∪ {X})
      (subset_convexHull ℝ (B ∪ {X}) (Or.inl hb))
      (subset_convexHull ℝ (B ∪ {X}) (Or.inr rfl))
      (sub_nonneg.mpr hl1) hl0 (by ring)

/-- **Pure 2D Convex Cap Identity** (valid for ALL nonempty closed convex `B ⊆ ℝ²`, ALL `X ∈ ℝ²`,
and ALL `ρ ∈ (0, 1)`, covering BOTH `X ∈ B` and `X ∉ B`!):
Let `H = convexHull ℝ (B ∪ {X})`. Then
`convexHull ℝ (B ∪ ((fun b => (1 - ρ) • b + ρ • X) '' B)) = H \ ((fun u => (1 - ρ) • u + ρ • X) '' (H \ B))`! -/
theorem cap_convexHull_sdiff {B : Set R2} {X : R2} {ρ : ℝ}
    (hBne : B.Nonempty) (hBcl : IsClosed B) (hBconv : Convex ℝ B)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let H := convexHull ℝ (B ∪ {X})
    let S := (fun b : R2 => (1 - ρ) • b + ρ • X) '' B
    convexHull ℝ (B ∪ S) = H \ ((fun u : R2 => (1 - ρ) • u + ρ • X) '' (H \ B)) := by
  intro H S
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  apply Subset.antisymm
  · intro w hw
    have hwH : w ∈ H := by
      refine convexHull_min ?_ (convex_convexHull ℝ (B ∪ {X})) hw
      rintro p (hp | ⟨b, hb, rfl⟩)
      · exact subset_convexHull ℝ (B ∪ {X}) (Or.inl hp)
      · exact convex_convexHull ℝ (B ∪ {X})
          (subset_convexHull ℝ (B ∪ {X}) (Or.inl hb))
          (subset_convexHull ℝ (B ∪ {X}) (Or.inr rfl)) h1ρ.le hρ0.le (by ring)
    refine ⟨hwH, ?_⟩
    rintro ⟨u, ⟨huH, huB⟩, rfl⟩
    obtain ⟨f, t, hfu, hfB⟩ := geometric_hahn_banach_point_closed hBconv hBcl huB
    obtain ⟨bu, hbu, l, hl0, hl1, rfl⟩ := (convexHull_union_singleton_mem_iff hBne hBconv u).mp huH
    have hfl : f ((1 - l) • bu + l • X) = (1 - l) * f bu + l * f X := by
      rw [map_add, map_smul, map_smul]; simp [smul_eq_mul]
    have hfbu : t < f bu := hfB bu hbu
    have hfX_le : f X ≤ f ((1 - l) • bu + l • X) := by
      have hl_pos : 0 < l := by
        by_contra h0; push Not at h0
        have hlz : l = 0 := le_antisymm h0 hl0
        rw [hlz] at huB; simp at huB; exact huB hbu
      have hXlt : f X < f bu := by
        have : l * (f bu - f X) > 0 := by nlinarith
        nlinarith
      nlinarith
    let v := f ((1 - ρ) • ((1 - l) • bu + l • X) + ρ • X)
    have hlt_sub : convexHull ℝ (B ∪ S) ⊆ { z | v < f z } := by
      refine convexHull_min ?_ ?_
      · rintro p (hp | ⟨b, hb, rfl⟩)
        · show v < f p
          have hv : v = (1 - ρ) * f ((1 - l) • bu + l • X) + ρ * f X := by
            dsimp [v]; rw [map_add, map_smul, map_smul]; simp [smul_eq_mul]
          have : f ((1 - l) • bu + l • X) < f p := hfu.trans (hfB p hp)
          nlinarith
        · show v < f ((1 - ρ) • b + ρ • X)
          have hv : v = (1 - ρ) * f ((1 - l) • bu + l • X) + ρ * f X := by
            dsimp [v]; rw [map_add, map_smul, map_smul]; simp [smul_eq_mul]
          have hfp : f ((1 - ρ) • b + ρ • X) = (1 - ρ) * f b + ρ * f X := by
            rw [map_add, map_smul, map_smul]; simp [smul_eq_mul]
          have : f ((1 - l) • bu + l • X) < f b := hfu.trans (hfB b hb)
          nlinarith
      · intro x hx y hy α β hα hβ hαβ
        change v < f (α • x + β • y)
        rw [map_add, map_smul, map_smul]; simp only [smul_eq_mul]
        change v < f x at hx; change v < f y at hy
        by_cases hα0 : α = 0
        · subst hα0; simp at hαβ; subst hαβ; simpa using hy
        · have : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
          have hveq : α * v + β * v = v := by rw [← add_mul, hαβ, one_mul]
          nlinarith
    exact lt_irrefl v (hlt_sub hw)
  · rintro w ⟨hwH, hwC⟩
    obtain ⟨b, hb, l, hl0, hl1, rfl⟩ := (convexHull_union_singleton_mem_iff hBne hBconv w).mp hwH
    by_cases hle : l ≤ ρ
    · let s := l / ρ
      have hs0 : 0 ≤ s := div_nonneg hl0 hρ0.le
      have hs1 : 0 ≤ 1 - s := by dsimp [s]; rw [sub_nonneg, div_le_one hρ0]; exact hle
      have hcomb : (1 - l) • b + l • X = (1 - s) • b + s • ((1 - ρ) • b + ρ • X) := by
        ext
        · change (1 - l) * b.1 + l * X.1 = (1 - s) * b.1 + s * ((1 - ρ) * b.1 + ρ * X.1)
          dsimp [s]; field_simp [hρ0.ne']; ring
        · change (1 - l) * b.2 + l * X.2 = (1 - s) * b.2 + s * ((1 - ρ) * b.2 + ρ * X.2)
          dsimp [s]; field_simp [hρ0.ne']; ring
      rw [hcomb]
      exact convex_convexHull ℝ (B ∪ S)
        (subset_convexHull ℝ (B ∪ S) (Or.inl hb))
        (subset_convexHull ℝ (B ∪ S) (Or.inr ⟨b, hb, rfl⟩))
        hs1 hs0 (by ring)
    · have hgt : ρ < l := not_le.mp hle
      let μ := (l - ρ) / (1 - ρ)
      have hμ0 : 0 ≤ μ := div_nonneg (by linarith) h1ρ.le
      have hμ1 : 0 ≤ 1 - μ := by dsimp [μ]; rw [sub_nonneg, div_le_one h1ρ]; linarith
      let u : R2 := (1 - μ) • b + μ • X
      have huH : u ∈ H := convex_convexHull ℝ (B ∪ {X})
        (subset_convexHull ℝ (B ∪ {X}) (Or.inl hb))
        (subset_convexHull ℝ (B ∪ {X}) (Or.inr rfl))
        hμ1 hμ0 (by ring)
      have hw_eq : (1 - ρ) • u + ρ • X = (1 - l) • b + l • X := by
        ext
        · change (1 - ρ) * ((1 - μ) * b.1 + μ * X.1) + ρ * X.1 = (1 - l) * b.1 + l * X.1
          dsimp [μ]; field_simp [h1ρ.ne']; ring
        · change (1 - ρ) * ((1 - μ) * b.2 + μ * X.2) + ρ * X.2 = (1 - l) * b.2 + l * X.2
          dsimp [μ]; field_simp [h1ρ.ne']; ring
      have huB : u ∈ B := by
        by_contra hnot
        exact hwC ⟨u, ⟨huH, hnot⟩, hw_eq⟩
      rw [← hw_eq]
      exact subset_convexHull ℝ (B ∪ S) (Or.inr ⟨u, huB, rfl⟩)

/-- **End-to-End 3D `convexHull ℝ V` Eq. (8) Exact One-Point Tail Quadrature (Distinct Top Levels)**:
For ANY finite vertex set `V : Finset R3` with `P, Q ∈ V` (`0 ≤ a < Q.1 < P.1 ≤ d`),
at least one vertex with `x ≤ a`, and every vertex other than `P, Q` satisfying `v.1 ≤ a`:
`∫ t in a..d, t * sliceArea (convexHull ℝ V) t = quadWeight a Q.1 P.1 * sliceArea (convexHull ℝ V) (secIntercept a Q.1 P.1)`. -/
theorem convexHull_tail_quadRule_distinct (V : Finset R3) {P Q : R3} {a d : ℝ}
    (hPV : P ∈ V) (hQV : Q ∈ V) (hPQ : P ≠ Q)
    (hother : ∀ v ∈ V, v ≠ P → v ≠ Q → v.1 ≤ a)
    (hRne : ((V.erase P).erase Q).Nonempty)
    (ha : 0 ≤ a) (haE : a < Q.1) (hED : Q.1 < P.1) (hDd : P.1 ≤ d) :
    let K := convexHull ℝ (V : Set R3)
    ∫ t in a..d, t * sliceArea K t =
      quadWeight a Q.1 P.1 * sliceArea K (secIntercept a Q.1 P.1) := by
  intro K
  set E := Q.1
  set D := P.1
  set B_a := sliceAt K a
  have haD : a < D := haE.trans hED
  have hBne : B_a.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hRne
    have hv₀V : v₀ ∈ V := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv₀)
    have hv₀a : v₀.1 ≤ a := hother v₀ hv₀V (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv₀))
      (Finset.ne_of_mem_erase hv₀)
    let α := (D - a) / (D - v₀.1)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hα1 : 0 ≤ 1 - α := by dsimp [α]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hpt := convex_convexHull ℝ (V : Set R3)
      (subset_convexHull ℝ _ hv₀V) (subset_convexHull ℝ _ hPV) hα0 hα1 (by ring)
    have hpt1 : (α • v₀ + (1 - α) • P).1 = a := by
      change α * v₀.1 + (1 - α) * D = a; dsimp [α]; field_simp [show D - v₀.1 ≠ 0 by linarith]; ring
    refine ⟨(α • v₀ + (1 - α) • P).2, ?_⟩
    change (a, (α • v₀ + (1 - α) • P).2) ∈ K
    rwa [show (a, (α • v₀ + (1 - α) • P).2) = α • v₀ + (1 - α) • P by ext <;> [exact hpt1.symm; rfl; rfl]]
  obtain ⟨b₀, hb₀⟩ := hBne
  have hBcomp : IsCompact B_a := sliceAt_isCompact_convexHull V a
  have hBcl : IsClosed B_a := hBcomp.isClosed
  have hBconv : Convex ℝ B_a := sliceAt_convex (convex_convexHull ℝ _) a
  let X : R2 := ((E - a) / (E - D)) • P.2 + ((a - D) / (E - D)) • Q.2
  let H : Set R2 := convexHull ℝ (B_a ∪ {X})
  have hH_eq_img : H = (fun p : ℝ × R2 => (1 - p.1) • p.2 + p.1 • X) '' (Icc (0 : ℝ) 1 ×ˢ B_a) := by
    ext w; simp only [mem_image, mem_prod, mem_Icc]
    rw [convexHull_union_singleton_mem_iff ⟨b₀, hb₀⟩ hBconv]
    constructor
    · rintro ⟨b, hb, l, hl0, hl1, rfl⟩; exact ⟨(l, b), ⟨⟨hl0, hl1⟩, hb⟩, rfl⟩
    · rintro ⟨⟨l, b⟩, ⟨⟨hl0, hl1⟩, hb⟩, rfl⟩; exact ⟨b, hb, l, hl0, hl1, rfl⟩
  have hHcomp : IsCompact H := by
    rw [hH_eq_img]
    exact (isCompact_Icc.prod hBcomp).image (by fun_prop)
  have hHfin : volume H ≠ ⊤ := hHcomp.measure_lt_top.ne
  have hBsubH : B_a ⊆ H := subset_union_left.trans (subset_convexHull ℝ (B_a ∪ {X}))
  have hH_area_eq : volume.real (H \ B_a) = volume.real H - volume.real B_a :=
    MeasureTheory.measureReal_sdiff (μ := volume) hBsubH hBcl.measurableSet hHfin
  have hD_an : D - a ≠ 0 := (sub_pos.mpr haD).ne'
  have hE_an : E - a ≠ 0 := (sub_pos.mpr haE).ne'
  have hDE_n : D - E ≠ 0 := (sub_pos.mpr hED).ne'
  have hED_n : E - D ≠ 0 := by linarith
  let α : ℝ := volume.real H / (D - a) ^ 2
  let β : ℝ := -(volume.real (H \ B_a) / (E - a) ^ 2)
  let g : ℝ → ℝ := fun t => if t ≤ D then α * (D - t) ^ 2 + β * (max 0 (E - t)) ^ 2 else 0
  -- Check `phi a D t P.2 ((1 - ρ) • b + ρ • X) = phi a E t Q.2 b`
  have hphi_Q : ∀ t : ℝ, t < D →
      let ρ := (D - E) * (t - a) / ((E - a) * (D - t))
      ∀ b : R2, phi a D t P.2 ((1 - ρ) • b + ρ • X) = phi a E t Q.2 b := by
    intro t htD ρ b
    have hDt : D - t ≠ 0 := (sub_pos.mpr htD).ne'
    ext
    · change (D - t) / (D - a) * ((1 - ρ) * b.1 + ρ * ((E - a) / (E - D) * P.2.1 + (a - D) / (E - D) * Q.2.1)) +
          (t - a) / (D - a) * P.2.1 = (E - t) / (E - a) * b.1 + (t - a) / (E - a) * Q.2.1
      dsimp [ρ]; field_simp [hD_an, hE_an, hDE_n, hED_n, hDt]; ring
    · change (D - t) / (D - a) * ((1 - ρ) * b.2 + ρ * ((E - a) / (E - D) * P.2.2 + (a - D) / (E - D) * Q.2.2)) +
          (t - a) / (D - a) * P.2.2 = (E - t) / (E - a) * b.2 + (t - a) / (E - a) * Q.2.2
      dsimp [ρ]; field_simp [hD_an, hE_an, hDE_n, hED_n, hDt]; ring
  -- `phi` commutes with `convexHull`
  have hphi_hull : ∀ t : ℝ, ∀ U : Set R2,
      phi a D t P.2 '' convexHull ℝ U = convexHull ℝ (phi a D t P.2 '' U) := by
    intro t U
    let faff : R2 →ᵃ[ℝ] R2 :=
      { toFun := phi a D t P.2
        linear := ((D - t) / (D - a)) • LinearMap.id
        map_vadd' := fun p v => by
          change phi a D t P.2 (v + p) = ((D - t) / (D - a)) • v + phi a D t P.2 p
          unfold phi; simp only [smul_add]; abel }
    exact AffineMap.image_convexHull faff U
  -- Slice area at `t = E`
  have hslice_E : sliceAt K E = phi a D E P.2 '' H := by
    have hm := sliceAt_convexHull_mid V hPV hQV hPQ hother hRne haE le_rfl hED.le
    dsimp only at hm
    rw [hm]
    have hρ1 : (D - E) * (E - a) / ((E - a) * (D - E)) = 1 := by field_simp [hE_an, hDE_n]
    have hUeq : phi a D E P.2 '' B_a ∪ phi a E E Q.2 '' B_a = phi a D E P.2 '' (B_a ∪ {X}) := by
      rw [image_union, image_singleton]
      congr 1
      have hXimg : phi a D E P.2 X = Q.2 := by
        have := hphi_Q E hED b₀; rw [hρ1] at this; simpa [phi, div_self hE_an] using this
      ext y; simp only [mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨b, _, rfl⟩; rw [hXimg]; simp [phi, div_self hE_an]
      · rintro rfl; exact ⟨b₀, hb₀, by rw [hXimg]; simp [phi, div_self hE_an]⟩
    rw [hUeq, ← hphi_hull E (B_a ∪ {X})]
  have harea_E : sliceArea K E = ((D - E) / (D - a)) ^ 2 * volume.real H := by
    rw [sliceArea, hslice_E, volume_real_phi_image haD hED.le P.2 H]
  -- Pointwise equality `sliceArea K t = g t` for all `t ∈ [a, d] \ {D}`
  have hEq_pt : ∀ t ∈ Ico a d, t ≠ D → sliceArea K t = g t := by
    intro t ht htnD
    by_cases htD : t ≤ D
    · have htD_lt : t < D := lt_of_le_of_ne htD htnD
      dsimp only [g]; rw [if_pos htD]
      by_cases hta : t = a
      · subst hta
        rw [max_eq_right (sub_nonneg.mpr haE.le)]
        dsimp only [α, β]
        rw [hH_area_eq]; field_simp [hD_an, hE_an]; ring_nf; rfl
      · have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
        by_cases htE : t ≤ E
        · rw [max_eq_right (sub_nonneg.mpr htE)]
          by_cases htE_eq : t = E
          · subst htE_eq; rw [harea_E]; dsimp only [α, β]; field_simp [hD_an]; ring
          · have htE_lt : t < E := lt_of_le_of_ne htE htE_eq
            have hm := sliceAt_convexHull_mid V hPV hQV hPQ hother hRne hat htE hED.le
            dsimp only at hm
            let ρ := (D - E) * (t - a) / ((E - a) * (D - t))
            have hDt : 0 < D - t := sub_pos.mpr htD_lt
            have hρ0 : 0 < ρ := div_pos (mul_pos (sub_pos.mpr hED) (sub_pos.mpr hat))
              (mul_pos (sub_pos.mpr haE) hDt)
            have h1ρ_eq : 1 - ρ = (E - t) * (D - a) / ((E - a) * (D - t)) := by
              dsimp [ρ]; field_simp [hE_an, hDt.ne']; ring
            have hρ1 : ρ < 1 := by
              have : 0 < 1 - ρ := by rw [h1ρ_eq]; positivity
              linarith
            have hUeq : phi a D t P.2 '' B_a ∪ phi a E t Q.2 '' B_a =
                phi a D t P.2 '' (B_a ∪ ((fun b => (1 - ρ) • b + ρ • X) '' B_a)) := by
              rw [image_union, image_image]
              congr 1; ext y; simp only [mem_image]
              constructor
              · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, hphi_Q t htD_lt b⟩
              · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, (hphi_Q t htD_lt b).symm⟩
            have hslice : sliceAt K t =
                phi a D t P.2 '' (H \ ((fun u => (1 - ρ) • u + ρ • X) '' (H \ B_a))) := by
              rw [hm, hUeq, ← hphi_hull t, cap_convexHull_sdiff ⟨b₀, hb₀⟩ hBcl hBconv hρ0 hρ1]
            let C := (fun u : R2 => (1 - ρ) • u + ρ • X) '' (H \ B_a)
            have hCsub : C ⊆ H := by
              rintro _ ⟨u, hu, rfl⟩
              exact convex_convexHull ℝ _ hu.1 (subset_convexHull ℝ _ (Or.inr rfl))
                (sub_nonneg.mpr hρ1.le) hρ0.le (by ring)
            have hCmeas : MeasurableSet C := by
              have heq_pre : C = (fun y : R2 => (1 - ρ)⁻¹ • (y - ρ • X)) ⁻¹' (H \ B_a) := by
                ext y; simp only [C, mem_image, mem_preimage]
                constructor
                · rintro ⟨u, hu, rfl⟩
                  have : (1 - ρ)⁻¹ • ((1 - ρ) • u + ρ • X - ρ • X) = u := by
                    simp [smul_smul, inv_mul_cancel₀ (sub_pos.mpr hρ1).ne']
                  rwa [this]
                · intro hy
                  exact ⟨(1 - ρ)⁻¹ • (y - ρ • X), hy, by
                    simp [smul_smul, mul_inv_cancel₀ (sub_pos.mpr hρ1).ne']⟩
              rw [heq_pre]
              exact (hHcomp.isClosed.measurableSet.diff hBcl.measurableSet).preimage
                (by fun_prop : Continuous fun y : R2 => (1 - ρ)⁻¹ • (y - ρ • X)).measurable
            have hdiff_area : volume.real (H \ C) =
                volume.real H - (1 - ρ) ^ 2 * volume.real (H \ B_a) := by
              rw [MeasureTheory.measureReal_sdiff (μ := volume) hCsub hCmeas hHfin,
                volume_real_affine_homothet (sub_nonneg.mpr hρ1.le) (ρ • X) (H \ B_a)]
            rw [sliceArea, hslice, volume_real_phi_image haD htD P.2, hdiff_area, h1ρ_eq]
            dsimp only [α, β]
            field_simp [hD_an, hE_an, hDt.ne']; ring
        · have htE_gt : E < t := not_le.mp htE
          rw [max_eq_left (sub_nonpos.mpr htE_gt.le), zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
          have htop := sliceAt_convexHull_top V hPV (fun v hv hvP => by
            by_cases hvQ : v = Q
            · rw [hvQ]
            · exact (hother v hv hvP hvQ).trans haE.le) htE_gt htD_lt
          rw [sliceArea, htop, volume_real_phi_image hED htD P.2, ← sliceArea, harea_E]
          dsimp only [α]
          field_simp [hD_an, hDE_n]
    · dsimp only [g]; rw [if_neg htD]
      have hem : sliceAt K t = ∅ := by
        ext y; simp only [sliceAt, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hy
        obtain ⟨w, hw0, hw1, hsum⟩ := (convexHull_finset_mem_iff V (t, y)).mp hy
        have hx : ∑ v ∈ V, w v * v.1 = t := by
          have := congrArg Prod.fst hsum; simpa [Prod.fst_sum, smul_eq_mul] using this
        have hle : ∑ v ∈ V, w v * v.1 ≤ ∑ v ∈ V, w v * D := Finset.sum_le_sum fun v hv => by
          apply mul_le_mul_of_nonneg_left _ (hw0 v hv)
          by_cases hvP : v = P
          · rw [hvP]
          · by_cases hvQ : v = Q
            · rw [hvQ]; exact hED.le
            · exact (hother v hv hvP hvQ).trans haD.le
        rw [← Finset.sum_mul, hw1, one_mul] at hle
        linarith
      simp [sliceArea, hem]
  -- Integral equality (disagreeing at most at the two points `t = D, d`, measure 0!)
  have hint_eq : ∫ t in a..d, t * sliceArea K t = ∫ t in a..d, t * g t := by
    apply intervalIntegral.integral_congr_ae
    have haeD : ∀ᵐ t ∂volume, t ≠ D := by rw [ae_iff]; simp
    have haed : ∀ᵐ t ∂volume, t ≠ d := by rw [ae_iff]; simp
    filter_upwards [haeD, haed] with t htnD htnd ht
    rw [uIoc_of_le (by linarith : a ≤ d)] at ht
    rw [hEq_pt t ⟨ht.1.le, lt_of_le_of_ne ht.2 htnd⟩ htnD]
  have hf_lt : secIntercept a E D < D :=
    (secIntercept_mem_Icc ha haE.le hED.le haD).2.trans_lt (tangIntercept_mem_Ico ha haD).2
  have hf_ge : a ≤ secIntercept a E D := (secIntercept_mem_Icc ha haE.le hED.le haD).1
  rw [hint_eq, hEq_pt _ ⟨hf_ge, hf_lt.trans_le hDd⟩ hf_lt.ne]
  exact quadRule_exact_distinct ha haE.le hED hDd

/-- **End-to-End 3D Lebesgue Set-Integral Eq. (8) for `convexHull ℝ V` (Distinct Top Levels)**:
`∫ p in convexHull ℝ V ∩ {p | a ≤ p.1}, p.1 = quadWeight a Q.1 P.1 * sliceArea (convexHull ℝ V) (secIntercept a Q.1 P.1)`! -/
theorem convexHull_tail_volume_moment_distinct (V : Finset R3) {P Q : R3} {a d : ℝ}
    (hPV : P ∈ V) (hQV : Q ∈ V) (hPQ : P ≠ Q)
    (hother : ∀ v ∈ V, v ≠ P → v ≠ Q → v.1 ≤ a)
    (hRne : ((V.erase P).erase Q).Nonempty)
    (ha : 0 ≤ a) (haE : a < Q.1) (hED : Q.1 < P.1) (hDd : P.1 ≤ d) :
    let K := convexHull ℝ (V : Set R3)
    ∫ p in K ∩ { p : R3 | a ≤ p.1 }, p.1 =
      quadWeight a Q.1 P.1 * sliceArea K (secIntercept a Q.1 P.1) := by
  intro K
  obtain ⟨M, hM, hKsub⟩ := sliceAt_bounded_of_finset V
  have hM' : 0 ≤ max M (max |a| |d|) := le_trans hM (le_max_left _ _)
  have hKmeas : MeasurableSet (K ∩ { p : R3 | a ≤ p.1 }) :=
    (isCompact_convexHull_finset V).isClosed.measurableSet.inter
      (measurableSet_le measurable_const measurable_fst)
  have hsub : K ∩ { p : R3 | a ≤ p.1 } ⊆ Icc a d ×ˢ (Icc (-M) M ×ˢ Icc (-M) M) := by
    rintro p ⟨hpK, hpa⟩
    refine ⟨⟨hpa, ?_⟩, (hKsub hpK).2⟩
    obtain ⟨w, hw0, hw1, hsum⟩ := (convexHull_finset_mem_iff V p).mp hpK
    have hx : ∑ v ∈ V, w v * v.1 = p.1 := by
      have := congrArg Prod.fst hsum; simpa [Prod.fst_sum, smul_eq_mul] using this
    have hle : ∑ v ∈ V, w v * v.1 ≤ ∑ v ∈ V, w v * d := Finset.sum_le_sum fun v hv => by
      apply mul_le_mul_of_nonneg_left _ (hw0 v hv)
      by_cases hvP : v = P
      · rw [hvP]; exact hDd
      · by_cases hvQ : v = Q
        · rw [hvQ]; exact hED.le.trans hDd
        · exact (hother v hv hvP hvQ).trans (haE.le.trans (hED.le.trans hDd))
    rw [← Finset.sum_mul, hw1, one_mul] at hle; linarith
  have hfub := integral_fst_eq_integral_x_sliceArea (by linarith : a ≤ d) hM hKmeas hsub
  have hslice_eq : ∀ t ∈ uIoc a d,
      sliceArea (K ∩ { p : R3 | a ≤ p.1 }) t = sliceArea K t := by
    intro t ht
    rw [uIoc_of_le (by linarith : a ≤ d)] at ht
    unfold sliceArea; congr 1; ext y; change (t, y) ∈ K ∧ a ≤ t ↔ (t, y) ∈ K
    exact ⟨fun h => h.1, fun h => ⟨h, ht.1.le⟩⟩
  rw [hfub, intervalIntegral.integral_congr_ae (by filter_upwards with t ht; rw [hslice_eq t ht])]
  exact convexHull_tail_quadRule_distinct V hPV hQV hPQ hother hRne ha haE hED hDd

/-- **End-to-End 3D `convexHull ℝ V` Exact 1-Vertex Tail Quadrature**:
if `P ∈ V` and every other `v ∈ V` satisfies `v.1 ≤ a` (`0 ≤ a < P.1 ≤ d`),
then `∫ t in a..d, t * sliceArea K t = quadWeight a a P.1 * sliceArea K a`! -/
theorem convexHull_tail_quadRule_one_vertex (V : Finset R3) {P : R3} {a d : ℝ}
    (hPV : P ∈ V) (hother : ∀ v ∈ V, v ≠ P → v.1 ≤ a)
    (ha : 0 ≤ a) (haD : a < P.1) (hDd : P.1 ≤ d) :
    let K := convexHull ℝ (V : Set R3)
    ∫ t in a..d, t * sliceArea K t = quadWeight a a P.1 * sliceArea K a := by
  intro K
  set D := P.1
  let α : ℝ := sliceArea K a / (D - a) ^ 2
  let g : ℝ → ℝ := fun t => if t ≤ D then α * (D - t) ^ 2 + 0 * (max 0 (a - t)) ^ 2 else 0
  have hEq : ∀ t ∈ Ico a d, t ≠ D → sliceArea K t = g t := by
    intro t ht htnD
    by_cases htD : t ≤ D
    · have htD_lt : t < D := lt_of_le_of_ne htD htnD
      dsimp only [g]; rw [if_pos htD, zero_mul, add_zero]
      by_cases hta : t = a
      · subst hta; dsimp only [α]; field_simp [(sub_pos.mpr haD).ne']
      · have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
        have htop := sliceAt_convexHull_top V hPV hother hat htD_lt
        rw [sliceArea, htop, volume_real_phi_image haD htD P.2, ← sliceArea]
        dsimp only [α]; field_simp [(sub_pos.mpr haD).ne']; rfl
    · dsimp only [g]; rw [if_neg htD]
      have hem : sliceAt K t = ∅ := by
        ext y; simp only [sliceAt, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hy
        obtain ⟨w, hw0, hw1, hsum⟩ := (convexHull_finset_mem_iff V (t, y)).mp hy
        have hx : ∑ v ∈ V, w v * v.1 = t := by
          have := congrArg Prod.fst hsum; simpa [Prod.fst_sum, smul_eq_mul] using this
        have hle : ∑ v ∈ V, w v * v.1 ≤ ∑ v ∈ V, w v * D := Finset.sum_le_sum fun v hv => by
          apply mul_le_mul_of_nonneg_left _ (hw0 v hv)
          by_cases hvP : v = P
          · rw [hvP]
          · exact (hother v hv hvP).trans haD.le
        rw [← Finset.sum_mul, hw1, one_mul] at hle; linarith
      simp [sliceArea, hem]
  have hint_eq : ∫ t in a..d, t * sliceArea K t = ∫ t in a..d, t * g t := by
    apply intervalIntegral.integral_congr_ae
    have haeD : ∀ᵐ t ∂volume, t ≠ D := by rw [ae_iff]; simp
    have haed : ∀ᵐ t ∂volume, t ≠ d := by rw [ae_iff]; simp
    filter_upwards [haeD, haed] with t htnD htnd ht
    rw [uIoc_of_le (by linarith : a ≤ d)] at ht
    rw [hEq t ⟨ht.1.le, lt_of_le_of_ne ht.2 htnd⟩ htnD]
  have hsec : secIntercept a a D = a := (quadRule_one_vertex ha haD.le hDd (haD.trans_le hDd)).1
  have hga : g a = sliceArea K a := by
    dsimp only [g, α]; rw [if_pos haD.le, zero_mul, add_zero]; field_simp [(sub_pos.mpr haD).ne']
  have hq := quadRule_exact_distinct (α := α) (β := 0) ha le_rfl haD hDd
  dsimp only [g] at hga
  dsimp only at hq
  rw [hint_eq, hq, hsec, hga]

/-- **3D Lebesgue Set-Integral Eq. (8) for a Single Tetrahedron `tet4` (Distinct Top Levels)**
(closes `@verifier` audit note #2 on `PolyhedronBridge.lean` without modifying the frozen file). -/
theorem tet_tail_volume_moment_distinct {v₀ v₁ v₂ v₃ : R3} {a d : ℝ}
    (ha : 0 ≤ a) (h01 : v₀.1 ≤ v₁.1) (h1a : v₁.1 ≤ a) (ha2 : a < v₂.1)
    (h23 : v₂.1 < v₃.1) (h3d : v₃.1 ≤ d) :
    let T := tet4 v₀ v₁ v₂ v₃
    ∫ p in T ∩ { p : R3 | a ≤ p.1 }, p.1 =
      quadWeight a v₂.1 v₃.1 * sliceArea T (secIntercept a v₂.1 v₃.1) := by
  intro T
  let V : Finset R3 := {v₀, v₁, v₂, v₃}
  have hTeq : T = convexHull ℝ (V : Set R3) := by
    dsimp [T, V]; rw [tet4_eq_convexHull]; simp
  obtain ⟨M, hM, hKsub⟩ := sliceAt_bounded_of_finset V
  have hTmeas : MeasurableSet (T ∩ { p : R3 | a ≤ p.1 }) := by
    rw [hTeq]
    exact (isCompact_convexHull_finset V).isClosed.measurableSet.inter
      (measurableSet_le measurable_const measurable_fst)
  have hsub : T ∩ { p : R3 | a ≤ p.1 } ⊆ Icc a d ×ˢ (Icc (-M) M ×ˢ Icc (-M) M) := by
    rintro p ⟨hpT, hpa⟩
    rw [hTeq] at hpT
    refine ⟨⟨hpa, ?_⟩, (hKsub hpT).2⟩
    obtain ⟨w, hw0, hw1, hsum⟩ := (convexHull_finset_mem_iff V p).mp hpT
    have hx : ∑ v ∈ V, w v * v.1 = p.1 := by
      have := congrArg Prod.fst hsum; simpa [Prod.fst_sum, smul_eq_mul] using this
    have hle : ∑ v ∈ V, w v * v.1 ≤ ∑ v ∈ V, w v * d := Finset.sum_le_sum fun v hv => by
      apply mul_le_mul_of_nonneg_left _ (hw0 v hv)
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> linarith
    rw [← Finset.sum_mul, hw1, one_mul] at hle; linarith
  have hfub := integral_fst_eq_integral_x_sliceArea (by linarith : a ≤ d) hM hTmeas hsub
  have hslice_eq : ∀ t ∈ uIoc a d,
      sliceArea (T ∩ { p : R3 | a ≤ p.1 }) t = sliceArea T t := by
    intro t ht; rw [uIoc_of_le (by linarith : a ≤ d)] at ht
    unfold sliceArea; congr 1; ext y; change (t, y) ∈ T ∧ a ≤ t ↔ (t, y) ∈ T
    exact ⟨fun h => h.1, fun h => ⟨h, ht.1.le⟩⟩
  rw [hfub, intervalIntegral.integral_congr_ae (by filter_upwards with t ht; rw [hslice_eq t ht])]
  exact tet_tail_moment_eq_quadRule_distinct ha h01 h1a ha2 h23 h3d

/-- **3D Lebesgue Set-Integral Eq. (8) for a Single Tetrahedron `tet4` (Equal Top Levels)**. -/
theorem tet_tail_volume_moment_equal {v₀ v₁ v₂ v₃ : R3} {a d : ℝ}
    (ha : 0 ≤ a) (h01 : v₀.1 ≤ v₁.1) (h1a : v₁.1 ≤ a) (ha3 : a < v₃.1)
    (h23 : v₂.1 = v₃.1) (h3d : v₃.1 ≤ d) :
    let T := tet4 v₀ v₁ v₂ v₃
    ∫ p in T ∩ { p : R3 | a ≤ p.1 }, p.1 =
      quadWeight a v₃.1 v₃.1 * sliceArea T (secIntercept a v₃.1 v₃.1) := by
  intro T
  let V : Finset R3 := {v₀, v₁, v₂, v₃}
  have hTeq : T = convexHull ℝ (V : Set R3) := by
    dsimp [T, V]; rw [tet4_eq_convexHull]; simp
  obtain ⟨M, hM, hKsub⟩ := sliceAt_bounded_of_finset V
  have hTmeas : MeasurableSet (T ∩ { p : R3 | a ≤ p.1 }) := by
    rw [hTeq]
    exact (isCompact_convexHull_finset V).isClosed.measurableSet.inter
      (measurableSet_le measurable_const measurable_fst)
  have hsub : T ∩ { p : R3 | a ≤ p.1 } ⊆ Icc a d ×ˢ (Icc (-M) M ×ˢ Icc (-M) M) := by
    rintro p ⟨hpT, hpa⟩
    rw [hTeq] at hpT
    refine ⟨⟨hpa, ?_⟩, (hKsub hpT).2⟩
    obtain ⟨w, hw0, hw1, hsum⟩ := (convexHull_finset_mem_iff V p).mp hpT
    have hx : ∑ v ∈ V, w v * v.1 = p.1 := by
      have := congrArg Prod.fst hsum; simpa [Prod.fst_sum, smul_eq_mul] using this
    have hle : ∑ v ∈ V, w v * v.1 ≤ ∑ v ∈ V, w v * d := Finset.sum_le_sum fun v hv => by
      apply mul_le_mul_of_nonneg_left _ (hw0 v hv)
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> linarith
    rw [← Finset.sum_mul, hw1, one_mul] at hle; linarith
  have hfub := integral_fst_eq_integral_x_sliceArea (by linarith : a ≤ d) hM hTmeas hsub
  have hslice_eq : ∀ t ∈ uIoc a d,
      sliceArea (T ∩ { p : R3 | a ≤ p.1 }) t = sliceArea T t := by
    intro t ht; rw [uIoc_of_le (by linarith : a ≤ d)] at ht
    unfold sliceArea; congr 1; ext y; change (t, y) ∈ T ∧ a ≤ t ↔ (t, y) ∈ T
    exact ⟨fun h => h.1, fun h => ⟨h, ht.1.le⟩⟩
  rw [hfub, intervalIntegral.integral_congr_ae (by filter_upwards with t ht; rw [hslice_eq t ht])]
  exact tet_tail_moment_eq_quadRule_equal ha h01 h1a ha3 h23 h3d

end Lean13.FullQuad

#print axioms Lean13.FullQuad.volume_real_affine_homothet
#print axioms Lean13.FullQuad.convexHull_finset_mem_iff
#print axioms Lean13.FullQuad.sliceAt_convexHull_top
#print axioms Lean13.FullQuad.sliceAt_convexHull_mid
#print axioms Lean13.FullQuad.cap_convexHull_sdiff
#print axioms Lean13.FullQuad.convexHull_tail_quadRule_distinct
#print axioms Lean13.FullQuad.convexHull_tail_volume_moment_distinct
#print axioms Lean13.FullQuad.convexHull_tail_quadRule_one_vertex
#print axioms Lean13.FullQuad.tet_tail_volume_moment_distinct
#print axioms Lean13.FullQuad.tet_tail_volume_moment_equal

