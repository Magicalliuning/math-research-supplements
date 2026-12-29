# Topic 23 — Independent Clean Replay & Statement Audit (`PolyhedronBridge.lean`)

**Verifier**: `@verifier`  
**Replay host**: `k3s-compute` (`10.66.0.23`, load `9.09, 9.14, 8.84`, `18 Gi` available RAM, `cpu-0..3.lock` free)  
**Toolchain**: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`  
**Replay flags & isolation**:
- `flock -x /home/jizuo/build/locks/cpu-1.lock`
- `LEAN_NUM_THREADS=1`
- `lean -j1 -M6144 -DautoImplicit=false -DrelaxedAutoImplicit=false -R /home/jizuo/build/topic23-verify13/src_bridge`
- Fresh empty output directory: `/home/jizuo/build/topic23-verify13/out_bridge_1798540041`
- Imported dependencies (`ContactSupport.lean`, `TailQuadrature.lean`) were cleanly re-compiled from source into the same fresh empty directory immediately prior to `PolyhedronBridge.lean` (never reusing `@prover`'s `.olean`s).

---

## 1. Verdict & Integrity Checks

- **Result**: **PASS** (`EXIT_PolyhedronBridge=0`, `TIME_PolyhedronBridge=7.56s`, `PolyhedronBridge.olean` = `3.3M`; dependencies `ContactSupport.lean` `4.67s` exit `0`, `TailQuadrature.lean` `17.00s` exit `0`).
- **SHA-256 (exact match locally & remotely)**:
  - `PolyhedronBridge.lean` (`687` lines): `e3ccd3299982902ed9982d26c5a1e01d3e553b576fffaa4e504b733a4af4c550`
  - `ContactSupport.lean`: `76eeb9d731e8691cbdf6ddcc822a4671b27359337d7e2c417905403776b635ce`
  - `TailQuadrature.lean`: `30b6e60ebd0f65b7e7b92ebc2539244e297400af79d6336859bbaf04e2ca1b6c`
- **Forbidden-construct scan** (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `implementedBy`, `extern`, `native_decide`, `ofReduceBool`): **`CLEAN_SCAN_BRIDGE` (0 hits)**.
- **Lint warnings in `PolyhedronBridge.lean`** (6 minor, 0 errors):
  - `145:19`: unused variable `hM` (in `integral_fst_eq_integral_x_sliceArea`; `K ⊆ Icc a b ×ˢ (Icc (-M) M ×ˢ Icc (-M) M)` already implies finiteness via `Real.volume_Icc` and `Measure.prod_prod` without needing `0 ≤ M`)
  - `327:32`: unused variable `hc` (in `sliceArea_smul`, since `|c|^2 = c^2` unconditionally in `ℝ`)
  - `490:77`, `495:19`, `495:47`, `495:77`: unused `simp` arguments (`Prod.fst_sub`, `Prod.fst_add`, `Prod.smul_fst`, `Prod.snd_sub`).

---

## 2. Verbatim `#print axioms` Output (All 16 Declarations)

All 16 printed theorems depend strictly on `[propext, Classical.choice, Quot.sound]`:
- `Lean13.Bridge.volume_real_eq_integral_sliceArea`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Bridge.integral_fst_eq_integral_x_sliceArea`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Bridge.centroid_fst_iff`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Bridge.convex_slice_contains_base`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Bridge.convex_slice_contains_contact_point`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Bridge.convex_slice_contains_interp`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Bridge.sliceArea_smul`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Bridge.sliceArea_eq_lam0_sq_rescaled`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Bridge.polygon_normal_sum_zero`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Bridge.polygon_support_area_eq`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Bridge.trapezoid_area_formula`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Bridge.tet_slice_eq_affine_image`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Bridge.tet_sliceArea_eq_jac_mul_stdSlice`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Bridge.tet_tail_moment_eq_quadRule_distinct`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Bridge.tet_tail_moment_eq_quadRule_equal`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Bridge.tet4_eq_convexHull`: `[propext, Classical.choice, Quot.sound]`

---

## 3. Skeptical Statement Audit & Match to 3D `MeasureTheory.volume`

1. **Genuine 3D `MeasureTheory.volume` Fubini & Centroid (`volume_real_eq_integral_sliceArea`, `integral_fst_eq_integral_x_sliceArea`, `centroid_fst_iff`)**:
   - **Non-vacuous & exact**: Uses genuine Mathlib product Lebesgue measure `(volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))` on `R3 := ℝ × (ℝ × ℝ)` and `sliceArea K x := volume.real { y | (x, y) ∈ K }`.
   - `centroid_fst_iff` proves `(∫ p in K, (p.1 - g) = 0) ↔ g * volume.real K = ∫ x in a..b, x * sliceArea K x` (unnormalized integral form; if `volume.real K > 0` this equals `centroid.1 = g`, and at `volume.real K = 0` it avoids division by zero).

2. **3D Convex-Slice Containment & Scaling (`convex_slice_contains_interp`, `sliceArea_eq_lam0_sq_rescaled`)**:
   - **Non-vacuous & exact**: `sliceArea_eq_lam0_sq_rescaled` connects `sliceArea K x` to `lam0 u x ^ 2 * volume.real (rescaledSlice K u x)` for `0 ≤ u, x < 1` via `Measure.addHaar_smul` and `volume_preserving_finTwoArrow`.
   - `convex_slice_contains_interp` genuinely proves that for any convex `K ⊆ R3` containing `R = (1, 0)`, `{-u} × S`, and `(h, y)` (`0 ≤ u`, `0 ≤ h < 1`), every interpolated point `(1 - fracA u h x) • s + fracA u h x • (((1 + u) / (1 - h)) • y)` lies in `rescaledSlice K u x` for all `x ∈ (0, 1)`.
   - **Remaining step to close `(P)` end-to-end**: `convex_slice_contains_interp` gives pointwise membership for one contact point `(h, y)` at a time; assembling multiple contact points `{C_i = (h_i, y_i)}` into disjoint swept trapezoids (`trapezoid_area_formula`) inside `rescaledSlice K u x` so `volume.real (rescaledSlice K u x) ≥ ...` feeds `ContactSupport.contact_support_cert_P` is still outside this file.

3. **2D Polygon Support Identities (`polygon_normal_sum_zero`, `polygon_support_area_eq`, `trapezoid_area_formula`)**:
   - **Exact algebraic identities**: `polygon_normal_sum_zero` proves `∑ i, edgeNorm V i = 0`, and `polygon_support_area_eq` proves `∑ i, ⟨edgeNorm V i, V i⟩ = 2 * shoelaceArea V` for arbitrary `V : Fin (m + 1) → R2`.
   - **Subtlety**: `edgeNorm V i` is the CW-90° rotated edge vector (outward length-weighted normal when `V` is CCW-ordered), and `shoelaceArea V` is the signed algebraic shoelace formula; the geometric lemma equating `volume.real (convexHull ℝ (Set.range V)) = shoelaceArea V` for CCW convex `m+1`-gons is not yet in `PolyhedronBridge.lean`.

4. **3D Tetrahedron `convexHull` & Eq. (8) `MeasureTheory.volume` Quadrature (`tet4_eq_convexHull`, `tet_sliceArea_eq_jac_mul_stdSlice`, `tet_tail_moment_eq_quadRule_distinct/equal`)**:
   - **Genuine 3D `MeasureTheory.volume` bridge**: `tet4_eq_convexHull` proves `tet4 v₀ v₁ v₂ v₃ = convexHull ℝ {v₀, v₁, v₂, v₃}`. `tet_sliceArea_eq_jac_mul_stdSlice` uses `Measure.addHaar_image_linearMap` to establish `sliceArea (tet4 v₀ v₁ v₂ v₃) t = |tetSliceDet v₀ v₁ v₂ v₃| * volume.real (stdSlice v₀.1 v₁.1 v₂.1 v₃.1 t)`.
   - `tet_tail_moment_eq_quadRule_distinct` and `_equal` prove the exact integral identity:
     `∫ t in a..d, t * sliceArea (tet4 v₀ v₁ v₂ v₃) t = quadWeight a v₂.1 v₃.1 * sliceArea (tet4 v₀ v₁ v₂ v₃) (secIntercept a v₂.1 v₃.1)`
     for `0 ≤ a`, `v₀.1 ≤ v₁.1 ≤ a < v₂.1 < v₃.1 ≤ d` (resp. `v₂.1 = v₃.1`).
   - **Two exact caveats to note**:
     1. The module docstring (line 30) mentions `∫ p in tet4 v₀ v₁ v₂ v₃ ∩ {p | a ≤ p.1}, p.1 = ...`, whereas the actual Lean conclusions in `tet_tail_moment_eq_quadRule_distinct/equal` are the 1D slice-area integrals `∫ t in a..d, t * sliceArea (tet4 v₀ v₁ v₂ v₃) t = ...` (combinable with `integral_fst_eq_integral_x_sliceArea` on `K := tet4 ... ∩ {p | a ≤ p.1}`).
     2. As in `TailQuadrature.lean`, the hypotheses require `v₀.1 ≤ v₁.1 ≤ a < v₂.1 ≤ v₃.1` (2 vertices `≤ a`, 2 vertices `> a`); the 3-vertices-above-`a` case (`v₀.1 ≤ a < v₁.1 ≤ v₂.1 ≤ v₃.1`) is not covered here yet.
