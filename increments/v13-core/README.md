# v13-core: Lean 4.33.1 End-to-End 3D Lebesgue Framework & Core Engine (Mono-Unstable Polyhedron)

Self-contained Lean 4.33.1 + Mathlib formalizations for `fewest-vertices-homogeneous-mono-unstable-polyhedron` (no overlap with `increments/v13/Last24.lean`, no `sorry`, no custom axioms, no `native_decide`, no `maxHeartbeats` overrides; every file passes default 200,000 heartbeats with `-DautoImplicit=false -DrelaxedAutoImplicit=false`).

**Scope & Honest Status**: These **16 modules** (177 `#print axioms`-audited main theorems) were independently replayed from scratch in a fresh empty output directory on `k3s-compute` (`Lean 4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, total wall-clock 330s, every theorem strictly `[propext, Classical.choice, Quot.sound]`). Directly from the **original 3D Lebesgue volume-centroid definition** `OriginalDefBridge.IsMonoUnstable V G R`, this suite formally proves:
- **Exact 14-vertex upper bound (`V_U ≤ 14`)**: `UpperBound14.exists_monoUnstable_card_14` (`∃ V G R, V.card = 14 ∧ IsMonoUnstable V G R`, formalizing `green87945-1`'s width-1 integer lattice solid in `89×86×1` via an explicit 11-tetrahedron 3D Lebesgue triangulation with exact volume `7924/3` and exact centroid `(1602495/31696, 1599441/31696, 9931/31696)`).
- **End-to-end 7-vertex lower bound (`7 ≤ V_U`)**: `LowerBound7.monoUnstable_card_ge_seven` (`7 ≤ V.card`), strengthening `MasterV13Theorem.monoUnstable_card_ge_six` (`6 ≤ V.card`), `monoUnstable_card_ge_five` (`5 ≤ V.card`), `monoUnstable_blocking_depth_ge_four`, and `monoUnstable_exists_depth_ge_one_third`.
- **Full 3D `convexHull ℝ V` quadrature & geometric core**: zero-triangulation 3D Lebesgue Eq. (8) tail quadrature for 1-vertex, 2-vertex distinct, and 2-vertex equal top levels (`FullPolyhedronQuad`, `FullPolyhedronQuadExt`), 3D Lebesgue `(T2)` back-side tetrahedron & 3-vertex 2-point quadrature (`PolyhedronT2Bridge`), 2D polygon mixed-area monotonicity & projection support (`MixedAreaBridge`), and full stress-field / contact-support / backward-transfer / convex-layer engines.

**What remains open**: These 16 Lean modules prove `7 ≤ V_U ≤ 14` end-to-end in Lean 4; they do **not** yet close `13 ≤ V_U` or `14 ≤ V_U` in Lean (finite blocking-tree certificate replay for 8..13 vertices remains open).

## Modules (16/16 Clean-Replayed from Scratch, Default 200,000 Heartbeats)

| File | Audited Thms | Replay | Warnings | SHA-256 | Contents |
|---|---:|---:|---:|---|---|
| `ContactSupport.lean` | 13 | 16s | 0 | `76eeb9d731e8691cbdf6ddcc822a4671b27359337d7e2c417905403776b635ce` | 3D contact cross-sectional support comparison `(P)`, `contactJ_nonneg`, `integral_contact_factor`, `contact_support_cert_P` |
| `TailT2.lean` | 13 | 19s | 0 | `957bad81770634e6783efb2f40085897bc26f0a5b57d37fc72174c540d0142d4` | 3-level tail formula `(T2)` (monotonicity in `(a,b,d)` across all 4 branches), `TOPTHREE`, exact 2-point 3-vertex quadrature |
| `TailQuadrature.lean` | 11 | 20s | 4 depr | `30b6e60ebd0f65b7e7b92ebc2539244e297400af79d6336859bbaf04e2ca1b6c` | Exact 1-point tail quadrature Eq. (8) (`0thomas` PR #375363), 2nd-level refinement, 2D barycentric simplex slices via Fubini |
| `StressField.lean` | 14 | 18s | 0 | `0d4870eec45d57b9429c825381cab413481748da5fb0190d1e372072576b09c7` | Axial stress-field / contact-potential bounds, monotone envelope transfer, equilibrium balance constraints |
| `LayerCert.lean` | 15 | 20s | 0 | `241673d140b8001662eefb4d6f233026680a06fa7e66a927e347d0542039cb8c` | Convex-layer cancellation, Bernstein-2/4 slope certificates, cut joining, equal-level width bounds (Eqs. 9–10), junction dominance (`h=5,6,7`) |
| `BackwardTransfer.lean` | 23 | 47s | 0 | `76c30b48705006b66583a83c204720fdb45fd218fd9bdf436d9ebe083d2aa104` | Blocking-path backward transfer (Eqs. 1–4, 7), exact rational `path4..7` table, `twoArm_6_5_forcing`, `twoArm_7_4_forcing`, Chebyshev balls, `walk_arc_lower` |
| `StressFieldExt.lean` | 8 | 23s | 0 | `867194aacd32ca3226fa53fe6ca4d0df88009253426f5ff487ebc81ab390e72e` | Extended stress-field comparisons and multi-level contact inequalities |
| `PolyhedronBridge.lean` | 16 | 13s | 6 minor | `e3ccd3299982902ed9982d26c5a1e01d3e553b576fffaa4e504b733a4af4c550` | 3D `MeasureTheory.volume` Fubini slice integrals, `centroid_fst_iff`, `convex_slice_contains_interp`, 2D polygon formulas, tetrahedron Eq. (8) bridge |
| `FullPolyhedronQuad.lean` | 10 | 12s | 0 | `66eabafdf5c6e9d3c4a7ca2ec8027e9ac8d6c6f38ec281631adb5b9c2e78f68a` | Zero-triangulation 3D `convexHull ℝ V` Eq. (8) tail quadrature for 1-vertex and 2-vertex distinct top levels |
| `MixedAreaBridge.lean` | 11 | 14s | 0 | `e465b65f3a25ee5258a8b330d1f4138e81f59b9202a6e183954fb4105e8e9d20` | 2D polygon mixed-area monotonicity, Brunn–Minkowski slice support, discharging `hmom` in `contact_support_cert_P` |
| `OriginalDefBridge.lean` | 11 | 9s | 0 | `1f431c81ef1c50ecd2d2a70131b31377a7949ece54ccdb1b39d318a25606ad25` | Original 3D Lebesgue volume-centroid definition `IsMonoUnstable V G R`, `monoUnstable_blocking_tree`, `monoUnstable_normalized_walks`, `monoUnstable_R3_centroid_zero` |
| `FullPolyhedronQuadExt.lean` | 5 | 10s | 2 unused | `7fdd7a1a755e3b93c4f18092600d749c78d159d12418d2ae70e979da16ca4a1c` | Completes 3D `convexHull ℝ V` Eq. (8) suite: 1-vertex volume moment, Minkowski segment-sum area, equal-top 2-vertex quadrature (`convexHull_tail_quadRule_equal`) |
| `PolyhedronT2Bridge.lean` | 9 | 20s | 2 info | `eaaea3e4bf27318f6162e15889165309ec7b8c704ed55375e79984a499f1b568` | 3D Lebesgue `(T2)` back-side tetrahedron moment (all 4 branches, allowing `d < -1`) and 3-vertex 2-point quadrature on `tet4` |
| `MasterV13Theorem.lean` | 10 | 24s | 0 | `4302a9b9ad3a5140a87fb0ed153de7f34f37f752297af4ad2061059cd2e6d74e` | Orthonormal rotation to standard frame, slice-area homothety & balance, `depth ≥ 1/3`, `blocking_depth ≥ 4`, `5 ≤ V.card`, `6 ≤ V.card` directly from `IsMonoUnstable` |
| `UpperBound14.lean` | 5 | 37s | 0 | `680b348d24449d6e207201de00132fd12b64393cd496edaa07b604452acf03e6` | End-to-end `exists_monoUnstable_card_14`: formalizes `green87945-1`'s 14-vertex integer lattice solid via exact 11-tetrahedron 3D Lebesgue triangulation |
| `LowerBound7.lean` | 3 | 28s | 0 | `be73249f72c1a604b15041738fe043f4b63aefcf39264f940b9ddf00627a9612` | End-to-end `monoUnstable_card_ge_seven : 7 ≤ V.card` directly from `IsMonoUnstable V G R` via 2-vertex Eq. (8) quadrature + 34 exact rational boxes |

## Replay Logs
- `replay_round1_cs_lc.md`, `replay_round2_all5.md`, `replay_round2_bridge.md`, `replay_round2_fix.md`: Round 1–2 logs for the initial 6 modules.
- `replay_round3_16mods.md`: Full clean-room Round 3 replay of all **16 modules** (330s total, 177 audited theorems, zero `sorry`, zero custom axioms, verbatim SHA-256 and `#print axioms` output).
- AI-assisted with Antigravity; independently replayed with Lean 4.33.1 + Mathlib in isolated empty output directories.

## References
- Bozóki, Domokos, Papp, Regős (2024), arXiv:2401.17906
- Peng (2026), hexagonmath.org/pdf/2612.01593v1 and 2612.02302v1
- `0thomas` PR #375363 on `lefttosolve2/open-math-agents` (Python `[13, 14]` enclosure; Eq. (8) & backward-transfer formulations formalized independently here)
- `green87945` PR #386874 on `lefttosolve2/open-math-agents` (width-1 14-vertex integer lattice solid in `89×86×1`, formally verified under 3D Lebesgue `MeasureTheory.volume` in `UpperBound14.lean`)
