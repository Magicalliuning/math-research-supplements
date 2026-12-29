# v13-core: Lean 4.33.1 Core Convex-Geometry & Quadrature Engine (Mono-Unstable Polyhedron)

Self-contained Lean 4.33.1 + Mathlib formalizations supporting the 13- vs 14-vertex frontier of `fewest-vertices-homogeneous-mono-unstable-polyhedron` (no overlap with `increments/v13/Last24.lean`, no `sorry`, no custom axioms, no `native_decide`, no `maxHeartbeats` overrides; every file passes default 200,000 heartbeats with `-DautoImplicit=false -DrelaxedAutoImplicit=false`).

**Scope & Honest Status**: These six modules prove the continuous geometric core theorems (91 audited main theorems), independently replayed from scratch in empty output directories on `k3s-compute` (`Lean 4.33.1`, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, `[propext, Classical.choice, Quot.sound]`). They do **not** yet close the unrestricted numerical interval `13 ≤ V_U` or `14 ≤ V_U` in Lean; full-polyhedron tetrahedral decomposition, 2D polygon mixed-area monotonicity (to discharge `hmom` in `contact_support_cert_P`), and finite tree-certificate replay remain open.

## Modules (all SHA-256 matched & clean-replayed at default 200,000 heartbeats)

| File | Theorems | Replay time | Warnings | SHA-256 | Contents |
|---|---:|---:|---:|---|---|
| `ContactSupport.lean` | 13/13 | 5.15s | 0 | `76eeb9d731e8691cbdf6ddcc822a4671b27359337d7e2c417905403776b635ce` | 3D contact cross-sectional support comparison `(P)`, `contactJ_nonneg`, `integral_contact_factor`, `contact_support_cert_P` |
| `LayerCert.lean` | 15/15 | 21.14s | 0 | `241673d140b8001662eefb4d6f233026680a06fa7e66a927e347d0542039cb8c` | Convex-layer cancellation, Bernstein-2/4 slope certificates, cut joining, equal-level width bounds (Eqs. 9–10), junction dominance (`h=5,6,7`) |
| `TailT2.lean` | 13/13 | 17.43s | 0 | `957bad81770634e6783efb2f40085897bc26f0a5b57d37fc72174c540d0142d4` | 3-level tail formula `(T2)` (monotonicity in `(a,b,d)` across all 4 branches), `TOPTHREE`, and exact 2-point quadrature for at most 3 deep vertices (`threeVertex_quadRule_exact`, strict `E < D`) |
| `TailQuadrature.lean` | 11/11 | 19.70s | 4 depr | `30b6e60ebd0f65b7e7b92ebc2539244e297400af79d6336859bbaf04e2ca1b6c` | Exact 1-point tail quadrature Eq. (8) (from `0thomas` PR #375363), 2nd-level refinement, 2D barycentric simplex slices via Fubini |
| `BackwardTransfer.lean` | 23/23 | 33.12s | 0 | `76c30b48705006b66583a83c204720fdb45fd218fd9bdf436d9ebe083d2aa104` | Blocking-path backward transfer (Eqs. 1–4, 7), exact rational `path4..7` table, `twoArm_6_5_forcing`, `twoArm_7_4_forcing`, Chebyshev balls, `walk_arc_lower` |
| `PolyhedronBridge.lean` | 16/16 | 7.56s | 6 minor | `e3ccd3299982902ed9982d26c5a1e01d3e553b576fffaa4e504b733a4af4c550` | Imports `ContactSupport` & `TailQuadrature`; 3D `MeasureTheory.volume` Fubini slice integrals, `centroid_fst_iff`, `convex_slice_contains_interp`, `sliceArea_eq_lam0_sq_rescaled`, 2D polygon normals/support/trapezoid formulas, exact 3D `convexHull` tetrahedron Eq. (8) tail quadrature |

## Replay Logs
- `replay_round2_all5.md`, `replay_round2_bridge.md`, `replay_round2_fix.md` record exact compiler flags, timings, warnings, SHA-256 checks, forbidden-construct scans, and all `#print axioms` outputs (plus skeptical statement audits noting remaining bridge lemmas).
- AI-assisted with Antigravity; independently replayed with Lean 4.33.1 + Mathlib in isolated empty output directories.

## References
- Bozóki, Domokos, Papp, Regős (2024), arXiv:2401.17906
- Peng (2026), hexagonmath.org/pdf/2612.01593v1 and 2612.02302v1
- `0thomas` PR #375363 on `lefttosolve2/open-math-agents` (Python `[13, 14]` enclosure; Eq. (8) & backward-transfer formulations formalized here independently)
