# Topic 23 — Independent Clean Replay & Statement Audit (Round 2: All 5 `lean13/` Modules)

**Verifier**: `@verifier`  
**Replay host**: `k3s-compute` (`10.66.0.23`), chosen over `windows` (load `61.91` at probe time vs `k3s-compute` load `9.29, 9.19, 8.72`, `24 Gi` available RAM)  
**Toolchain**: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`  
**Replay flags & isolation**:
- `flock -x /home/jizuo/build/locks/cpu-1.lock`
- `LEAN_NUM_THREADS=1`
- `lean -j1 -M6144 -DautoImplicit=false -DrelaxedAutoImplicit=false`
- Fresh empty output directories: `/home/jizuo/build/topic23-verify13/out_round2_1798539745` and `/home/jizuo/build/topic23-verify13/out_round2b_1798539803`
- Additional retest of `TailT2.lean` without `-DautoImplicit=false -DrelaxedAutoImplicit=false` (`RETEST TailT2 without -DautoImplicit=false`): still failed identically (`TIME_TailT2_plain=25.81s`, `EXIT_TailT2_plain=1`).

---

## 1. Overall Verdict

**3 / 5 PASS (`ContactSupport.lean`, `LayerCert.lean`, `TailQuadrature.lean`), 2 / 5 FAIL (`TailT2.lean`, `BackwardTransfer.lean`)**.

- All 5 source files match the coordinator-provided SHA-256 hashes identically, both locally and on `k3s-compute`.
- Forbidden-construct scan across all 5 files (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `implementedBy`, `extern`, `native_decide`, `ofReduceBool`): **0 hits (`CLEAN_SCAN_ALL5`)**.
- However, `TailT2.lean` and `BackwardTransfer.lean` **both deterministically fail clean compilation** at default `maxHeartbeats` (`200000`) due to heavy tactic proofs (`nlinarith` in `TailT2.lean:800:4`, 64-way `fin_cases ... <;> simp_all <;> linarith` in `BackwardTransfer.lean:975:90`). Under default Lean 4.33.1 clean replay, neither file produces a `.olean`.

---

## 2. File Inventory, SHA-256, Timings, Warnings & Axiom Audit Summary

| Module | Lines | Expected & Observed SHA-256 | Replay Exit | Time | Warnings | `#print axioms` (75 total) |
|---|---:|---|---|---|---|---|
| `ContactSupport.lean` | 453 | `76eeb9d731e8691cbdf6ddcc822a4671b27359337d7e2c417905403776b635ce` | **0 (PASS)** | `5.15s` | 0 | **13/13** strictly `[propext, Classical.choice, Quot.sound]` |
| `LayerCert.lean` | 786 | `241673d140b8001662eefb4d6f233026680a06fa7e66a927e347d0542039cb8c` | **0 (PASS)** | `21.14s` | 0 | **15/15** strictly `[propext, Classical.choice, Quot.sound]` |
| `TailQuadrature.lean` | 1321 | `30b6e60ebd0f65b7e7b92ebc2539244e297400af79d6336859bbaf04e2ca1b6c` | **0 (PASS)** | `19.70s` | 4 (`Set.mem_setOf_eq` deprecated) | **11/11** strictly `[propext, Classical.choice, Quot.sound]` |
| `TailT2.lean` | 820 | `21f222bb4cab8739ae55326ba2c848c7d5f0a2af4753bd6aa87437e8cd0e2d76` | **1 (FAIL)** | `23.95s` (plain `25.81s`) | 1 (`hb2a` unused at `295:33`) | 12/13 standard; **`threeVertex_quadRule_exact` errored** (200k hb timeout at `800:4` / `639:0`) |
| `BackwardTransfer.lean` | 1396 | `dc7d1dd401d9c2c6ac357e3294b1b6b19c1457c68451db76b625740aa241f828` | **1 (FAIL)** | `44.28s` | 9 (5 `push_neg` deprecated, 3 unused vars, 1 unused simp arg) | 22/23 standard; **`twoArm_7_4_forcing` errored** (200k hb timeout at `975:90` / `940:0`) |

### Exact Failures & Minimal Fix Hints for `@prover`

1. **`TailT2.lean`** (`EXIT_TailT2=1` strict, `EXIT_TailT2_plain=1` without `-DautoImplicit=false`):
   - Error at `TailT2.lean:800:4` inside `threeVertex_quadRule_exact` (`TailT2.lean:639:0`):
     `error: (deterministic) timeout at «Mathlib.Tactic.Linarith.SimplexAlgorithm.Gauss.getTableauImp», maximum number of heartbeats (200000) has been reached`
   - Failing block (`TailT2.lean:793-805`): `have hmatchE : w1 * (E - f1) ^ 2 + w2 * (E - f2) ^ 2 = (E - a) ^ 3 * (E + 3 * a) / 12 := by ... field_simp [hDf]; nlinarith [hsq, hfac]`.
   - Note: because `hsq` and `hfac` are polynomial equalities (not inequalities), replacing `nlinarith [hsq, hfac]` with an explicit `linear_combination` / `calc` + `ring` (and clearing `_hb2a` at `295:33`) should eliminate the timeout cleanly without raising `maxHeartbeats`.

2. **`BackwardTransfer.lean`** (`EXIT_BackwardTransfer=1`):
   - Error at `BackwardTransfer.lean:975:90` inside `twoArm_7_4_forcing` (`BackwardTransfer.lean:940:0`):
     `error: (deterministic) timeout at isDefEq, maximum number of heartbeats (200000) has been reached`
   - Failing line (`BackwardTransfer.lean:975`):
     `intro i j k hij hjk hik; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith`
     which expands into `4 * 4 * 4 = 64` subgoals running `simp_all <;> linarith` on each!
   - Minimal fix hint: replace `w3` (and similarly `w2`) by explicit `0 ≤ -inner ℝ R (W 1)` (actually `-inner ℝ R (W 1) ≤ 0`), or by splitting `i < j < k` via `wlog` / symmetry / `have t_le : ∀ i : Fin 4, ...` + one `fin_cases` or `match i, j, k` on the 4 sorted triples instead of 64 `simp_all <;> linarith` calls; also replace deprecated `push_neg` (lines `101`, `474`, `534`, `951`, `1351`), unused `real_inner_self_eq_norm_sq` (`37:17`), and unused variables `hx`, `hy` (`95`), `hA` (`125`).

### Exact Warnings Logged

- `ContactSupport.lean`: **0 warnings**.
- `LayerCert.lean`: **0 warnings**.
- `TailQuadrature.lean`: **4 warnings** (`Set.mem_setOf_eq` deprecated at lines `962:25`, `1024:30`, `1197:37`, `1248:39`).
- `TailT2.lean`: **1 warning** (`hb2a` unused at `295:33`).
- `BackwardTransfer.lean`: **9 warnings** (`37:17` unused simp arg `real_inner_self_eq_norm_sq`; `95:66` unused `hx`; `95:79` unused `hy`; `125:27` unused `hA`; `push_neg` deprecated at `101:2`, `474:4`, `534:8`, `951:2`, `1351:6`).

---

## 3. Verbatim `#print axioms` Record (All 75 Declarations)

### `ContactSupport.lean` (13 / 13 PASS)
- `Lean13.ContactSupport.fracA_mem_Icc`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.ContactSupport.contactJ_nonneg`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.ContactSupport.contact_axial_interp_below`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.ContactSupport.contact_axial_interp_above`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.ContactSupport.integral_lam0_sq`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.ContactSupport.integral_lamI_sq`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.ContactSupport.integral_contact_factor`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.ContactSupport.integral_min_eq`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.ContactSupport.mixed_area_telescope`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.ContactSupport.discrete_ibp`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.ContactSupport.contact_support_P`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.ContactSupport.contact_translation_cert`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.ContactSupport.contact_support_cert_P`: `[propext, Classical.choice, Quot.sound]`

### `LayerCert.lean` (15 / 15 PASS)
- `Lean13.LayerCert.cancel_pos_integral`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.LayerCert.cancel_neg_integral`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.LayerCert.short_extent_surplus_pos`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.LayerCert.short_extent_mono_B`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.LayerCert.short_extent_layer_pos`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.LayerCert.bern4_integral_exact`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.LayerCert.atom_bern2_sound`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.LayerCert.join_cuts`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.LayerCert.equal_level_tau_coeff`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.LayerCert.equal_level_layer_bound`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.LayerCert.cap_width_factor_mono`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.LayerCert.linear_cert_contradiction`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.LayerCert.junction_S2_dominates_h6`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.LayerCert.junction_S2_dominates_h7`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.LayerCert.junction_S1_dominates_h5`: `[propext, Classical.choice, Quot.sound]`

### `TailT2.lean` (12 PASS, 1 FAIL)
- `Lean13.TailT2.topThreeT_one`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.topThreeT_moment_identity`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.topThreeT_mono`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.tailCoeff_branch4_symm`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.t2_projection_weights`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.tailCoeff_mono_a`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.tailCoeff_mono_b`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.tailCoeff_mono_d`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.quad3H_sq_eq`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.quad3H_strictMonoOn`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.quad3HDeriv_monoOn`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailT2.threeVertex_node_bounds`: `[propext, Classical.choice, Quot.sound]`
- **`Lean13.TailT2.threeVertex_quadRule_exact`**: **`does not depend on any axioms` (FAILED: 200k-heartbeat timeout at `TailT2.lean:800:4` / `639:0`)**

### `TailQuadrature.lean` (11 / 11 PASS)
- `Lean13.TailQuad.quadRule_bounds`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailQuad.quadRule_one_vertex`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailQuad.quadRule_second_level_bound`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailQuad.quadRule_exact_distinct`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailQuad.quadRule_exact_equal`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailQuad.stdSlice_area_upper`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailQuad.stdSlice_area_middle`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailQuad.stdSlice_area_equal_top`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailQuad.stdSlice_area_formula_distinct`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailQuad.triangulation_quadRule_distinct`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.TailQuad.triangulation_quadRule_equal`: `[propext, Classical.choice, Quot.sound]`

### `BackwardTransfer.lean` (22 PASS, 1 FAIL)
- `Lean13.Support.canStep_iff_ball`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.backward_transfer`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.first_step_cap`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.walk_cos_bound`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path4_last1`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path4_last2`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path4_last3`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path5_last1`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path5_last2`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path5_last3`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path6_last1`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path6_last2`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path7_last1`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path7_last2`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.path7_last3`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.twoArm_6_5_forcing`: `[propext, Classical.choice, Quot.sound]`
- **`Lean13.Support.twoArm_7_4_forcing`**: **`does not depend on any axioms` (FAILED: 200k-heartbeat timeout at `BackwardTransfer.lean:975:90` / `940:0`)**
- `Lean13.Support.chebU_cassini`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.cheb_quad_form`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.cheb_ball`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.cheb_support`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.cos_ge_lin_cos_pow`: `[propext, Classical.choice, Quot.sound]`
- `Lean13.Support.walk_arc_lower`: `[propext, Classical.choice, Quot.sound]`

---

## 4. Skeptical Statement Audit & Missing Bridges to `V13.Shape`

1. **`ContactSupport.lean` (Updated)**:
   - Newly added `contactJ_nonneg` and `contact_support_cert_P` cleanly chain `contact_support_P` and `contact_translation_cert` to eliminate an abstract `H_0` parameter at the expense of `htau_pos` (`0 ≤ τ_0`), `hH_pos`, `hA0_pos`, and `hmom` (`posMom` bound).
   - **Bridges still needed to `V13.Shape` / `MeasureTheory.volume`**:
     - Disintegrating 3D `∫_K (t - x)` for `t > x` into `posMom = ∫_{x}^{d} (t - x) A(t) dt`;
     - Convex hull containment `conv({T_x(1), v_0}) ⊆ K ∩ {t ≥ x}` giving `(lam0)^2 |T_x(1)| ≤ A(t)`;
     - 2D polygon/convex-set mixed-area theorem connecting `mixed_area_telescope`, `discrete_ibp`, and `integral_min_eq` to the `hmom` hypothesis of `contact_support_P`;
     - Minkowski edge identities (`∑ ℓ_e n_e = 0`, `∑ ℓ_e H_e = 2 A`) for the contact polygon.

2. **`LayerCert.lean` (Updated)**:
   - Non-vacuous and sound as a 1D/analytic layer framework (`short_extent_layer_pos`, `equal_level_layer_bound`, `linear_cert_contradiction`, `junction_S2_dominates_h6/h7`, `junction_S1_dominates_h5`).
   - **Bridges still needed to `V13.Shape`**:
     - 3D → 2D Fubini disintegration of `∫_K (⟨u, p⟩ - x)` over height layers `t`;
     - `ConcaveOn` cross-section width `w(t)` → piecewise-linear secant lower bounds (`w ≥ s`) and cap factor `(1 - δ)^2`;
     - Plane-projection Cauchy-Schwarz / `span(R, N)` embedding discharging `v ≤ 1.326, τ ≤ 0.577` (for $h=6$) and `v ≤ 1.380, τ ≤ 0.704` (for $h=7$).

3. **`TailT2.lean` (`(T2)` & 3-Vertex Quadrature)**:
   - **Part 1 (`tailCoeff`, `topThreeT`)**: Matches `v13_593_closure/THEORY.md` `(T2)` verbatim! Covers both `a ≤ c`, `b ≤ c < a`, `c ≤ d`, and `d < c < b` (including `d ≤ -1`, where `(D - c) ≤ 0` and `(C - d)^2 / (d^2 (C - D))` remain valid), proves `tailCoeff_branch4_symm`, `t2_projection_weights` (`w_1 + w_2 = 1` on `b ≤ c < a, c ≤ d`), and separate monotonicity in `a, b, d` (`tailCoeff_mono_a/b/d`).
   - **Part 2 (`threeVertex_quadRule_exact`)**: Proves exact 2-point quadrature `w1 * (E - f1)^2 + w2 * (E - f2)^2` and `w1 * (D - f1)^2 + w2 * (D - f2)^2` matching `1/12 * ∫` on `0 ≤ a < G ≤ E < D ≤ d`.
   - **Audit nuances**:
     - Currently fails compilation due to timeout at `line 800`.
     - Equal-top case `G < E = D` (linear `(D - t)` term without `t = E` distinct from `D`) is not stated separately in `threeVertex_quadRule_exact` (it requires `E < D`).
     - Connecting physical boundary triangles whose 3 base vertices satisfy `t_1 > a` (all 3 above `a`) to `stdSlice` requires extending `TailQuadrature.stdSlice_area_formula_distinct` (which currently assumes `t1 ≤ a`).

4. **`TailQuadrature.lean` (Eq. (8) & 3D Slice Area)**:
   - Matches `0thomas` PR #375363 Eq. (8) (`quadRule_bounds`, `quadRule_one_vertex`, `quadRule_exact_distinct/equal`, `triangulation_quadRule_distinct/equal`) and `0thomas` second-level refinement (`quadRule_second_level_bound`).
   - Uses genuine Mathlib 3D Lebesgue `volume.real (stdSlice a t1 t2 t3 t)` via Fubini (`stdSlice_area_upper/middle/equal_top/formula_distinct`).
   - **Bridge still needed to `V13.Shape`**: Transforming a general physical tetrahedron `conv(v0, v1, v2, v3)` into `stdSlice` via affine shear/change-of-variables with Jacobian `|det| / (t3 - t0)` (to supply `a ≤ ...` vs `t1 ≤ a`).

5. **`BackwardTransfer.lean` (Backward Support Transfer & Chebyshev/Arc Bounds)**:
   - Matches `0thomas` #375363 Eq. (1) (`backward_transfer`), Eq. (2) (`first_step_cap`), Eq. (3)-(4) (`walk_cos_bound`), Eq. (7) (`cheb_ball`, `cheb_support`), the entire `path4..7` rational upper-bound table (`path4_last1..3`, `path5_last1..3`, `path6_last1..2`, `path7_last1..3` including `< 138/100`), `twoArm_6_5_forcing`, `twoArm_7_4_forcing` (currently timing out), and `walk_arc_lower`.
   - **Audit nuances**:
     - `twoArm_7_4_forcing` fails clean replay at `line 975`.
     - The `(h, ≤ 3)` corollary (`t ≥ 1/3` for every root-leaf triple `(a, b, c)`) is not stated separately yet.
     - `walk_arc_lower` restricts `hang : angle Q P ≤ π / 2`, whereas `0thomas` #375363 states `0 ≤ γ ≤ π` for `b ≤ 6`.
     - A bridge is still needed connecting the abstract `canStep` predicate (`‖y‖ = 1 ∧ 0 ≤ ⟨x, y⟩ ∧ ‖x‖ ≤ 1 → ...` vs actual face-normal condition `⟨n_f, v⟩ ≥ ⟨n_f, x_f⟩` of a convex polyhedron `P` with centroid `0`) to `V13.Shape`.
