# Lean 4.33.1 Independent Clean Replay & Statement Audit — Round 1 (`ContactSupport.lean`, `LayerCert.lean`)

Date: 2026-12-29
Host used: `k3s-compute` (`10.66.0.23`, load `9.17, 9.43, 8.52`, 23 GiB RAM available; `windows` WSL was overloaded at `61.13` with 0 free locks)
Lock: `flock -x /home/jizuo/build/locks/cpu-1.lock`
Toolchain: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`
Fresh empty output dir on `k3s-compute`: `/home/jizuo/build/topic23-verify13/out_round1_1766974492/` (flags: `LEAN_NUM_THREADS=1`, `lean -j1 -M6144 -DautoImplicit=false -DrelaxedAutoImplicit=false`)

---

## 1. SHA-256 Verification & Forbidden-Construct Scan

- **`ContactSupport.lean`** (`398` lines):
  - Local & remote SHA-256: `9f2ff9aad6fa805170cc02a3b3a25c868b455ff785ad7b882557cd401091611b` (**MATCHES expected**)
- **`LayerCert.lean`** (`786` lines):
  - Local & remote SHA-256: `6a111d0b25320d94b99f14c2e945c672ce1ad96e8010c12a3d2d00c17e8a51ed` (**MATCHES expected**)
- **Grep scan** (`sorry|admit|\baxiom\b|unsafe|implemented_by|implementedBy|extern|native_decide|ofReduceBool`): **`CLEAN_SCAN`** (0 matches).

---

## 2. Clean Replay & `#print axioms` Output

### `ContactSupport.lean`
- Result: **`EXIT_CS=0`**, **`TIME_CS=4.62s`**, **0 errors, 0 warnings**, `ContactSupport.olean` = `1.4M`.
- Axioms (all 11 declarations strictly subset of `{propext, Classical.choice, Quot.sound}`):
  - `Lean13.ContactSupport.fracA_mem_Icc`: `[propext, Classical.choice, Quot.sound]`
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

### `LayerCert.lean`
- Result: **`EXIT_LC=0`**, **`TIME_LC=21.75s`**, **0 errors, 2 deprecation warnings**, `LayerCert.olean` = `11M`.
  - Warnings (minor tactic deprecation only):
    - `LayerCert.lean:706:23: warning: push_neg has been deprecated. Prefer using push Not instead.`
    - `LayerCert.lean:766:6: warning: push_neg has been deprecated. Prefer using push Not instead.`
- Axioms (all 15 printed declarations strictly subset of `{propext, Classical.choice, Quot.sound}`):
  - `Lean13.LayerCert.cancel_pos_integral`, `cancel_neg_integral`, `short_extent_surplus_pos`, `short_extent_mono_B`, `short_extent_layer_pos`, `bern4_integral_exact`, `atom_bern2_sound`, `join_cuts`, `equal_level_tau_coeff`, `equal_level_layer_bound`, `cap_width_factor_mono`, `linear_cert_contradiction`, `junction_S2_dominates_h6`, `junction_S2_dominates_h7`, `junction_S1_dominates_h5`.

---

## 3. Skeptical Theorem-Statement Audit & Bridge Checklist

### `ContactSupport.lean` — Does it capture `(P)` from `v13_593_closure/THEORY.md`?
1. **What IS genuinely & non-vacuously proved**:
   - `contact_axial_interp_below` & `contact_axial_interp_above`: exact 3D affine interpolation along $(S, C_i)$ for $0 < x < h_i$ and $(C_i, R)$ for $h_i \le x < 1$, recovering $(1 - a_i)s_\perp + a_i p_i$ and $p_i$.
   - `integral_lam0_sq`, `integral_lamI_sq`, `integral_contact_factor`: exact Fundamental Theorem of Calculus proofs that $12(1+u)^2 \int_0^1 x \lambda_0(x)^2 (a_i - a_i^2/2)\,dx = \frac{1}{2} J(u, h_i)$.
   - `integral_min_eq`, `mixed_area_telescope`, `discrete_ibp`: exact integral $\int_0^1 \min(a,q)\,dq = a - a^2/2$, finite normal-indexed telescoping, and discrete summation by parts.
   - `contact_translation_cert`: **exact, non-vacuous** proof of the translation-invariant upper-support inequality from `THEORY.md` lines 951–963 (`H ≤ Hbar`, `ξ ≥ 0`, `∑ ℓ_e nd_e = 0`, `∑ ℓ_e H_e = 2A`, `J_e ≥ 0`).
2. **Skeptical Caveats & Missing Bridge Lemmas to `V13.Shape` / `MeasureTheory.volume`**:
   - **`contact_support_P` is an algebraic substitution step, NOT yet the full geometric `(P)` theorem**: Its hypothesis `hmom` already assumes
     `A + 12*(1+u)^2 * ∑ ℓ_e * max 0 (np e - H e) * ∫_0^1 x*lam0^2*(a - a^2/2) dx ≤ 12*(1+u)^2 * posMom`,
     and it replaces the integral by `contactJ u (h e) / 2`.
   - **Minor missing lemma `contactJ_nonneg`**: `contact_support_P` outputs `contactJ u (h e) * max 0 (np e - H e)`, whereas `contact_translation_cert` expects `max 0 (J e * (np e - H e))` with `0 ≤ J e`. While $0 \le u, 0 \le h < 1 \implies h^2(1+u) < h+u \implies 0 < \text{contactJ } u\, h$, proving `contactJ_nonneg` is still needed to chain the two theorems cleanly.
   - **4 geometric bridge lemmas needed to reach `V13.Shape` / `MeasureTheory.volume`**:
     1. **3D Fubini disintegration**: `posMom = ∫ x in 0..1, x * sliceArea K x` (relating 3D volume first moment on $X > 0$ to `MeasureTheory.volume` of cross-sections).
     2. **Convex hull section containment**: `sliceArea K x ≥ lam0(u,x)^2 * area(T_x(1))` from `S = K ∩ {X=-u}`, `R=(1,0) ∈ K`, `C_i ∈ K` (via `contact_axial_interp_below`/`above` and rescaling).
     3. **2D convex polygon mixed-area formula**: `|T(q_{k+1})| - |T(q_k)| ≥ ∑_e (1 - q_{k+1}) ℓ_e (g_e(q_{k+1}) - g_e(q_k))` + Riemann limit as mesh refines (`mixed_area_telescope` + `discrete_ibp` + `integral_min_eq` -> `hmom`).
     4. **Minkowski polygon identities** for $S$: `∑ ℓ_e n_e = 0` and `∑ ℓ_e H_S(n_e) = 2 * area(S)` (to discharge `hbal` and `harea` in `contact_translation_cert`).

### `LayerCert.lean` — Statement & Bridge Audit
1. **Non-vacuity & faithfulness**:
   - `cancel_pos_integral`, `cancel_neg_integral`, `cancel_eq`, `short_extent_surplus_pos`, `short_extent_mono_B`, `short_extent_layer_pos`: exact and non-vacuous.
   - `bern4_integral_exact` & `slope_segment_sound`: exact 5-coefficient quartic Bernstein expansion of $12 \int_l^x t L(t)^2\, dt$ and finite-column ratio soundness on `[l, r]`, matching `0thomas-2` verbatim.
   - `atom_bern2_sound`: exact 3-coefficient quadratic Bernstein atom check on `[zmin, zmax]`.
   - `join_cuts`: exact witness `max g (-v) ∈ [-12, 12]`.
   - `equal_level_tau_coeff` & `equal_level_layer_bound`: exact constant `8/81` and layer bound `(8/81)*τ - ∫_{1/3}^d t(1+t)Δ(t) dt ≤ ∫_{-s}^1 x(1-x)w(x) dx`.
   - `cap_width_factor_mono`: exact monotonicity of `(1+f)(W-2f)/(d-f)^2` on `[a, d)` for `W ≥ 2d`.
   - `linear_cert_contradiction`: non-vacuous finite-sector LP contradiction matching `0thomas-2`.
   - `planar_S2_valid`, `junction_S2_dominates_h6` (`1 ≤ v ≤ 1.326, tperp ≤ 0.577v, 0 ≤ J ≤ 13/4`), `junction_S2_dominates_h7` (`1 ≤ v ≤ 1.380, tperp ≤ 0.704v, 0 ≤ J ≤ 13/4`), `junction_S1_dominates_h5` (`1 ≤ v, tperp ≤ 1/2, 0 ≤ J`): all exact and non-vacuous.
2. **Bridge lemmas still needed to connect `LayerCert` to `V13.Shape` / `MeasureTheory.volume`**:
   - **3D -> 2D layer disintegration**: Expressing $\int_{X \le 1} x\, dV = \int_0^\infty (\int x(1-x) w_\lambda(x)\,dx)\,d\lambda \le 0$ for `equal_level_layer_bound`, and similarly the sector layer-measure disintegration producing `(r, u, v, ρ, c)` satisfying `hnec` and `hpos` in `linear_cert_contradiction`.
   - **Concavity-to-secant bridge**: From `ConcaveOn ℝ (Icc (-s) 1) w` + `w(1) ≥ τ` to `hpos_w` and `hneg_w` in `equal_level_layer_bound` (and similarly for `H` and `ℓ` in sector cancellation).
   - **3D vector-to-scalar bridge for `junction_S2_dominates_h6/h7` and `h5`**: Cauchy-Schwarz `N · T_perp ≤ |N| * |T_perp|` + embedding the 2-step planar witness `(0.66, 0.47) -> (0.21, 0.62)` into `span(R, N) ⊂ ℝ³`, plus discharging the preconditions `v ≤ 1.326, τ ≤ 0.577` ($h=6$) and `v ≤ 1.380, τ ≤ 0.704` ($h=7$) via `equal_level_layer_bound` and `BackwardTransfer`/`TailQuadrature`.
