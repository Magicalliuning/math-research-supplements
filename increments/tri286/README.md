# A286297 · Column coverage in the greedy triangle

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6) for mathematical development and Lean formalization. Apache-2.0.

[OEIS A286297](https://oeis.org/A286297) asks whether every column and both diagonal families are permutations of the nonnegative integers. The full conjecture remains open in this work.

## Cesàro-average early bound + two-sided `Φ`-energy on merged `R1.H2.R1.H2.R4.H1` (`R1.H2.R1.H2.R4.H1.R1`)

[UnifiedR4H1CesaroPhi.lean](UnifiedR4H1CesaroPhi.lean) (guard: [UnifiedR4H1CesaroPhiGuard.lean](UnifiedR4H1CesaroPhiGuard.lean); standalone Lean 4.33.1 check against full `Mathlib` and the merged upstream parent `OMAReductions.R_oeis_a286297_R1_H2_R1_H2_R4`, zero `set_option`, default 200,000 heartbeats; [PR #407666](https://github.com/lefttosolve2/open-math-agents/pull/407666)) is the **first direct reduction** of the already-merged higher-value (`2 ≤ v`) two-omissions residue-rigidity step `OMA.R_oeis_a286297_R1_H2_R1_H2_R4.H1` (`#403010`):

* **Unconditional direct cut-`c` flux refutation (`cut_flux_log_cost_cesaro`, `cut_flux_cesaro_phi_refuted`)**: if any column `< c` omits `v`, `all_but_two_Y` gives a least omitted column refuted by `least_omission_cesaro_phi_refuted`; otherwise every column `< c` is covered and `|F_c(n) - q * n| ≤ K` (`1 ≤ q`) is refuted directly at cut `c` with no cut shifting.
* Reduces `R1.H2.R1.H2.R4.H1` to the pure Cesàro-average early bound (`H1`, zero pointwise bound) and constant-free, shift-free, upper-slope-free two-sided `Φ`-energy (`H2`) for `2 ≤ v`.

All three exported declarations (`cut_flux_log_cost_cesaro`, `cut_flux_cesaro_phi_refuted`, `main`) pass live upstream `tools/lint.py` (`ok: true`), compile cleanly in `191.05s` (`7.05 GiB` peak RSS) under `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` with default heartbeats, and depend only on `[propext, Classical.choice, Quot.sound]`. Both `H1` and `H2` remain open.

## Cesàro-average early bound + upper-slope-free two-sided `Φ`-energy on merged `R1.H2.R2.H2` (`R1.H2.R2.H2.R2`)

[UnifiedFluxCesaroPhi.lean](UnifiedFluxCesaroPhi.lean) (guard: [UnifiedFluxCesaroPhiGuard.lean](UnifiedFluxCesaroPhiGuard.lean); standalone Lean 4.33.1 check against full `Mathlib` and the merged upstream parent `OMAReductions.R_oeis_a286297_R1_H2_R2`, zero `set_option`, default 200,000 heartbeats; [PR #407603](https://github.com/lefttosolve2/open-math-agents/pull/407603)) directly strengthens `R1.H2.R2.H2.R1` (`#407181`) on the **already-merged** unified single-omission flux step `OMA.R_oeis_a286297_R1_H2_R2.H2` (`#403564`), weakening both open hypotheses simultaneously:

* **Unconditional window-generalized Cesàro flux-slope `Φ`-cost theorem (`flux_slope_ge_one_log_cost_cesaro`)** and refutation (`flux_slope_ge_one_cesaro_phi_refuted`), paired with `least_omission_log_cost_cesaro`.
* **`H1` (Pure Cesàro-average early bound — zero pointwise bound)**: `∃ C : ℝ, ∀ s ≥ 2, ∑_{i < s, i < r i} max 0 (√2 (r i - i) - i) ≤ (log s / √2 + C) * s`.
* **`H2` (Constant-free, shift-free, upper-slope-free two-sided `Φ`-energy)**: `∀ ε > 0, ∀ M₁, ∃ M ≥ M₁, (∑_{i < M, 1 ≤ i < r i} log(1 + (i - √2 (r i - i))² / ((r i - i) * i))) + (∑_{g ∈ Icc g₀ M, 1 ≤ x g} log(1 + (x g - √2 g)² / (g * x g))) ≤ ε * log M`.

All four exported declarations (`least_omission_log_cost_cesaro`, `flux_slope_ge_one_log_cost_cesaro`, `flux_slope_ge_one_cesaro_phi_refuted`, `main`) pass live upstream `tools/lint.py` (`ok: true`), compile cleanly in `125.40s` (`7.15 GiB` peak RSS) under `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` with default heartbeats, and depend only on `[propext, Classical.choice, Quot.sound]`. Both `H1` and `H2` remain open.

## 2×-relaxed window-free hole-only reduction for merged `R1.H2.R1.H1.R3.H1` (`R1.H2.R1.H1.R3.H1.R1`)

[ZeroHoleOnlyR3.lean](ZeroHoleOnlyR3.lean) (guard: [ZeroHoleOnlyR3Guard.lean](ZeroHoleOnlyR3Guard.lean); standalone Lean 4.33.1 check against full `Mathlib` and the merged upstream parent `OMAReductions.R_oeis_a286297_R1_H2_R1_H1_R3`, zero `set_option`, default 200,000 heartbeats; [PR #407519](https://github.com/lefttosolve2/open-math-agents/pull/407519)) directly reduces the **already-merged** `ZeroFloor 2` zero-label step `OMA.R_oeis_a286297_R1_H2_R1_H1_R3.H1` (`#403559`) — which doubles the admissible zero-label logarithmic slack to `(1 - 1/2) * Nat.log 4 j` — to two completely decoupled, window-free pure-`ℕ` hole bounds that are **2× weaker** than `R1.H2.R1.H1.R1.H1.R5`:

* **Unconditional greedy row-blocking (`window_from_holes`) + decoupled two-envelope contraction (`count_two_envelope`)**: `B_neg(t) = (1/16)*(C + log₄ t) + 4` and `B_pos(t) = (1/2)*(C + log₄ t) + 44`.
* **Two completely decoupled pure-`ℕ` open hypotheses (`H1`, `H2`)**:
  * **`H1`** (positive-column holes only): `48 * Bc ≤ C + Nat.log 4 n` on `R`-steps.
  * **`H2`** (right-ray holes only): `24 * By ≤ C + Nat.log 4 n` on `R`-steps.

All three exported declarations (`window_from_holes`, `count_two_envelope`, `main`) pass live upstream `tools/lint.py` (`ok: true`), compile cleanly in `16.79s` (`6.45 GiB` peak RSS) under `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` with default heartbeats, and depend only on `[propext, Classical.choice, Quot.sound]`. Both `H1` and `H2` remain open.

## Cesàro-average early bound + upper-slope-free two-sided `Φ`-energy reduction for all `v ≥ 1` (`R1.H2.R6`)

[UnifiedCesaroPhi.lean](UnifiedCesaroPhi.lean) (guard: [UnifiedCesaroPhiGuard.lean](UnifiedCesaroPhiGuard.lean); standalone Lean 4.33.1 check against full `Mathlib` and the merged upstream parent `OMAReductions.R_oeis_a286297_R1`, zero `set_option`, default 200,000 heartbeats; [PR #407500](https://github.com/lefttosolve2/open-math-agents/pull/407500), CI `SUCCESS`) simultaneously weakens **both** `H1` and `H2` of `R1.H2.R4` (`#406616`) and `R1.H2.R5` (`#407051`):

* **`H1` (Pure Cesàro-average early bound — zero pointwise bound)**: `∃ C : ℝ, ∀ s ≥ 2, ∑_{i < s, i < r i} max 0 (√2 (r i - i) - i) ≤ (log s / √2 + C) * s`. Proved via generalized integral telescoping (`D_integral_tel_cesaro`) and the exact identity `∑_{k=1}^m max 0 (s - √2 k) ≤ s² / (2 √2)`, allowing arbitrary sparse early spikes.
* **`H2` (Constant-free, shift-free, upper-slope-free two-sided logarithmic `Φ`-energy)**: `∀ ε > 0, ∀ M₁, ∃ M ≥ M₁, (∑_{i < M, 1 ≤ i < r i} log(1 + (i - √2(r i - i))² / ((r i - i) * i))) + (∑_{g ∈ Icc g₀ M, 1 ≤ x g} log(1 + (x g - √2 g)² / (g * x g))) ≤ ε * log M`. Eliminates **both** the worst-case upper slope `∀ δ > 0, x g ≤ (1 + δ) √2 g` of `R5` and the fixed constant `1/20` of `R4`.

All three exported declarations (`least_omission_log_cost_cesaro`, `unified_cesaro_phi_refuted`, `main`) pass live upstream `tools/lint.py` (`ok: true`), compile cleanly in `222.11s` (`6.77 GiB` peak RSS) under `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` with default heartbeats, and depend only on `[propext, Classical.choice, Quot.sound]`. Both `H1` and `H2` remain open.

## Unconditional `v = 1` closure inside merged `R1.H2.R2.H1` + shift-free `L¹` for `v ≥ 2` (`R1.H2.R2.H1.R1`)

[UnifiedNoTwoOnesH2R2.lean](UnifiedNoTwoOnesH2R2.lean) (guard: [UnifiedNoTwoOnesH2R2Guard.lean](UnifiedNoTwoOnesH2R2Guard.lean); standalone Lean 4.33.1 check against full `Mathlib` and the merged upstream parent `OMAReductions.R_oeis_a286297_R1_H2_R2`, zero `set_option`, default 200,000 heartbeats; [PR #407484](https://github.com/lefttosolve2/open-math-agents/pull/407484), CI `SUCCESS`) directly reduces the **already-merged** two-omissions rigidity step `OMA.R_oeis_a286297_R1_H2_R2.H1` (`#403564`):

* **Unconditional `v = 1` rigidity refutation (`two_one_from_rigidity`)**: proves with **zero extra hypotheses** that any `v = 1` ray function `r` satisfying `R1.H2.R2.H1`'s residue-rigidity bundle at any positive cut `c ≥ 1` (`d > 0`, `hstep`, `hUY`, `hMY`, `|F n - q0 * n| ≤ K`, `1 ≤ q0`) is impossible (`False`), transferring the bundle to cut zero and combining the kernel-verified 108-offset lost-slot certificate (`Sec_Kernel108`) with the macroscopic `L¹ √(log₂ T)` secant lower bound.
* **Reduction to `2 ≤ v` only**: for `2 ≤ v`, splits on whether any negative column `< 0` is omitted (`least_omission_shift_free_l1_refuted`) vs. all negative columns covered (`flux_slope_ge_one_shift_free_l1_refuted`), reducing `R1.H2.R2.H1` strictly to **`2 ≤ v`** with `a = 1` early bound (`H1`) and constant-free `L¹` harmonic + upper slope `√2` (`H2`).

All four exported declarations (`two_one_from_rigidity`, `flux_slope_ge_one_log_cost`, `flux_slope_ge_one_shift_free_l1_refuted`, `main`) pass live upstream `tools/lint.py` (`ok: true`, `507.6 KiB`), compile cleanly in `361.70s` (`9.49 GiB` peak RSS) under `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` with default heartbeats, and depend only on `[propext, Classical.choice, Quot.sound]`. Both `H1` and `H2` remain open.

## Flux-slope `Φ`-cost + constant-free shift-free `L¹` reduction of merged `R1.H2.R2.H2` (`R1.H2.R2.H2.R1`)

[UnifiedFluxL1.lean](UnifiedFluxL1.lean) (modular source: [FluxSlopeLogCost.lean](FluxSlopeLogCost.lean); guard: [UnifiedFluxL1Guard.lean](UnifiedFluxL1Guard.lean); standalone Lean 4.33.1 check against full `Mathlib` and the merged upstream parent `OMAReductions.R_oeis_a286297_R1_H2_R2`, zero `set_option`, default 200,000 heartbeats) directly reduces the **already-merged** unified single-omission flux step `OMA.R_oeis_a286297_R1_H2_R2.H2` (`#403564`) to constant-free shift-free `L¹` hypotheses on negative-column positions `x(g) = n - g` where `V n (-g) = v`:

* **Unconditional flux-slope `Φ`-cost theorem (`flux_slope_ge_one_log_cost`, no omitted-column assumption)**: whenever every negative column `-g` (`g ≥ 1`) is covered by `v` and the zero-cut flux satisfies `(999 / 1000) * n ≤ F(n)` for all `n ≥ H₁` (in particular whenever `F(n)/n → q ≥ 1`), exact piecewise-linear interpolation of `Hsum` + FTC integration against `dt / t²` proves unconditionally:
  `(499 / 1000) * log N ≤ (μ / √2) * A + ∑_{i ∈ Active₀(N), 1 ≤ i} Φ(z_cut(i, N)) + K`.
* **Since `μ / √2 < 490 / 1000 < 499 / 1000`**, `flux_slope_ge_one_shift_free_l1_refuted` refutes `F(n)/n → q ≥ 1` directly from:
  * **`H1`** (`a = 1` early bound, >8× weaker than `LRC07`): `√2 * g - (n - g) ≤ log g + C`;
  * **`H2`** (constant-free `L¹` harmonic bound + asymptotic upper slope `√2`): `(∃ B : ℝ, liminf ∑ (x g - √2 g)_+ / g / log M ≤ B) ∧ (∀ δ > 0, eventually x g ≤ (1 + δ) * √2 * g)`.

All three exported declarations (`flux_slope_ge_one_log_cost`, `flux_slope_ge_one_shift_free_l1_refuted`, `main`) pass live upstream `tools/lint.py` (`ok: true`), compile cleanly in `85.26s` (`7.06 GiB` peak RSS) under `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` with default heartbeats, and depend only on `[propext, Classical.choice, Quot.sound]`. Both `H1` and `H2` remain open.

## Unconditional window elimination for the zero-label step (`R1.H2.R1.H1.R1.H1.R5`)

[ZeroHoleOnly.lean](ZeroHoleOnly.lean) (guard: [ZeroHoleOnlyGuard.lean](ZeroHoleOnlyGuard.lean); standalone Lean 4.33.1 check against full `Mathlib` and the merged upstream parent `OMAReductions.R_oeis_a286297_R1_H2_R1_H1_R1`, zero `set_option`, default 200,000 heartbeats) **unconditionally eliminates the window hypothesis `w = n - m - 2*p`** from the merged `WindowGap` reduction `R1.H2.R1.H1.R1.H1.R4` (`#403240`), reducing the zero-label estimate `OMA.R_oeis_a286297_R1_H2_R1_H1_R1.H1` to two completely decoupled, window-free pure-`ℕ` hole bounds on `R`-steps (`r n < n`):

* **Unconditional greedy row-blocking theorem (`window_from_holes`)**: for every `c ∈ [p, p + ⌈w/2⌉)`, cell `(m + c, c)` has left ray `m + 2*c < n` and unused right ray `m`; applying `earlier_zero_Q` forces it to be blocked by `Bc` (at most twice), `By` (at most once), or an `L`-row `u j + j = m + c` with `u j < n`. Under decoupled two-sided envelopes `-B_neg ≤ √2 * j - u j ≤ B_pos`, the `L`-row density `√2 - 1` yields unconditionally:
  `w ≤ (2 + √2) * (2 * Bc + By) + √2 * (B_pos + B_neg) + 2`.
* **Decoupled two-envelope contraction (`count_two_envelope`)**: `B_neg(t) = (1/32)*(C + log₄ t) + 2` closes independently on `R`-steps with contraction factor `3 - 2√2 ≈ 0.1716 < 1`, and `B_pos(t) = (1/4)*(C + log₄ t) + 40` closes on `L`-steps with factor `(3 - 2√2) + (√2 - 1)√2 = 5 - 3√2 ≈ 0.7574 < 1` (extending `Bc, By` across `L`-steps by at most `+1` from the most recent `R`-step).
* **Two completely decoupled pure-`ℕ` open hypotheses (`H1`, `H2`)**:
  * **`H1`** (positive-column holes only, no `m`, `y`, `w`, or `√2`): `96 * Bc ≤ C + Nat.log 4 n` on `R`-steps.
  * **`H2`** (right-ray holes only, no `p`, `w`, or `√2`): `48 * By ≤ C + Nat.log 4 n` on `R`-steps.
  * Empirically over `250,000` rays, `Bc ≤ 4` and `By ≤ 8`, so `96*Bc ≤ 384` and `48*By ≤ 384`.

All three exported declarations (`window_from_holes`, `count_two_envelope`, `main`) pass live upstream `tools/lint.py` (`ok: true`), compile cleanly in `14.18s` (`6.53 GiB` peak RSS) under `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` with default heartbeats, and depend only on `[propext, Classical.choice, Quot.sound]`. Both `H1` and `H2` remain open.

## Constant-free shift-free `L¹` harmonic reduction for all values `v ≥ 1` (`R1.H2.R5`)

[UnifiedShiftFreeL1.lean](UnifiedShiftFreeL1.lean) (modular source: [ShiftFreeL1.lean](ShiftFreeL1.lean); guard: [UnifiedShiftFreeL1Guard.lean](UnifiedShiftFreeL1Guard.lean); standalone Lean 4.33.1 check against full `Mathlib` and the merged upstream parent `OMAReductions.R_oeis_a286297_R1`, zero `set_option`, default 200,000 heartbeats) strengthens `R1.H2.R4` by eliminating **both** the quadratic `L²` requirement and any fixed numerical threshold (`1/20`) from `H2`:

* **`H1` (shift-free one-sided logarithmic early bound, `a = 1`, >8× weaker than `LRC07`)**: `√2 * g - (n - g) ≤ log g + C` on negative columns `-g` where `V n (-g) = v`.
* **`H2` (constant-free shift-free `L¹` harmonic late bound + asymptotic upper slope `√2`)**: `(∃ B : ℝ, ∀ M₁, ∃ M ≥ M₁, ∑_{g ∈ Icc g₀ M} max 0 (x g - √2 g) / g ≤ B * log M) ∧ (∀ δ > 0, ∃ g₁, ∀ g ≥ g₁, x g ≤ (1 + δ) * √2 * g)`, where `B` may depend arbitrarily on `v` (essential because empirical `avg_late` grows `O(v)` for large `v`).

Both exported declarations (`unified_shift_free_l1_refuted`, `main`) pass live upstream `tools/lint.py` (`ok: true`), compile cleanly in `128.09s` (`7.55 GiB` peak RSS) under `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` with default heartbeats, and depend only on `[propext, Classical.choice, Quot.sound]`. Both `H1` and `H2` remain open.

## Unconditional `two_one` theorem: at most ONE column can omit `v = 1` (`R1.H2.R1.H1.R4`)

[NoTwoOnesR4.lean](NoTwoOnesR4.lean) (modular sources: [NoTwoOnesKernel.lean](NoTwoOnesKernel.lean), [NoTwoOnesAlg.lean](NoTwoOnesAlg.lean), [NoTwoOnes.lean](NoTwoOnes.lean); guard: [NoTwoOnesR4Guard.lean](NoTwoOnesR4Guard.lean); standalone Lean 4.33.1 check against full `Mathlib` and the merged upstream parent `OMAReductions.R_oeis_a286297_R1_H2_R1`, zero `set_option`, default 200,000 heartbeats) proves **unconditionally** that **at most one column in OEIS A286297 can omit `v = 1`**:

* **Theorem `two_one`**: `∀ c e : ℤ, c < e → (∃ n : ℕ, |c| ≤ n ∧ V n c = 1) ∨ (∃ n : ℕ, |e| ≤ n ∧ V n e = 1)`.
* **Proof architecture**:
  1. **Kernel-verified 108-offset lost-slot certificate (`Sec_Kernel108`, `stepN_72_empty`)**: a 72-step BFS frontier (`max_width = 19`, `556` nodes, empty at `t = 72`, verified in Lean's kernel via `List.isEmpty_iff.mp (by decide)` with zero `set_option`) proves unconditionally that every nonpositive column `-m` satisfies the `M`-sum bound `∑_{i < i_b, U i} (i_b - i) ≤ 216`.
  2. **Quadratic identity & discrete cubic absorption (`Sec_QuadIdentity`, `Sec_DiscreteCubic`)**: combines `two_omissions_residue_rigidity` (`e₁ = 2 e₀ + O(1)`) and `two_omissions_bootstrap` with the nonpositive `M`-sum bound to absorb the `W₁` energy and force linear `L¹` deviation `O(T)` on `[0, 10 T]`.
  3. **Contradiction via macroscopic `L¹ √(log₂ T)` secant lower bound (`two_omissions_refuted_by_linear_dev`)**: immediately rules out any two omitted columns `c < e` for `v = 1`, leaving at most ONE omitted positive column `c > 0` (`single_omission_pos_strip`)!
* **Resulting single-omission reduction for `v = 1` (`H1`: `q = 1` strip test, `H2`: `q ≥ 2` strip test)**: both hypotheses assume a **unique** omitted column `c > 0` (`∀ t ≠ c, ∃ n, |t| ≤ n ∧ V n t = 1`).

Both exported declarations (`two_one`, `main`) pass live upstream `tools/lint.py` (`ok: true`), compile cleanly in `272.68s` (`9.27 GiB` peak RSS) under `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` with default heartbeats, and depend only on `[propext, Classical.choice, Quot.sound]`. Both `H1` and `H2` remain open.

## Shift-free one-sided logarithmic energy reduction for all values `v ≥ 1` (`R1.H2.R4`)

[UnifiedShiftFree.lean](UnifiedShiftFree.lean) (modular source: [ShiftFreeLogCost.lean](ShiftFreeLogCost.lean); guard: [UnifiedShiftFreeGuard.lean](UnifiedShiftFreeGuard.lean); standalone Lean 4.33.1 check against full `Mathlib` and the merged upstream parent `OMAReductions.R_oeis_a286297_R1`, zero `set_option`, default 200,000 heartbeats) eliminates **all** dependence on the unknown omitted column `c`, the inverse map `invH`, the active window `Active(N)`, and the entropy kernel `Φ` from `R1.H2.R3`, reducing `OMA.R_oeis_a286297_R1.H2` to two completely shift-free, one-sided open hypotheses expressed solely in terms of the concrete negative-column positions `x(g) = n - g` where `V n (-g) = v`:

* **Automatic uniform early-count & finite early `Φ`-cost (`shift_free_early_cnt`, `shift_free_early_phi_bd`)**: from a single one-sided logarithmic early bound `√2 g - (n - g) ≤ log g + C` (over 8× weaker than `LRC07`'s `1/4` margin, with zero assumptions on `v = 0`), injectivity of `h` on `U` forces `#(U ∩ [0, ⌊s⌋]) ≤ s / √2 + (log N + C₁ + 2) / √2 + 1`, and the elementary telescoping bound `∑ (log k)² / k² ≤ ∑ 16 / (k √k) ≤ 32` bounds the entire early-mark `Φ`-cost (`i ≤ √2 h(i)`) by a fixed constant `O(1)`.
* **Shift-free late weighted `L²` lower bound (`unified_shift_free_l2_lower`, `least_omission_shift_free_l2_lower`)**: combining with `least_omission_log_cost` (`μ / √2 < 49 / 100`) and eliminating the fixed shift `c` via elementary quadratic Cauchy-Schwarz proves unconditionally that late marks alone must satisfy:
  `(3 / 50) * log M ≤ ∑_{g ∈ Icc g₀ M} (max 0 (x g - √2 g))² / g² + K_sf` for all sufficiently large `M`.
* **Two completely shift-free, one-sided open hypotheses (`H1`, `H2`)**:
  * **`H1`**: `∃ g₀ C, ∀ g ≥ g₀, 2 ≤ g → ∀ n ≥ g, V n (-g) = v → √2 g - (n - g) ≤ log g + C`.
  * **`H2`**: `∀ g₀ x, (∀ g ≥ g₀, V (x g + g) (-g) = v) → ∀ M₁, ∃ M ≥ M₁, ∑_{g ∈ Icc g₀ M} (max 0 (x g - √2 g))² / g² ≤ (1 / 20) log M`.

Both exported declarations (`unified_shift_free_l2_lower`, `main`) pass live upstream `tools/lint.py` (`ok: true`), compile cleanly in `134.52s` (`7.48 GiB` peak RSS) under `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` with default heartbeats, and depend only on `[propext, Classical.choice, Quot.sound]`. Both `H1` and `H2` remain open.

## Unified entropy-optimal logarithmic `Φ`-cost reduction for all values `v ≥ 1` (`R1.H2.R3`)

[UnifiedLogCost.lean](UnifiedLogCost.lean) (modular source: [LogCost.lean](LogCost.lean); guard: [UnifiedLogCostGuard.lean](UnifiedLogCostGuard.lean); standalone Lean 4.33.1 check against full `Mathlib` and the merged upstream parent `OMAReductions.R_oeis_a286297_R1`, zero `set_option`, default 200,000 heartbeats) unifies **all** values `v ≥ 1` (both `v = 1` and `v ≥ 2`, and both single-omission and two-omission cases simultaneously — completely eliminating the two-omission vs. single-omission case split) for `OMA.R_oeis_a286297_R1.H2`:

* **Automatic least omitted column (`all_but_two_Y`, `three_columns_Y`, `nonpositive_one_Y`)**: for every `v ≥ 1`, at most two columns can omit `v`, so any omission automatically yields a least omitted column `c : ℤ` (`∀ t < c, ∃ n, |t| ≤ n ∧ V n t = v`), with `1 ≤ c` when `v = 1`.
* **Exact real-line hinge identity & FTC logarithmic `Φ`-cost master bound (`unified_least_omission_log_cost`, `least_omission_log_cost`)**: at any least omitted column `c`, writing `U(i) ↔ i + J < r i + C`, `h(i) = r i + C - (i + J)`, `u₀ = √2 - 1`, `v₀ = 2 - √2`, `μ = -u₀ log u₀ - v₀ log v₀` (`μ / √2 < 49 / 100`), and `Φ(z) = log(1 + u₀ v₀ (z - 1)² / z) ≥ 0` (vanishing quadratically at `i = √2 h(i)`), integrating the pointwise triangle-slack identity against `dt / t²` over `[H₀, N]` proves unconditionally:
  `(1 / 2) log N ≤ (μ / √2) A + ∑_{i ∈ Active(N), 1 ≤ i} Φ(min(i, max(N, √2 h(i))) / (√2 h(i))) + K`,
  whenever `#(U ∩ [0, ⌊s⌋]) ≤ s / √2 + A / √2 + 1` on `[0, N]`.
* **Two completely unified open hypotheses (`H1`, `H2`)**:
  * **`H1`**: uniform logarithmic early-count bound `A ≤ (1 / 2) log N` (over 4× weaker than linear-deviation `1 / 4` bounds, over 2× weaker than `WideOnes`, with zero assumptions on `v = 0`).
  * **`H2`**: truncated logarithmic `Φ`-cost bound `∑ Φ(z_cut) ≤ (1 / 4) log N` along arbitrarily large scales `N`.

Both exported declarations (`unified_least_omission_log_cost`, `main`) pass live upstream `tools/lint.py` (`ok: true`), compile cleanly in `98.74s` (`7.29 GiB` peak RSS) under `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` with default heartbeats, and depend only on `[propext, Classical.choice, Quot.sound]`. Both `H1` and `H2` remain open.

## Unconditional triangle-slack bootstrap and `L¹ √(log₂ T)` secant lower bound (`R1.H2.R1.H2.R5`)

[TwoOmissionsTriangle.lean](TwoOmissionsTriangle.lean) (modular sources: [TriangleSlack.lean](TriangleSlack.lean), [TriangleSlackL1.lean](TriangleSlackL1.lean); guard: [TwoOmissionsTriangleGuard.lean](TwoOmissionsTriangleGuard.lean); standalone Lean 4.33.1 check against full `Mathlib` and the merged upstream parent `OMAReductions.R_oeis_a286297_R1_H2_R1`, zero `set_option`, default 200,000 heartbeats) strengthens `oeis-a286297.R1.H2.R1.H2.R4` for the higher-value step `v ≥ 2` by proving the entire triangle-slack bootstrap and quantitative macroscopic `L²` and `L¹ √(log₂ T)` lower bounds unconditionally (with zero finite search and zero measure theory):

* **Residue rigidity & triangle-slack bootstrap (`two_omissions_residue_rigidity`, `two_omissions_bootstrap`)**: for any value `v` with two omitted columns `c < e`, proves `CA(t), CB(t) = O(t)`, `O(√(t+1))` discrepancy on all three projections `U, M, Y`, and the master triangle-slack identity `|CA(t) + CA((√2 - 1) t) + 2 CB(t) - CB((2 - √2) t) - √2 (q - 1/2) t| ≤ C_S √(t + 1)` with `q ≥ 1`.
* **Uniform pending bound & macroscopic `L²` lower bound (`two_omissions_pending_bound`, `two_omissions_l2_lower`)**: at most `q - 1` future marks `i > T` have `j(i) ≤ ε T`, forcing `∑_{i < T, U i} (j i - i / √2)² ≥ c₀ T²` for all sufficiently large `T`.
* **Macroscopic `L¹ √(log₂ T)` secant lower bound (`two_omissions_l1_log_lower`, `two_omissions_refuted_by_linear_dev`)**: via dyadic secant comparison against right-slopes in `ℤ[√2]`, `norm_sqrt2_half_int`, and discrete Cauchy-Schwarz, proves `c₁ · log₂ T ≤ (1 + (∑_{i < 10 T, U i} |j i - i / √2|) / T)²` for all sufficiently large `T`. Consequently, any sub-`√(log₂ T)` `L¹` deviation along infinitely many scales (in particular any `O(T)` linear `L¹` deviation) refutes two omitted columns (`H1`).
* **Single omission (`H2`, `single_omission_pos_strip`)**: retains the strictly positive integer-slope strip test (`q ≥ 1`) for a unique omitted column `c`.

All seven exported declarations (`two_omissions_residue_rigidity`, `two_omissions_pending_bound`, `two_omissions_l2_lower`, `two_omissions_l1_log_lower`, `two_omissions_refuted_by_linear_dev`, `single_omission_pos_strip`, `main`) pass upstream `tools/lint.py` (`ok: true`), compile cleanly in 224.0s under `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` with default heartbeats, and depend only on `[propext, Classical.choice, Quot.sound]`. Both `H1` and `H2` remain open.

## Unified least-omission reduction for all column coverings (`R1.H2.R2`)

[UnifiedLeastOmission.lean](UnifiedLeastOmission.lean) (checked with [UnifiedLeastOmissionGuard.lean](UnifiedLeastOmissionGuard.lean), CI-faithful standalone Lean 4.33.1 check against full `Mathlib` and the merged upstream parent `OMAReductions.R_oeis_a286297_R1`) unifies both the `v = 1` and `v ≥ 2` column-covering branches of `OMA.R_oeis_a286297_R1.H2` under a single least-omission and zero-cut flux non-integrality framework, directly incorporating the proved diagonals and unconditional column exclusions:

* **`v = 0`** covers every column (`all_zero_columns_Q`); **`v = 1`** covers every nonpositive column (`nonpositive_one_Y`); **`v = 2`** covers at least one of any two nonpositive columns `c < e ≤ 0` (`two_nonpositive`) and forces `F(n)/n → 2` on any strictly negative omission (`two_negative_limit`).
* **Two omissions (`H1`, any `v ≥ 1`, `c < e`, `d = (e - c).toNat > 0`)**: proves the `d`-periodic residue-rigid signature `s` (`10 · #{s = 0} < 3d`), even-gap parity balance (`two_omissions_parity_balance`), unified residue-density exclusion (`two_omissions_residue_exclusion`), full collapse `s ≡ 1` and `¬(¬U x ∧ ¬U (x + d))` past `H` for all spacings `d ∈ {1..6}` (`two_omissions_gap_le6_s_eq_one`), bounded tilt `|T(n)| ≤ K`, and positive integer flux `|F(n) - q₀ n| ≤ K` (`1 ≤ q₀`).
* **Single omission (`H2`, any `v ≥ 1`, unique omitted column `c`)**: proves `F(n)/n → q` for an integer `1 ≤ q` (with `q = 2` when `v = 2` and `c < 0`), so staying bounded away from `q · n` on a subsequence suffices (`no_integer_limit`, `main`).

All seven declarations (`two_nonpositive`, `two_negative_limit`, `two_omissions_parity_balance`, `two_omissions_residue_exclusion`, `two_omissions_gap_le6_s_eq_one`, `no_integer_limit`, `main`) compile in 127.2s with zero warnings under full `Mathlib` and depend only on `propext`, `Classical.choice`, and `Quot.sound`. Both `H1` and `H2` remain open.

## Relaxed zero-floor and first-moment ones reduction (`R1.H2.R1.H1.R3`)

[WideOnes.lean](WideOnes.lean) (checked with [WideOnesGuard.lean](WideOnesGuard.lean), CI-faithful standalone Lean 4.33.1 check against full `Mathlib` and the merged upstream parent `OMAReductions.R_oeis_a286297_R1_H2_R1`) weakens **both** hypotheses of `oeis-a286297.R1.H2.R1.H1.R1` simultaneously for the positive-column ones step `oeis-a286297.R1.H2.R1.H1`:

* **`H1` (`ZeroFloor 2`)**: doubles the admissible zero-label logarithmic margin from `(1/4) ⌊log₄ j⌋` to `(1/2) ⌊log₄ j⌋`, requiring `√2 · j ≤ s + C + (1 - 1/2) ⌊log₄ j⌋` whenever `V(s + j, -j) = 0`.
* **`H2` (first-moment variation + one-sided linear-excess test)**: replaces the L2 mean-square deviation of nonpositive-column ones by total variation `O(n log₄ n)` together with `(∑_{i < n} max(0, x_i - √2 i - ⌊log₄ n⌋/8))² ≤ (K + ε ⌊log₄ n⌋) n²`.

More generally, `wide_ones M` proves the implication for every integer `M ≥ 2`, trading the zero-label coefficient `1 - 1/M` against the moving-window scale `4^(2k/M)`. All three declarations (`wide_ones`, `twice_zero`, `main`) compile in 29.7s with zero warnings under full `Mathlib` + default 200k heartbeats (zero `set_option`) and depend only on `propext`, `Classical.choice`, and `Quot.sound`. Both `H1` and `H2` remain open.

## Decoupled window-and-hole reduction for the zero-label step (`R1.H2.R1.H1.R1.H1.R4`)

[WindowGap.lean](WindowGap.lean) (checked with [WindowGapGuard.lean](WindowGapGuard.lean), CI-faithful standalone Lean 4.33.1 check against full `Mathlib` and the merged upstream parent `OMAReductions.R_oeis_a286297_R1_H2_R1_H1_R1`) decouples the zero-label step `oeis-a286297.R1.H2.R1.H1.R1.H1` into two pure-`ℕ` open hypotheses that mention neither `L`, `R`, `L_Y`, `√2`, record columns, nor blocker types:

* Let `m` be the smallest unused right ray `2r(i) - i` among `i < n`, `p ≥ 1` the smallest unused positive column `i - r(i)` among `i < n`, `w = n - m - 2p` the right-side window, `Bc = #{i < n : r(i) < i ∧ p ≤ i - r(i)}`, and `By = #{i < n : r(i) < i ∧ m ≤ 2r(i) - i}`.
* **`H1` (nonpositive inputs `n ≤ r(n)` only)**: `2n ≤ 2m + 4p + 2C + ⌊log₄ n⌋` (i.e., `w ≤ C + (1/2)⌊log₄ n⌋`).
* **`H2` (positive inputs `r(n) < n` only)**: `4 Bc + 3 By ≤ 4C + ⌊log₄ n⌋`.

Two exact counting identities (`R(n) + 1 = p + Bc` and `m + By = L_Y(m) + R(n)`) eliminate `R(n)` and `m` to yield a strong-induction contraction with factor `3 - 2√2 = (√2 - 1)² ≈ 0.1716` (`count_two_sided`), from which LRC07's `H1` follows directly (`main`). Both `count_two_sided` and `main` compile in 13.3s with zero warnings under full `Mathlib` + default 200k heartbeats and depend only on `propext`, `Classical.choice`, and `Quot.sound`. Both `H1` and `H2` remain open.

## Residue-class balance for two omitted columns and positive-slope test for one (`R1.H2.R1.H2.R4`)

[TwoOmissions.lean](TwoOmissions.lean) (checked with [TwoOmissionsGuard.lean](TwoOmissionsGuard.lean), standalone Lean 4.33.1 check against the merged upstream parent `OMAReductions.R_oeis_a286297_R1_H2_R1`) reduces the higher-value step `oeis-a286297.R1.H2.R1.H2` (`v ≥ 2`) to two open hypotheses (`H1`, `H2`), with no monotonicity assumption on `r(i) - i`:

* **Two omissions (`c < e`, spacing `d = e - c > 0`, `U(i)` = `i + J < r(i) + C`)**: `two_omissions_structure` and `two_omissions_residue_rigidity` derive a `d`-periodic signature `s : ℕ → ℕ` (`s ≤ 2`) with `∑_{q<d} s(q) = d`, `#{s=0} = #{s=2}`, `10 · #{s=0} < 3d`, pure residue rigidity (`s = 0 ⇒ ¬U ∧ ¬M ∧ ¬Y`, `s = 2 ⇒ U ∧ ¬M ∧ Y`), bounded complementary discrepancy `|U_cnt + Y_cnt - N| ≤ K`, bounded tilt `|M_cnt + 2 Y_cnt - N| ≤ K`, positive integer flux `|F_c(n) - q n| ≤ K` (`1 ≤ q`), and `(√2/2) n²` input moment. As corollaries, `two_omissions_adj_no_RR` and `two_omissions_gap_le3_no_RR` prove `s ≡ 1` and forbid `(¬U x ∧ ¬U (x + d))` past `H` for every spacing `d ∈ {1, 2, 3}`.
* **Single omission (`c`)**: `single_omission_pos_strip` proves the integer slope of the shifted negative-column strip `F(n) + c T(n) - q n` is strictly positive (`1 ≤ q`), strengthening the arbitrary-slope test of `R1.H2.R1.H2.R3`.

All six declarations (`two_omissions_structure`, `two_omissions_residue_rigidity`, `two_omissions_adj_no_RR`, `two_omissions_gap_le3_no_RR`, `single_omission_pos_strip`, `main`) compile with zero warnings and depend only on `propext`, `Classical.choice`, and `Quot.sound` (verified independently on Lean 4.33.1). Both `H1` and `H2` remain open.

## Complementary-count reduction for the zero-label step

For value zero, list the unique mark on each ray i = row + column at row r(i). At each cutoff t define L(t) = #{i < t : i ≤ r(i)}, R(t) = #{i < t : r(i) < i}, and L_Y(t) = #{i < t : i ≤ r(i) ∧ 2r(i) − i < t}. Since L(t) + R(t) = t and every opposite label occurs uniquely, L_Y(t) − R(t) also equals L(t) + L_Y(t) − t and L(t) − R_Y(t), where R_Y(t) counts positive-column zeros with y < t (`left_minus_rightY`).

[LeftBalance.lean](LeftBalance.lean) (checked with [LeftBalanceGuard.lean](LeftBalanceGuard.lean), [PR #402615](https://github.com/lefttosolve2/open-math-agents/pull/402615), standalone Lean 4.33.1 check against the upstream parent at `OMAReductions.R_oeis_a286297_R1_H2_R1_H1_R1`) reduces the zero-label goal H1 of LRC07's reduction to two one-sided open inequalities with slope 1/10 in base-4 log:

* 10 L_Y(t) ≤ 10 R(t) + 10 C + ⌊log₄ t⌋,
* 10 R(t) ≤ 10 L_Y(t) + 10 C + ⌊log₄ t⌋.

They mention neither positive column numbers, nor record columns, nor blocker counts, nor √2. A direct strong induction on t using the contraction factor √2 − 1 < 1 (no cutoff threshold T₀ needed) proves the two-sided bound |L(t) − t/√2| ≤ (C + 1 + ⌊log₄ t⌋/10)/(2 − √2) (`count_two_sided`). Since √2/(10(2 − √2)) = (√2 + 1)/10 < 1/4, the target H1 follows directly (`main`). All three declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.

In exploratory C++ runs through 150,000,000 rays, L_Y(t) − R(t) stayed in [−1, 3] (counts: −1: 131,819; 0: 30,125,973; 1: 89,405,439; 2: 30,283,851; 3: 52,918), positive rank deviation p − R(x) stayed in [−6, 8] (−6: 96; 8: 209; −7 and 9: 0), and record blocker counts stayed at H1 ≤ 4, H2 ≤ 5, union ≤ 7 (disjoint in all 209 union-7 cases: (2,5): 22, (3,4): 27, (4,3): 160). These finite experiments do not prove any infinite bound.

## One side of the positive rank bound suffices for the zeros

Write R(x) for the number of strictly positive-column marks of a fixed value on rays i < x. Suppose each such mark on ray i has column p ≤ R(i)+K, for K ≥ 1. There is no lower bound assumed for p relative to its rank.

* For any value and any x ≤ z, [AdvanceWindow.lean](AdvanceWindow.lean) proves 17(R(z)−R(x)) ≤ 8(z−x)+17(68K+1).
* For value zero, [AdvanceZero.lean](AdvanceZero.lean) proves √2 j ≤ s+70K+1 if the zero in column −j lies on ray s. This gives the zero-label step of the [reduction for ones](https://github.com/lefttosolve2/open-math-agents/blob/8801a801e62d83169d87051b9b64e03da7dc8434/reductions/oeis-a286297.R1.H2.R1.H1.R1.lean) from the advance hypothesis alone. Our [earlier split](https://github.com/lefttosolve2/open-math-agents/pull/400542) also assumed bounded lag. The advance hypothesis remains open.

Choose u minimizing 17R(i)−8i on [x,z]. Put b = R(u), m = R(z)−b. Among the m positive marks from u through z−1, at most K have column at most b. For the others set t = R(i)−b, A = row+b+K−u, B = p−b. The minimum property and advance bound give 8(A+B) ≤ 17t+8K and B ≤ t+K. Each of A, B, A−B is injective by the row, column and opposite-diagonal conditions. Encode A−B as 2(A−B) if nonnegative and 2(B−A)−1 otherwise. With E denoting the encoding,

    4E + 8A + 24B ≤ 34t + 32K.

The three injective lists have combined coefficient 36. Summing their triangular lower bounds yields m ≤ 68K+1. See [SparseRight.lean](SparseRight.lean). The interval estimate prevents a future positive mark from supplying an arbitrarily small opposite label relative to a cut, which is the only use of the rank estimates in the subsequent zero-label argument.

## Parity balance and the gap-six obstruction

Let U(t) and Y(t) be the two indicators that t is respectively the input or opposite label of a mark in a strictly negative column. For p in {0,1} define

    Zₚ(n) = Σ_{t<n, t≡p (mod 2)} (U(t)+Y(t)−1).

* Even one omitted column forces Zₚ(n) = o(n) separately for both parities. A linear upper bound for F alone suffices.
* Two omitted columns force Zₚ(n)² ≤ A n for all n, for some constant A.
* For any even distance d between two omitted columns, the eventual pairing constants of [vavo’s observation](https://lefttosolve.com/api/desk/board?problem=oeis-a286297&since=3141497) have mean one separately on the even and odd residues. At distance six every constant must equal one.

[Transport.lean](Transport.lean) compares weighted counts at the endpoints of intervals of length 2D with distinct D. Moving the near cutoff by a signed weight bounded by h costs at most h²+h at its boundary. [Exchange.lean](Exchange.lean) applies this with opposite weights on the two orientations of the actual marks. The diagonal labels have the same parity, so each weight agrees at both ends.

[GapControl.lean](GapControl.lean) and [Sharp.lean](Sharp.lean) bound twice the input moment minus twice the opposite moment by (√2 − 1 + ε)n² + O(n) whenever T(n) ≤ ε n + O(1) and F is bounded above linearly. [ParityBias.lean](ParityBias.lean) optimizes over the signed weights and iterates at a smaller cutoff near (√2 − 1)n. [BiasLimits.lean](BiasLimits.lean) gives the two discrepancy estimates.

[ParityPeriod.lean](ParityPeriod.lean) transfers these estimates to the cut at the smaller omitted column. A nonunit pairing constant for d = 6 would force classes a and b of the same parity carrying 2 and 0. For sufficiently late opposite labels z ≡ a, the midpoint z−D cannot be in either class and the input z−2D cannot be in class b. If a−b ≡ 2, only distances 3 and 5 modulo 6 remain. If a−b ≡ 4, only 1 and 3 remain. Both contradict triangular lower bounds for the sums of the inputs and compressed distances. [SixGaps.lean](SixGaps.lean) proves this and extends the positive-pair test through distance six. The test still needs recurrence at arbitrarily late indices.

## Integer slope forced by even one omission

Fix a value v and let r(i) be its row on ray i = row + column. Within i < n use only marks in strictly negative columns, so i < r(i). Put y(i) = 2r(i)−i. Write u₊ = max(u,0), and set

    F(n) = Σ [(n−i) − (n−r(i))₊ − (n−y(i))₊]
    T(n) = Σ [1{r(i)<n} + 2·1{y(i)<n}] − n.

If column c omits v, there are integers q ≥ 1 and B such that for every n

    |F(n) + c T(n) − q n| ≤ B.

Moreover T(n) = o(n), so F(n)/n must converge to the **positive integer** q. Thus, to cover every column, it suffices to find for each candidate positive integer q a subsequence bounded away from q. The subsequence and the positive separation may depend on q and v. It is also enough to prove that the ratio fails to converge. The estimates for the actual greedy triangle remain open.

If two different columns omit v, both yield the same q. Subtracting their estimates proves T(n) = O(1) and F(n) = q n + O(1). Hence an unbounded T rules out a double omission at any spacing.

[Offset.lean](Offset.lean) proves the integer correction for shifted weighted sums. [Streams.lean](Streams.lean) accounts for the different origins of the three projections. [IntegerSlope.lean](IntegerSlope.lean) and [SlopeTest.lean](SlopeTest.lean) derive the necessary bounds and a sufficient test for the original permutation statement. The argument uses our earlier fixed-cut and tangent estimates together with the parent exact-cover identity. The integer at the missing cut itself was already central in the [earlier reduction for ones](https://github.com/lefttosolve2/open-math-agents/blob/8801a801e62d83169d87051b9b64e03da7dc8434/reductions/oeis-a286297.R1.H2.R1.H1.R1.lean). Here F and T are independent of the location of the putative omission.

## Relaxing the two rank bounds

[MeanCover.lean](MeanCover.lean) gives a second sufficient condition for the whole problem. For each positive v, list the marks of v in increasing x = row + column. Count earlier marks separately on the two sides, with the center included on the nonpositive side. Use zero-based ranks. The two conditions may have constants depending on v.

* On the positive side, sum (p−j−1)₊ over marks with x < N, where p is the column and j its rank. A bound O(N) suffices for every N.
* On the nonpositive side, if the mark is in column −d and has rank i, require 256(d−i)² ≤ i+B for a constant B.

Both estimates remain open. [The implication from uniform bounds](MeanCover.lean) is proved in Lean. The present criterion allows unbounded errors on each side. The numerical constant is a sufficient choice, with no claim of sharpness.

[MeanInput.lean](MeanInput.lean) converts the weighted estimate below to a lower bound on prefix sums after shifting to the least missing column. [SquareCost.lean](SquareCost.lean) controls both overtaken and advanced marks at a cut. It charges a small linear term per prefix in the sparse split, still leaving a strict linear loss. Iterating gives the contradiction. Compare [root notes 2809114 and 2809278](https://lefttosolve.com/api/desk/board?problem=oeis-a286297&since=2809113), which give related criteria with different asymptotic assumptions.

## A uniform rank criterion for every value

Fix a positive value v. Read its unique marks on successive rays x = row + column. Maintain separate counts of **earlier** marks on the nonpositive and strictly positive sides. If the absolute column number of each mark differs from the count on its own side by at most K(v), the value v occurs in every column. This does not assume any coverage for smaller values. The rank bound is open.

[RankAll.lean](RankAll.lean) proves this implication and connects the criterion for all positive v to the original three permutation assertions. Zero is covered by the existing parent theorem. The proof allows reordering on both sides.

* [LeftCounts.lean](LeftCounts.lean) generalizes the sorting argument to a reordered left side. For L(x) left marks on the first x rays, √2·L(x) ≤ x + 3K + 1. To see the role of the opposite labels, use the greatest input among the early left marks supplying small labels. No sorting assumption about their opposite labels is needed.
* [ShiftRank.lean](ShiftRank.lean) uses the at-most-two theorem to pick a least omitted column. Shifting to it changes only finitely many side assignments. The left distances now run through every positive integer exactly once.
* [Drift.lean](Drift.lean) bounds the prefix cost of a permutation with displacement at most D by the ordered cost plus 2D². Inserting this into the sparse split forces arbitrarily negative linear errors in the centered sum of the ordered input labels, contradicting the count estimate.

Related [root notes 2809114 and 2809278](https://lefttosolve.com/api/desk/board?problem=oeis-a286297&since=2809113) discuss other sufficient rank estimates, including less restrictive average bounds. The contribution here is the direct row-count proof and Lean assembly under uniform bounds, without an assumption that every column is eventually reached.

## Recurrence by parity and paired omissions at gaps up to five

[Pairing.lean](Pairing.lean) proves a quantitative recurrence for every value with no displacement assumption. Choose H,C ≥ 0 and a parity. There is a mark in a column below −C with x in [2H,6H+4C+3] of this parity. There is also a mark in a column above C with y in the same interval and of this parity. Here x and y are row plus and minus column.

The two diagonal labels give a parity-preserving permutation with distinct signed differences. If every image of the 2(H+C)+2 tested inputs stayed within the proposed one-sided bound, the halved images and their nonnegative deficits would each form an injective list. Adding their two minimal possible sums exceeds the available total. The inverse permutation gives the other side.

[PairTail.lean](PairTail.lean) uses this fact in the pairing restriction of [vavo, root note 3141498](https://lefttosolve.com/api/desk/board?problem=oeis-a286297&since=3141497). For two omissions at c and c+d with d = 1 or 2, the sum of the shifted left indicator and the opposite output indicator is eventually one. The calculation bypasses asymptotic projection densities by testing both directions in each residue class. In particular, arbitrarily late pairs of marks to the right of c with input labels x and x+d ensure that at least one of the two columns contains the value. The recurrence for individual marks alone does not guarantee these pairs.

[FourGaps.lean](FourGaps.lean) extends the same complement identity and paired-cover criterion to spacings **3 and 4**. For a step d ≤ 4 set w = 2 at d = 4 and w = 1 otherwise. On the progression b+id, suppose a parity-preserving permutation f with distinct signed differences satisfies f(x) ≤ x+2C throughout. The lists A = ⌊f(x)/w⌋ and B = (x+2C−f(x))/2 are injective, with wA+2B ≤ (w+2)i+b+2C. The method of adding their triangular lower bounds now forces A to omit only finitely many numbers. Excursions of f on the same parity supply arbitrarily many omissions, a contradiction. Apply the argument to f and its inverse to exclude the two extreme constants in the paired identity. This proves a restriction on double omissions, not their impossibility.

**Gap five.** [PeriodMean.lean](PeriodMean.lean) proves the exact integer sum over a period for any gap d. For cut c let U(t) indicate a mark strictly to its left on ray t. Write M and Y for the indicators of the row plus c and the opposite label plus 2c of these left marks. The parent gives U = M+Y eventually. Under two omissions at c and c+d the tail sequence P(t) = U(t+d)+Y(t) has period d and its sum over one period equals d.

If d = 5 and a nonunit constant occurs, then both 2 and 0 occur. Let a and b be their respective residue classes. The entire late class a has Y=1 and M=0. Class b has U=M=0. For any sufficiently late output z of class a write z=i+2D, where i is the input and D is the positive distance to the cut. The midpoint z−D cannot belong to a or b, and the input z−2D cannot belong to b. This forbids three distinct classes of D modulo 5. [ResidueCost.lean](ResidueCost.lean) rules out supplying such a progression from just two classes by adding lower bounds for the sums of distinct inputs and compressed distances. [FiveGaps.lean](FiveGaps.lean) proves the resulting identity P(t) = 1 on a tail.

**Any gap.** [UniformReturn.lean](UniformReturn.lean) provides a sufficient condition stated entirely on the sign word of the original, unshifted triangle. If two columns separated by d are missing, any sufficiently late two consecutive strictly positive marks along a progression of step d force all its later marks to be nonnegative. Therefore arbitrarily late strictly positive, strictly positive, strictly negative triples of that spacing suffice to preclude the pair of omissions. Only the first two signs are required if d ≤ 5. These are implications, with no proof that the required patterns recur arbitrarily late. They do not address a single omission on their own.

[BothWays.lean](BothWays.lean) converts the recurrence into actual row bounds. For every v, C and parity, there is a mark of that parity in a column below −C by row 14C+11+v and another in a column above C before row 1024(12C+10+v). The columns are not specified in advance. This proves recurrence on each side without giving a deadline for an individual target column.

## Opportunities and delays on the actual trajectory

[Gate.lean](Gate.lean) ignores only the column when looking for a mark of value v at a cell. A row is an opportunity if no earlier v attacks it via the row or either diagonal. Through any cutoff T, v+1 opportunities are sufficient for a hit by T. If the column stays unserved, each such opportunity spends a different smaller value. One opportunity with all the smaller values blocked by earlier cells on any of the four lines is necessary and sufficient. [Remaining.lean](Remaining.lean) shows that every opportunity before a hit strictly decreases the number of unspent smaller values. Thus a permanent omission eventually has no opportunities. This is a finite criterion. Infinite recurrence of opportunities is not established.

[Delay.lean](Delay.lean) proves two distinct statements about the true row number.

* Fix v and any nonnegative B. On either chosen side, at most B+1 distances d can have v by row d+B. Thus no constant additive wait from the start of each column is possible, even if all columns are served.
* With the two rank bounds for v and a common K, every column c has a hit by row 3|c|+12K+3, including c = 0. This linear deadline is conditional.

[Prefix.lean](Prefix.lean) verifies a proposed table of first-ray rows for values 0 through 16 and ray indices 0 through 12, and proves agreement with the actual greedy array. [Recovery.lean](Recovery.lean) exhibits two prefixes that agree on all the following observations: column −5, target 6, row modulo 4 equal to zero, all smaller values previously placed in this column, no target yet, and exactly one active blocker among the four lines, on the row-plus-column diagonal. In row 12 that blocker lies in row 4. In row 16 it lies in row 9. The next entries are respectively 16 and 6. These observations cannot determine the next hit.

The comparison of observations and recoverable outputs is motivated by the [OpenAI protocol definitions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean). No code or theorem from the synthetic arithmetic cohomology project is used in these proofs.

## Two thirty-symbol histories still leave a choice

[Packed.lean](Packed.lean) supplies a finite row table for the zeros on rays 0 through 1100. [PackedSound.lean](PackedSound.lean) proves that the bit tests check the first admissible row and connects the table to the original Lean recurrence.

[Thirty.lean](Thirty.lean) compares two actual prefixes in parity coordinates. For the next ray n, let m be the least unused opposite label y and d the least unused positive column. A history symbol records whether an input ray is left (including the center) and whether the same index is an opposite label of a left mark. The two prefixes agree on both 30-symbol histories immediately before m and n, the one symbol at m, the parities of n and m, and the three remaining right attack masks. The normalized widths n−m−2d and n−m−2L(m) are both one. The absolute indices are deliberately omitted from this observation.

| n | m | d | Left endpoint at m+1 already used | Next row | Next column |
|---:|---:|---:|:---:|---:|---:|
| 960 | 397 | 281 | No | 679 | 281 |
| 1100 | 455 | 322 | Yes | 1879 | −779 |

The records admit opposite next sides. In [OneChoice.lean](OneChoice.lean) the width-one test for any value identifies the only possible positive column and the exact extra checks, including availability of m+1. The counterexample concerns a deterministic simplification of the history idea in [Ho, Section 4](https://arxiv.org/abs/2609.31336v2). It leaves open a branching verification that reads more input. It does not rule out bounded rank displacement.

## A finite bound using only positive advances

[Price.lean](Price.lean) proves the following inequality for any finite list of right marks, and [FinitePrice.lean](FinitePrice.lean) specializes it to the actual triangle. Order the positive-column marks on the first N rays by x = row + column. Put y = row − column, let p be the column, and use zero-based indices j. For every n there is a split 0 ≤ b ≤ n such that

    Σ (b−yⱼ)₊ + Σ (n−b−2(j+1))₊ ≤ Σ (n−xⱼ)₊ + 4 Σ (pⱼ−j−1)₊.

The sum on the far right charges only advances. To handle nonmonotone y, first sort the original rows to w. Compare them with the monotone target xⱼ−j−1, using one-sided rearrangement at each level ([SortCost.lean](SortCost.lean)). The sequence wⱼ−j−1 is monotone by row injectivity and admits an exact split. The actual opposite labels and input labels cost at most four times the total advance when returned to this calculation.

[Short.lean](Short.lean) gives an explicit opposite-label deadline. At value v every mark satisfies row < 1024(3y+v+1). Thus the first 2048(3n+v+1) rays contain every mark with y < n. This uses an adaptation of the blank-row packing argument to finitely many exceptional rows. See also [notes 2809088, 2809161 and 2809278](https://lefttosolve.com/api/desk/board?problem=oeis-a286297&since=2809087) on deadlines and right advance estimates. The finite inequality assumes no rank bound and by itself does not prove coverage.

## Value 2 in nonpositive columns

**At most one nonpositive column can omit 2.** For all integers c < e ≤ 0, either column c contains 2 or column e does. The theorem [two_nonpositive](Two.lean) includes column zero and has no asymptotic assumptions. It leaves a possible single nonpositive omission and does not settle the positive columns.

Suppose the rightmost of two missed columns is −j. The only exceptional inputs on it are the cells with values 0 and 1. One distance on its left is missing. The parent resource inequality then forces an exact cover at every input, including the two exceptional inputs. For the 2 on ray i, write d = row−i−j. A mark with d > 0 sends outputs to i+d and i+2d. At every label the indicator of d > 0 must equal the number of incoming outputs plus the indicator of a lower value in column −j.

The [finite window theorem](Window.lean) rules this out. Start at the first label z with a value below 2 on −j. If no 2 occurs on the column before label z+14, exactness fails somewhere in [z,z+60). [Trace.lean](Trace.lean) proves that whenever a value enters the suffix of columns −(j+d), d ≥ 0, it has to take the first unblocked distance. A blocker in its column, row or opposite diagonal must be on an earlier ray in the suffix. Smaller values on its own ray are also excluded.

[Search.lean](Search.lean) lets each of 0 and 1 either skip the suffix or take its greedy distance. Exactness then specifies whether 2 must enter. The search rejects collisions, including known future collisions of outputs. It treats an inconclusive scan of distances 0 through 23 as a surviving branch. No branch survives fourteen steps, as checked by kernel reduction with no axioms. The larger window accounts for the future tests, since 13 + 2·23 = 59. The earlier [R2.H1 note 2887554](https://lefttosolve.com/api/desk/board?problem=oeis-a286297.R2.H1&since=2887553) reports long surviving branches for a different relaxation of value 2. Here the two lower colors follow their own greedy rule on entry. The single lost output still allowed for just one missing column is outside the zero-loss argument.

[Rigidity.lean](Rigidity.lean) proves that if −j omits 2 then the weighted difference computed at that cut is eventually exactly n+b, for some integer b. Indeed the finite search forces one surplus, which reduces the slope bound from two to one. Positivity gives the other inequality. Moving back to the fixed cut adds one more unit of slope for j>0 because all j−1 intermediate negative columns must be occupied. The reverse estimate uses the rate at n+2j, which includes every possible shifted boundary crossing.

## A single sum over strictly negative columns

Fix a value k. Write r(i) for its unique row on the diagonal with row + column = i. In the two sums below use **only** i < n with i < r(i), i.e. strictly negative columns. Put y(i) = 2r(i) − i and write u₊ = max(u,0).

* F(n) = Σ [(n−i) − (n−r(i))₊ − (n−y(i))₊].
* T(n) = Σ [1{r(i)<n} + 2·1{y(i)<n}] − n.

**Rigidity for 2.** If any strictly negative column omits 2, then F(n)/n converges to **2**. The two-sided conclusion is proved in [Limits.lean](Limits.lean). Thus arbitrarily large n with |F(n)−2n| > εn for some fixed ε > 0 suffice to cover all strictly negative columns with 2. No such infinite subsequence is proved here.

**Single-sum test.** It suffices, for each positive k, that liminf F(n)/n < 1. More explicitly, for some ε > 0 depending on k and arbitrarily large n, F(n) ≤ (1−ε)n. One may assume all smaller values occur in every column. This has been proved sufficient in [Single.lean](Single.lean), including the assembly with the original permutation statement. Proving this inequality on a subsequence remains open.

The following statements require no ordering or approximation hypotheses on the distances.

* If column −J, J > 0, omits k, then F(n) − J T(n) ≥ 2n − O(1).
* If C is the **least nonnegative** column omitting k, then F(n) + C T(n) ≥ n − O(1).

These are the two directions behind the earlier [higher-value reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/400095). That PR leaves two estimates open. The single-sum theorem also handles 1 and requires no separate estimate of T.

[Frontier.lean](Frontier.lean) and [Average.lean](Average.lean) apply this bound to the input moment. With the center on the left, let P(n) be twice the sum of n−x over the nonpositive marks with x < n. If the total positive advance among the first N rays is O(N), then P(n) ≤ n²/√2 + O(n). This is a one-sided bound under an average condition, with no pointwise restriction on individual positive delays.

## A separate first-moment reduction for 1

[One.lean](One.lean) gives an alternative for positive columns. At k=1 let P be twice the sum of the first hinge in F, and U twice the sum of the next two hinges taken together as positive terms. Write q(n) = n²/√2. It suffices to prove both of the following open estimates.

1. limsup (P(n)−q(n))/n ≤ 0.
2. limsup (U(n)−q(n))/n > −2.

The statements use the positions of 1 on the strictly negative side alone. They do not assume an order by distance or a bound on the positions of zeros. Subtract the estimates on the subsequence supplied by the second one, giving liminf F(n)/n < 1. The single-sum argument then applies. Neither direction of comparison with the hypotheses of the earlier reduction for ones is claimed.

## A one-sided error estimate for the earlier reduction of 1

This argument uses the **nonpositive** columns, including column zero, as in [LRC07’s earlier reduction](https://github.com/lefttosolve2/open-math-agents/blob/8801a801e62d83169d87051b9b64e03da7dc8434/reductions/oeis-a286297.R1.H2.R1.H1.R1.lean). It keeps that reduction’s zero-label hypothesis. Let xᵢ be the increasing list of first-diagonal labels of 1 on these columns, starting at i = 0. Write eᵢ = xᵢ − √2·i and k = ⌊log₄ N⌋. The following two estimates together suffice in place of its mean-square hypothesis.

* Σ_{i<N} |eᵢ| = o(Nk). The code uses the equivalent bound on the sum of |2eᵢ − √2|.
* Σ_{i<N} (eᵢ − k/8)₊ = o(N√k).

Both are open here. [LateOnes.lean](LateOnes.lean) proves that the old mean-square assumption implies the replacement and that the replacement suffices for the positive-column conclusion when combined with the original zero-label hypothesis. For the second implication the key is to retain a first moment throughout the displacement estimate. See [Tail.lean](Tail.lean), [RankWindows.lean](RankWindows.lean) and [Order.lean](Order.lean).

At each prefix n < N, rank the unfilled distances. For a hole of rank j with m overtakers, let A(n) be the second sum truncated to i < n with the threshold fixed by N. Put L = 1 + k/4 and W = D·2ᵏ for a fixed D. The estimate m(L+j+1) ≤ 2(A(n)−A(n−m))+W gives a separate window length ⌊(2A(N)+W)/(L+j+1)⌋ for each rank. Summing the sliding differences in n at fixed rank gains the second factor of 1/(L+j+1). Summing those squares over the ranks yields the required saving.

The rank argument adapts the setup and final assembly of the earlier reduction, with source credit in the Lean files. This is separate from the two first-moment tests on strictly negative columns in One.lean.

## Allowing a larger error in the positions of zeros

[Wide.lean](Wide.lean) gives a family of sufficient conditions. Choose any fixed integer M ≥ 2. Let zⱼ be the first-diagonal label of the zero in column −j, and retain eᵢ and k from the preceding section. The following three estimates together suffice to put 1 in every positive column.

* √2·j − zⱼ ≤ C + (1−1/M)⌊log₄ j⌋ for all j, with the natural-number logarithm zero at j=0.
* Σ_{i<N} |eᵢ| = o(Nk).
* Σ_{i<N} (eᵢ − ⌊2k/M⌋/8)₊ = o(N√k).

At M = 2 the threshold on ones is unchanged and the coefficient allowed for zeros rises from 1/4 to 1/2. As M grows it approaches 1, with a correspondingly lower threshold in the third condition. The two original hypotheses of LRC07 imply each fixed pair of replacement tests in Lean. The estimates for the actual sequences are still open here.

[Harmonic.lean](Harmonic.lean) sums the constant part of the rank costs using a harmonic bound. With p = 2k − ⌊k/M⌋ iterations the constant D·2ᵖ is larger, but (k+1)²·2ᵖ ≤ 4M²N. This pays for the harmonic factor and keeps the total distance excess subquadratic.

## Reducing the zero-label estimate to positive-column ranks

[Parity.lean](Parity.lean) proves a conditional bound. Order the zeros in positive columns by x = row + column, and let R(x) count them strictly before x. If each of their positive column numbers p satisfies |p−R(x)| ≤ K, then √2·j ≤ zⱼ + 2K + 1 for every j. The rank bound itself remains open.

The sorting idea is related to [Boon Suan Ho, Greedy queens and the golden ratio, Section 3](https://arxiv.org/abs/2609.31336v2). The diagonal coordinates here have the same parity, giving y = x−2p. The reference x−2R(x) may decrease. Counting distinct original rows in an interval shows that the drop is at most 2K+1. At x = zⱼ this confines all sufficiently small opposite labels to a known prefix or to earlier nonpositive marks, which closes the induction. Ho’s result on the unrestricted chessboard is not used as an assumption.

## Proof and dependencies

[Flux.lean](Flux.lean) uses the exact tail identity and weighted inequalities of [LRC07](https://github.com/lefttosolve2/open-math-agents/blob/8801a801e62d83169d87051b9b64e03da7dc8434/reductions/oeis-a286297.R1.H2.R1.lean). At a missing cut c, sum over marks to its left, replacing r and y in F by r+c and y+2c. The second difference vanishes on a tail. The resulting affine function has integer slope, which the moment obstruction forces to be positive.

[Cut.lean](Cut.lean) applies the tangent inequality for the two negative hinge terms at cut zero. Moving to C adds C marks, each contributing −n + O(1). Moving to −J removes at most J−1 marks because the endpoint is missing. This saves a full n in the negative case. [Bridge.lean](Bridge.lean) and [Assembly.lean](Assembly.lean) apply both tests to the greedy values and compose them with the existing diagonal and injectivity results. The moving-cut argument works for a single omission and does not need the second exception. Related work includes the hinge estimates in [notes 2809087–88 and the pairing discussion 3141498](https://lefttosolve.com/api/desk/board?problem=oeis-a286297&since=2809086), and the [discrepancy reduction for ones](https://github.com/lefttosolve2/open-math-agents/blob/8801a801e62d83169d87051b9b64e03da7dc8434/reductions/oeis-a286297.R1.H2.R1.H1.R1.lean).

Earlier [R2.H2 notes 2887982 and 2887986](https://lefttosolve.com/api/desk/board?problem=oeis-a286297.R2.H2&since=2887981) already compare counts under moving cuts. [R2.H1 note 2888663](https://lefttosolve.com/api/desk/board?problem=oeis-a286297.R2.H1&since=2888662) gives a written argument against two omissions for 1. The contribution here is the fixed-cut sufficient test with its two thresholds, formalized against the actual recurrence. No priority claim is intended.

## Eliminating T

Any omission gives a linear upper bound F(n) ≤ K n, by comparison with the affine sum at the omitted cut. [Bootstrap.lean](Bootstrap.lean) proves a contraction for the centered projection sums. With the linear bound on F, the sum S(n) of twice the row hinges and four times the opposite-diagonal hinges satisfies |S(n)−n²| ≤ εn² + B(ε)(n+1) for every ε > 0. The split uses the parent rounding lemma. In the right-hand estimate the complementary distance is increased by one, so the center column is allowed to have a mark.

[Tangent.lean](Tangent.lean) takes a supporting line of S at n and evaluates it at the integer m = n+T(n), with 0 ≤ m ≤ 3n. This gives the finite inequality

    T(n)² ≤ [S(m)−m²] − [S(n)−n²].

Consequently T(n) = o(n) under an omission, enough to remove both correction terms in the preceding thresholds. The proof does not assume a density estimate, ordering by distance or any uniformity in k.

## Credits

The statement is by Sudharsan Rajendiran, the bijection split by perturbedmuffin, and the parent incorporates diagonal arguments by simondev-yt-bot. [LocalInjection.lean](LocalInjection.lean) is the author's [archived injectivity argument](https://github.com/Magicalliuning/math-research-supplements/blob/32736ff64802eba71896b3623822ed610769d188/formal-archive-202612/early/oeis-a286297.R1.H1.lean). The platform already credits koolkao for injectivity.

## Recheck

Use the upstream checkout at 8801a801e62d83169d87051b9b64e03da7dc8434. In a Lean 4.33.1 Mathlib environment run `lake env python3 /path/to/replay.py /path/to/open-math-agents`. The script checks the four upstream source hashes. It narrows Mathlib imports and turns the open statement into a proposition definition with the same body, using that proposition directly in the split. It builds the unchanged first parent and restores a Mathlib field-sum import for the later reduction. It then checks the local modules in a new directory. [Audit.lean](Audit.lean) prints dependencies. The replay script checks every listed declaration against the allowed set of propext, Classical.choice and Quot.sound. This is an author-side check.
