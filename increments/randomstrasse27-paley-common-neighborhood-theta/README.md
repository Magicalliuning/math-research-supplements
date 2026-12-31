# `randomstrasse27-paley-common-neighborhood-theta.R1.H1`

Verified pure-Mathlib Lean 4.33.1 proof of `OMA.R_randomstrasse27_paley_common_neighborhood_theta_R1.H1` (a dual SDP bound with per-vertex absolute edge-error budgets for `ϑ(Gᶜ)`).

## Proof Outline
Given `X` feasible for `ϑ(Gᶜ)`, `D.PosSemidef`, and `s, t : ℝ` satisfying
`s + D i i + ∑_{j : G.Adj i j} |s + D i j| ≤ t` for all `i : V`:
1. Define the symmetric matrix `M` with `M i i = t - s - D i i`, `M i j = -(s + D i j)` on edges `G.Adj i j`, and `M i j = 0` on non-edges `i ≠ j`.
2. Rewrite `2 vᵀ M v` as `2 ∑_i (M i i - ∑_{j : G.Adj i j} |M i j|) v_i^2 + ∑_{i, j : G.Adj i j} (|M i j|(v_i^2 + v_j^2) + 2 M i j v_i v_j) ≥ 0`, establishing `M.PosSemidef`.
3. Since `X.PosSemidef` and `(M + D).PosSemidef`, `0 ≤ (X * (M + D)).trace = ∑_{i, j} X i j (M i j + D i j) = t * X.trace - s * ∑_{i, j} X i j = t - s * ∑_{i, j} X i j`, giving `s * ∑_{i, j} X i j ≤ t`.

## Verification
- Compiled with Lean 4.33.1 (`lean -DautoImplicit=false`), zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`.
- `#print axioms OMA.solution`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and full catalog `tools/lint.py ... data/catalog.json`: `{"ok": true, "errors": []}`.
