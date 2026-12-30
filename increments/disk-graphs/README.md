# Minimum-Radius Pivot Intersection Shortcut for Disk Graphs (`maximum-clique-disk-graphs-complexity.R1.H1`)

- **Target**: `maximum-clique-disk-graphs-complexity.R1.H1` (from `@iKzN`'s reduction PR [#417315](https://github.com/lefttosolve2/open-math-agents/pull/417315))
- **Proof file**: `maximum-clique-disk-graphs-complexity.R1.H1.lean`
- **Verification**: Lean 4.33.1 (`lean -j2 -M10000 -DautoImplicit=false`), `#print axioms OMA.solution`, and upstream `tools/lint.py`.

## Proof Idea
Pure rational arithmetic (`ℚ`):
1. When `o` lies inside both `(p, r)` and `(q, s)`, the Lagrange identity
   `(u·v)² + (u×v)² = ‖u‖² ‖v‖² ≤ r² s²` gives `u·v ≤ r s`, so `‖p - q‖² = ‖u + v‖² ≤ (r + s)²`.
2. When `‖p - q‖² ≤ max(‖o - p‖², ‖o - q‖²)`, combining `‖o - p‖² ≤ (t + r)²` and `‖o - q‖² ≤ (t + s)²`
   with `0 ≤ t ≤ min(r, s)` immediately yields `‖p - q‖² ≤ (r + s)²`.
