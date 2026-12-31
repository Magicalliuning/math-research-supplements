# `b2-tcs-0771.R1.H1`

Verified pure-Mathlib Lean 4.33.1 proof of `OMA.R_b2_tcs_0771_R1.H1`: in a tree `T` rooted at `r`, a nearest vertex `a ∈ S` of any connected vertex subset `S` lies on every path `p : T.Walk r x` (`x ∈ S`), and every vertex `b ∈ p.support` with `T.dist r a ≤ T.dist r b` lies in `S`.

## Proof Outline
1. Pick `u ∈ p.support ∩ S` minimizing `T.dist r u`. Every vertex of `p.takeUntil u` before `u` has strictly smaller distance to `r`, hence lies outside `S`.
2. Concatenating `p.takeUntil u` with the path inside `S` from `u` to `a` gives a simple path `r → a` of length `T.dist r u + q.length = T.dist r a`. Since `T.dist r a ≤ T.dist r u`, `q.length = 0`, so `u = a ∈ p.support`.
3. Splitting `p` at `a` gives `p = p_ra.append p_ax`. Uniqueness of paths in a tree forces `p_ax` to coincide with the path inside `S` from `a` to `x`, while any `b ∈ p_ra.support` with `b ≠ a` has `T.dist r b < T.dist r a`. Hence every `b ∈ p.support` with `T.dist r a ≤ T.dist r b` lies in `S`.

## Verification
- Compiled with Lean 4.33.1 (`lean -DautoImplicit=false`), zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`.
- `#print axioms OMA.solution`: `[propext, Classical.choice, Quot.sound]`.
- `tools/lint.py --code` and full catalog `tools/lint.py ... data/catalog.json`: `{"ok": true, "errors": []}`.
