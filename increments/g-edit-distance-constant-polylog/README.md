# `g-edit-distance-constant-polylog.R1.H1`

Lean 4.33.1 proof of the edit-distance lower bound for arbitrary (possibly non-monotone or out-of-bounds) position walks from `g-edit-distance-constant-polylog.R1`.

## Mathematical Outline
1. Single-character deletion/insertion stability of `ED`:
   - `ED (a :: xs) ys ≤ ED xs ys + 1`
   - `ED xs (b :: ys) ≤ ED xs ys + 1`
   - `ED xs ys ≤ ED xs (b :: ys) + 1`
2. Shifting the suffix index `y.drop i` to `y.drop j` changes `ED` by at most `Nat.dist i j` (proved by one-step induction on `|i - j|`, handling `k ≥ y.length` where `y.drop k = []`).
3. Consuming one pair `(a, j)` satisfies `ED (a :: xs) (y.drop j) ≤ (if y[j]? = some a then 0 else 1) + ED xs (y.drop (j + 1))`.
4. Structural induction on the walk `l` generalizing the starting index `i` immediately yields `ED (l.map Prod.fst) (y.drop i) ≤ F y l i`.

## Verification
- Lean 4.33.1 (`lean -j2 -M10000 -DautoImplicit=false`), zero `sorry`, zero warnings.
- `#print axioms OMA.solution`: subset of `[propext, Classical.choice, Quot.sound]`.
- Upstream `tools/lint.py` passes cleanly.
