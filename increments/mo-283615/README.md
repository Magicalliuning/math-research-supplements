# mo-283615.R1.H2

Standalone pure-Mathlib Lean 4 proof of `OMA.R_mo_283615_R1.H2` (inversion of the binary digit expansion on the unit interval `(0, 1)`).

## Result

For every real number `y ∈ (0, 1)`,

$$\sum_{k=0}^{\infty} \frac{\operatorname{binDigit}(y, k + 1)}{2^{k + 1}} = y,$$

where `binDigit y n = ⌊2 ^ n * y⌋₊ % 2` (`HasSum`).

## Proof Outline

1. **Floor recurrence** (`floor_two_pow_succ`): For `y > 0`, `2 * ⌊2^k y⌋₊ ≤ ⌊2^(k+1) y⌋₊ < 2 * ⌊2^k y⌋₊ + 2`, so `⌊2^(k+1) y⌋₊ = 2 * ⌊2^k y⌋₊ + binDigit y (k + 1)`.
2. **Exact partial sums** (`partial_sum_eq`): By induction on `N` (using `⌊y⌋₊ = 0` for `y < 1`), the `N`-th partial sum equals `⌊2^N y⌋₊ / 2^N`.
3. **Squeeze to `y`**: Since `y - (1 / 2)^N ≤ ⌊2^N y⌋₊ / 2^N ≤ y` and `(1 / 2)^N → 0`, the partial sums tend to `y`; nonnegativity of the terms yields `HasSum`.

## Verification

- Lean 4.33.1 + Mathlib, `-DautoImplicit=false`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- `#print axioms OMA.solution`: `[propext, Classical.choice, Quot.sound]`.
- Passes upstream `tools/lint.py --code` and full catalog lint.

## Credits

- Problem statement: `@MBMMurad` ([statements/mo-283615.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-283615.lean))
- Reduction `R1`: `@Aranduil` ([reductions/mo-283615.R1.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-283615.R1.lean))
- Original MathOverflow question: https://mathoverflow.net/questions/283615
