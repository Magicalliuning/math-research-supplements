# `r3-unified-automaton` (OEIS A402459 `R3`)

Pure Mathlib Lean 4.33.1 carry-automaton and cubic lower-bound package unifying all three branches of `R3` (`R3.H1`, `R3.H2`, `R3.H3`). Zero ABC assumptions, zero `sorry`/`axiom`/`admit`/`native_decide`.

## Main Theorems (`Automaton.lean`)

1. **`R3.H2` (`c = 0`) and `R3.H3` (`c > 0`), `2 * u = a + m` with `a ∈ {0, 1}*`**:
   - `wt_automaton_general`: `wt k a ≤ 2 * wt2 k u + ds k m` (via `t ∈ {-1, 0, 1}`, potential `Φ(t) = |t|`).
   - `wt2_two_le_ds_add_one`: `2 * wt2 k u ≤ ds k a + ds k m + 1` (no `{0, 1}` restriction on `a`).
   - `wt_wt2_equiv`: `wt k a ≤ 2 * wt2 k u + ds k m ∧ 2 * wt2 k u ≤ wt k a + ds k m + 1`.
   - `ds_two_u_bound`: `ds k (2 * u) ≤ 2 * wt2 k u + 2 * ds k m`.
   - `r3_h23_cubic` & `r3_even_cubic`: combines `wt_automaton_general` with `PrefixSquare.all_carries` to yield:
     `Bound k (2 * wt2 k u + 2 * ds k (c + 1)) (2 * wt2 (2 * k) u + 2 * ds (2 * k) (c + 1))`.
   - `r3_even_cubic_uniform`: with `W := wt2 n u + ds n (c + 1)`,
     `4 * (n / 2) ≤ (2 * W + 2) * ((2 * W)^2 + 2 * (2 * W) + 5)`,
     giving `wt2 n u + ds n (c + 1) = Ω(n^(1/3))` uniformly across `R3.H2` and `R3.H3`.

2. **`R3.H1`, `2 * u + c = a` with `a ∈ {0, 1}*`**:
   - `wt_automaton_add`: `wt k a ≤ 2 * wt2 k u + ds k c` (via `t ∈ {0, 1, 2}`, linear potential `Φ(t) = t`). Tight at `u = (3^k - 1)/2, c = 1, a = 3^k` (e.g. `u = 4, c = 1, a = 9, k = 3`).
   - `wt_automaton_add_wt`: `wt k a ≤ 2 * wt2 k u + 2 * wt k c`.
   - Note: `ds k (2 * u) ≤ 2 * wt2 k u + 2 * ds k c` is **false** in general (counterexample `u = 4, c = 1, a = 9, k = 2`: `ds 2 8 = 4 > 2`), checked in `Checks.lean`.

## Credits & Reuse

- `TernarySum.lean`, `PairedSum.lean`, `PrefixBound.lean`, and `EveryCarry.lean` are copied verbatim from `publish/increments/a402459/cubic-prefix/` (by Liuning Peng with OpenAI Codex; parity argument builds on `mn4wdrvvbk-concorde/A402459`'s zero-carry digit counts).
- All carry-automaton inequalities are proved independently here.

## Verification

```bash
chmod +x replay.sh && ./replay.sh
```
