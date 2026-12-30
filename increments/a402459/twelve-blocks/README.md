# `twelve-blocks`: Unconditional 12-Block Ternary Square Density Bound (`U / L ≥ 21/19 > 1.1052`)

Liuning Peng (@Magicalliuning), 29 December 2026.

Pure Mathlib on pinned **Lean 4.33.1** with **zero ABC**, **zero SOS**, **zero `sorry`**,
**zero `native_decide`**, and **zero custom axioms** (`propext`, `Classical.choice`, `Quot.sound` only).

## Breakthrough beyond the 4-block barrier

Previously, the sharpest unconditional unbounded-length ternary square density bound in this
project was `sharp4` (`14 * L ≤ 13 * (t + 1)^2 + 238`, asymptotic `t^2 / L ≥ 14 / 13 ≈ 1.076923`,
with 4-block theoretical ceiling `1 / 2 + 1 / √3 ≈ 1.077350`).

Using a **generic `r`-block prefix/suffix budget framework** (`MultiBlocks.lean`) together with
a **pure-nonnegative degree-3 symmetric tensor certificate on `Fin 12`** (`TwelveCert.lean`,
verified in the kernel on all `364` ordered triples by `decide`), we surpass the 4-block
theoretical ceiling and break the **`1.10` barrier** unconditionally for every length `L`:

### Main Theorems (`TwelveCert.lean`)

For any dense `L`-trit ternary square `y^2 < 3^L` (`wt L (y^2) = L`), with `H = (L + 1) / 2`
and `t = wt H y`:

1. **`dense_twelve_sharp`**:
   $$49983 L \le 45208 t^2 + 180768 t + 5061504 \qquad \left(\frac{t^2}{L} \ge \frac{49983}{45208} \approx 1.105623 > \frac{21}{19}\right).$$
2. **`dense_twelve_pure`** (pure quadratic form, zero linear `t` term):
   $$11 L \le 10 t^2 + 8895 \qquad \left(\frac{t^2}{L} \ge \frac{11}{10} = 1.100000\right).$$
3. **`dense_twelve_binary_sharp`** (`{0, 1}`-only root, `wt2 H y = 0`):
   $$99966 L \le 45208 t^2 + 180768 t + 10123008 \qquad \left(\frac{t^2}{L} \ge \frac{99966}{45208} \approx 2.211246 > \frac{42}{19}\right).$$
4. **`dense_twelve_binary_pure`** (`{0, 1}`-only root, pure quadratic):
   $$11 L \le 5 t^2 + 5004 \qquad \left(\frac{t^2}{L} \ge \frac{11}{5} = 2.200000 > \frac{28}{13}\right).$$

## Credits & Reuse

Reuses `Support.lean`, `FourBlocks.lean`, and `DigitType.lean` verbatim from `sharp4-plus/`.
All generic `Fin r` multi-block budgets (`MultiBlocks.lean`) and the degree-3 12-block
positivity certificate (`TwelveCert.lean`) are newly proved here.

## Verification

```bash
chmod +x replay.sh && ./replay.sh
```
