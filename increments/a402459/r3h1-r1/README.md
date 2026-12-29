# `r3h1-r1`: Odd-Length Carry Reduction `oeis-a402459.R3.H1.R1`

Liuning Peng (@Magicalliuning), 29 December 2026.

Standalone supplement copy and verification record for our upstream reduction targeting
`lefttosolve2/open-math-agents` (`reductions/oeis-a402459.R3.H1.R1.lean`, parent
`oeis-a402459.R3.H1`).

## Summary of proved results

Writing `u = 3^v * u0` with `3 ∤ u0` in the odd-length branch `oeis-a402459.R3.H1`
(`L = 2 * n + 1`, `x = 3^n + u`, `u^2 = b + 3^n * c`, `2 * y^2 + 1 = 2 * x^2 + 3^(2 * n + 1)`):

1. **Exact 3-adic valuation decomposition (`val_split`, `odd_window`)**:
   - `1 ≤ v`, `v + 3 ≤ n`, `u0 % 2 = 1`, `c % 3 ≠ 2`.
   - `3^(2 * v) ‖ 2 * y^2 + 1` and `(2 * y^2 + 1) / 3^(2 * v) % 3 = 2`.
2. **Repunit factorization and tight window (`odd_window`)**:
   - `d = y - x`, `e = y + x` odd, `2 * d * e + 1 = 3 * (3^n)^2`,
     `3^n < 2 * d`, `1000 * d < 582 * 3^n`, `2581 * 3^n < 1000 * e`, `e < 3 * 3^n`.
3. **Carry-freeze exclusion and high-valuation lock (`kill_c_3_pow_v_succ`, `high_val_lock`)**:
   - `3 * v < n → c ≠ 3^(v + 1)`.
   - `2 ≤ j → 2 * v + j ≤ n → 3^(v + j) ∣ c → 3^j ∣ (u0 - 2) ∧ 3^j + 2 ≤ u0`.
4. **Kernel-checked finite-range elimination (`kernel_small_n`, `check_range_sound`)**:
   - Eliminates every odd-length witness with `n ≤ 15` (`L = 2 * n + 1 ≤ 31`), proving `16 ≤ n`,
     via low-to-high 3-adic square lifting and 6 exact quadratic-residue filters `{7, 11, 16, 17, 29, 41}`
     on `2 * y^2 + 1` (pure `decide +kernel`, zero `native_decide`).
5. **Clean branch split (`H1`, `H2`, `main`)**:
   - `H1` (`2 * v < n`): `3^(2 * v) ∣ b` and `u0^2 = b / 3^(2 * v) + 3^(n - 2 * v) * c`.
   - `H2` (`n ≤ 2 * v`): eliminates `b = 0` and `c = 3^(2 * v - n) * u0^2`, leaving
     `u0^2 + 2 * 3^(n - v) * u0 ∈ {0, 1}*` and `3^(2 * v) ‖ 2 * y^2 + 1` with `3^n ≤ 3^(2 * v)`.

## Verification (Lean 4.33.1 + Mathlib, CI-exact strict flags)

Verified independently against `OMAStatements.S_oeis_a402459` and `OMAReductions.R_oeis_a402459_R3`:
- `tools/lint.py --code oeis-a402459.R3.H1.R1.lean`: `{"ok": true, "errors": []}`
- `lean -j1 -M10240 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`:
  passed with 0 errors, 0 warnings (`ELAPSED=341.37s`, `MAXRSS=7713660KB`).
- Statement guard + `#print axioms _root_.OMA.R_oeis_a402459_R3_H1_R1.main`:
  `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero custom axioms).

## Honest status

Author-verified and publicly released here; submitted as a single-file reduction PR to
`lefttosolve2/open-math-agents`. Both `H1` and `H2` remain open; this reduction does not settle
`oeis-a402459.R3.H1` or OEIS A402459.
