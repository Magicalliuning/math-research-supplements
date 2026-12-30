# Digit-rigidity, parity-lock, and weight bounds for OEIS A402459 R3.H2

Liuning Peng (@Magicalliuning), 29 December 2026.

The target [oeis-a402459.R3.H2](https://lefttosolve.com/p/oeis-a402459.R3.H2) asserts
there are no natural numbers $n \ge 2$, $u > 0$, $x$ satisfying
$$2x^2 + 4u \cdot 3^n = (3^n)^2 + 2u^2 + 1, \quad 10u < 3^n, \quad 3 \mid x, \quad u^2 < 3^n \le 2u^2 + 1,$$
with all base-$3$ digits of both $a = 2u - 1$ and $3^n - 1 - u^2$ in $\{0, 1\}$.
Equivalently (`comp_digits_iff`), every base-$3$ digit of $u^2$ below position $n$
lies in $\{1, 2\}$.

## Results (pure Mathlib, Lean 4.33.1, zero ABC)

Let $\mathrm{wt}(k, x)$, $\mathrm{wt}_1(k, x)$, and $\mathrm{wt}_2(k, x)$ denote the
counts of nonzero, digit-$1$, and digit-$2$ ternary positions of $x$ below $k$.

1. **Mod-4 zero-gap parity lock (`zero_gap_parity_lock`).**
   If every base-$3$ digit of $m$ below $n$ lies in $\{1, 2\}$ and
   $4m = A + 3^{p+r} B$ with $A < 3^p$, $p + r \le n$, and $r \ge 2$, then
   $$A \equiv 2 \pmod{4} \quad\text{and}\quad \forall\, i \in [p, p + r),\; \lfloor m / 3^i \rfloor \bmod 3 = 1.$$

2. **Mod-16 parity lock (`one_run_parity_lock`).**
   Under the same digit hypothesis, if $16m = A + 3^{p+r} B$ with $A < 3^p$,
   $p + r \le n$, and $r \ge 4$, then $A \bmod 16 \in \{2, 6, 8\}$ (never a
   quadratic residue modulo $16$).

3. **Forbidden `0`-runs and `1`-runs in $a = 2u - 1$ (`binary_zero_run_forbid`, `binary_one_run_forbid`).**
   Applying (1) to $4u^2 = (a + 1)^2$ and (2) to $16u^2 = (2a + 2)^2$:
   - No decomposition $a = a_{\mathrm{lo}} + 3^q a_{\mathrm{hi}}$ with $a_{\mathrm{lo}} < 3^p$
     and $q \le n$ can have $(p = 0, q \ge 3)$ or $(p \ge 1, q \ge 2p + 1)$.
   - No decomposition $a = a_{\mathrm{lo}} + (3^q - 3^p)/2 + 3^q a_{\mathrm{hi}}$ with
     $a_{\mathrm{lo}} < 3^p$, $p \le q \le n$, can have $(p = 0, q \ge 5)$ or $(p \ge 1, q \ge 2p + 4)$.

4. **Two-state carry automaton (`wt_a_automaton_bounds`).**
   For $H \ge 1$ and $u > 0$ with $2u - 1 \in \{0, 1\}^*$,
   $$\mathrm{wt}(H, 2u - 1) \le 2\,\mathrm{wt}_2(H, u) + 1, \qquad
     2\,\mathrm{wt}_2(H, u) \le \mathrm{wt}(H, 2u - 1) + 2.$$

5. **Lower bounds on $\mathrm{wt}(n, 2u - 1)$ and $\mathrm{wt}_2(n, u)$:**
   - Elementary logarithmic bound (`wt_a_log_lower_bound`, `wt2_u_log_lower_bound`):
     $$n + 2 \le 2^{\mathrm{wt}(n, 2u - 1) + 2} \le 2^{2\,\mathrm{wt}_2(n, u) + 3}.$$
   - Cubic bound (`wt2_u_cubic_lower_bound`, `witness_wt2_cubic`), linking (4) to
     `PrefixSquare.cubic` from `../cubic-prefix`: for every $2k \le n$,
     $$4k \le (2\,\mathrm{wt}_2(n, u) + 4)\bigl((2\,\mathrm{wt}_2(n, u) + 2)^2 + 2(2\,\mathrm{wt}_2(n, u) + 2) + 5\bigr),$$
     so $\mathrm{wt}_2(n, u) = \Omega(n^{1/3})$.

6. **Sharp `4m` digit inequality (`wt2_le_wt_four_exact`, `wt2_le_wt_four`) and quadratic link (`wt2_u2_le_quadratic_wt2_u`, `witness_summary`).**
   For any $m$ with all base-$3$ digits below $n$ in $\{1, 2\}$,
   $$\mathrm{wt}_2(n, m) \le \mathrm{wt}(n, 4m) \le \mathrm{wt}(n + 1, 4m)$$
   (tight on $m = 3^k - 2 = (2\cdots21)_3$ for every $k \ge 2$, e.g. $m = 79 = (2221)_3$, where $\mathrm{wt}_2(4, 79) = \mathrm{wt}(4, 316) = \mathrm{wt}(5, 316) = 3$). Combining with
   `wt_sq_binary` on $a = 2u - 1$ and (4) yields
   $$\mathrm{wt}\!\left(n,\, u^2 - \frac{3^n - 1}{2}\right) = \mathrm{wt}_2(n, u^2) \le 2\,\mathrm{wt}_2(n, u)^2 + 5\,\mathrm{wt}_2(n, u) + 3.$$

7. **Leading prefixes and modular restrictions (`witness_prefix_and_mod`).**
   - For even $n = 2m$: $13 \cdot 3^{m-2} \le 2u - 1 < 3^{m+1}$ (`a` starts with `111`).
   - For odd $n = 2m + 1$: $3^{m+1} \le 2u - 1$ and $2(2u - 1) < 7 \cdot 3^m$ (`a` starts with `10`).
   - $u \bmod 9 \in \{2, 4, 5, 7\}$, $(2u - 1) \bmod 9 \in \{0, 3, 4\}$, and $(2u - 1) \bmod 27 \ne 0$.

## Scope and prior work

This package establishes partial necessary conditions on `oeis-a402459.R3.H2`; it
does not settle `R3.H2`, `R3.H2.R1.H1`, `R3.H2.R1.H2`, or A402459.
Note that upstream merged `OMA.R_oeis_a402459_R3_H2_R1` (by `@PythonProgrammer77`)
already proves the suffix lower bound $3^{2j+1} \le ((2u-1)\bmod 3^{2j+1}+1)^2+2$ at
odd positions (which subsumes `binary_zero_run_forbid` when $q = 2p+1$ is odd),
as well as $n \ge 93$ and $u \bmod 27 \in \{7, 20\}$; the parity locks (1)-(2),
arbitrary-position `0`-run and `1`-run exclusions (3), automaton identity (4),
cubic bound on $\mathrm{wt}_2(n, u)$ (5), and sharp `wt2_le_wt_four` / quadratic
upper bound on $\mathrm{wt}(n, u^2 - (3^n-1)/2)$ (6) are new.

`TernarySum.lean`, `PairedSum.lean`, and `PrefixBound.lean` are copied verbatim
from `../cubic-prefix`. (Their parity argument builds on
`mn4wdrvvbk-concorde`'s zero-carry digit counts.)

## Replay

Run `bash replay.sh` with Lean 4.33.1 and Mathlib on `LEAN_PATH`.
