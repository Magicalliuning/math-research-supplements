# Uniform radical bounds for OEIS A402459 R3.H2

Liuning Peng (@Magicalliuning), 29 December 2026.

The target [oeis-a402459.R3.H2](https://lefttosolve.com/p/oeis-a402459.R3.H2) asserts
there are no natural numbers $n \ge 2$, $u > 0$, $x$ satisfying
$$2x^2 + 4u \cdot 3^n = (3^n)^2 + 2u^2 + 1, \quad 10u < 3^n, \quad 3 \mid x, \quad u^2 < 3^n \le 2u^2 + 1,$$
with all base-$3$ digits of both $2u - 1$ and $3^n - 1 - u^2$ in $\{0, 1\}$.
Because $u^2 < 3^n$ has half the exponent of $x^2 < 3^{2n}$, applying the
radical-cut engine to $u$ sharpens every length/valuation estimate by a factor of $2$,
and yields a joint bound on square factors of $2u^2 + 1$ and $u$.

## Main theorems (`R3H2Bounds.lean`)

For every integer $m \ge 1$ there exists $L_0$ depending only on $m$ such that for
every witness $(n, u, x)$ with $n > L_0$:

1. **`joint_divisor_bound`.** For any $k, d, t \in \mathbb{N}$ with
   $3^k d^2 \mid 2u^2 + 1$ and $t^2 \mid u$,
   $$(3^k d t)^{2m} < 3^{(m+2)n}.$$
2. **`valuation_bound` ($m \ge 2$).** For any $v$ with $3^v \mid x$,
   $$4mv < (m + 2)n,$$
   so $v_3(x) \le (\frac{1}{4} + o(1))n = (\frac{1}{8} + o(1))L$ (twice as tight as
   the general `radical-cuts` bound $v_3(x) \le (\frac{1}{4} + o(1))L$).
3. **`joint_x_bound` ($m \ge 2$).** For $3^v \mid x$, $3 \nmid d$, $d^2 \mid 2u^2 + 1$,
   and $t^2 \mid u$,
   $$(3^{2v} d t)^{2m} < 3^{(m+2)n}.$$
4. **`block_bounds`.** On $W = 3^n - 1 - u^2$:
   - Every constant block of width $r$ satisfies $2mr < (m+2)n$ ($r \le (\frac{1}{4} + o(1))L$).
   - Every equal block pair of width $r > 0$ at starts $i < i + d$ ($i + d + r \le n$) satisfies
     $2mr < (m+2)n + 2md$ and $4mr + 2mi < (3m+2)n$.
   - Every complementary block pair satisfies $2mr < (m+2)n + 2m(d+1)$ and
     $4mr + 2mi < (3m+2)n + 2m$.

Also `not_dvd_u` proves $3 \nmid u$, `block_comp` proves the digit-complement identity
on blocks, and `to_sfa_eq` in `R3H2Checks.lean` links `Witness` back to the shifted
window equation $2(3^n - u)^2 + 1 = 2x^2 + (3^n)^2$.

## Scope and replay

This is a partial necessary condition on `oeis-a402459.R3.H2` outside the pinned LTS
Lean 4.33.1 environment; it does not compute explicit thresholds $L_0$ and does not
settle `R3.H2` or A402459.

Uses OpenAI's rational ABC (`OAI.NumberTheory.ABC`) via the pinned
`a402459-short-order-abc` / `palomar936` package on Lean `4.35.0-rc2`.
Reused files `PowerABC.lean`, `RadicalCut.lean`, `SquareCut.lean`, `Geometry.lean`,
`Match.lean`, and `Anti.lean` are verbatim from `../radical-cuts`.
