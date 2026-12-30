# Complementary half-return chart and mixing-defect bounds for A402459 even lengths

Liuning Peng (@Magicalliuning), 29 December 2026.

For even length $L = 2n$ ($n \ge 2$), let $H = 3^n$ and consider natural numbers
$x, y$ satisfying
$$2y^2 + 1 = 2x^2 + H^2, \qquad 2x^2 < H^2 \le 3x^2.$$
The earlier `half-return-blocks`, `square-period`, and `coupled-returns` packages
parametrize windows where a factor $p \in \{y - x, y + x\}$ divides $w(H - 1)$
for some $w > 0$ with $3 \nmid w$.

## Main results (`PlusChart.lean`, `PlusApps.lean`, `PlusChecks.lean`)

1. **`one_coord_plus` & `one_coord_either`.** Supplies the exact symmetric chart
   `Data n (x^2) D a b` with $D = 4wj \le 16w^2$, $a = 2w^2 - j^2$, $b = j^2 + 2w^2$,
   and $Dy = bH + a$ whenever $p \mid w(H + 1)$ (for all $n \ge 2$). Thus every
   chart-based theorem holds for **either** $p \mid w(H - 1)$ or $p \mid w(H + 1)$.
2. **`gcd_mix_bounds` & `mix_width_bound`.** Unconditionally, for **every**
   even-length window ($n \ge 3$) with `Legal n (x^2)`, put $g = \gcd(x, y)$,
   $p = (y - x)/g$, and
   $$W = g \cdot \min\big(\gcd(p, H + 1),\; \gcd(p, H - 1)\big).$$
   Every signed root return $Ey \equiv r \pmod{T^3}$ ($T = 3^t, t > 0, E = T \pm 1, |r| < T$)
   satisfies
   $$2t \le n, \qquad 3^{\min(n, 3t)} < 16 T W^2, \qquad T < 16 W^2, \qquad (3t \le n \implies T < 4W).$$
3. **`gcd_width_any`, `vanishing_any`, `finite_scale_plus`.** Extends the
   `coupled-returns` width bounds, the rational-ABC $o(n)$ vanishing result, and
   the `half-return-blocks` equal-block bound $3^\ell < 2048^3 w^{12}$ to
   `AnyReturns n x y := Returns n x y ∨ PlusReturns n x y`.
4. **`coprime_plus_implies_minus`.** Clarifies the scope: when $\gcd(x, y) = 1$,
   `PlusReturns` already implies `Returns` (since $j < 4$ and $3 \nmid j$ force
   $j \in \{1, 2\}$). The complementary side genuinely adds new windows when $g > 1$
   (and for arbitrary mixing defect $W$).

## Scope and replay

This is a partial necessary condition on [oeis-a402459.R2.H1.R1.H2](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2).
It does not force $W = 3^{o(n)}$ or eliminate all even-length candidates.
Reused files from `../coupled-returns` run on Lean `4.35.0-rc2` with the pinned
`a402459-short-order-abc` / `palomar936` package.
