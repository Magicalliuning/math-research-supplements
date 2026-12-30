# Sharp four-block and digit-type support bounds for ternary squares

Liuning Peng (@Magicalliuning), 29 December 2026.

For any length $L$, set $H = \lceil L / 2 \rceil$, $k = \lfloor H / 4 \rfloor$, and
$$m = \max(0,\, L + 2k - 2H - 2).$$
Suppose a word of $L$ ternary digits in $\{0, 1\}$ becomes $y^2$ when every digit is
increased by $1$. Write $t = t_1 + t_2$ for the number of nonzero ordinary ternary
digits of $y$ below position $H$, split into $t_1$ ones and $t_2$ twos, and put $U = (t+1)^2$.

## Results (pure Mathlib, Lean 4.33.1)

1. **Both middle cross terms capped (`dense_sharp`, `long_word_sharp`).**
   $$12 m U + 4 m^2 \le 3 U^2, \qquad 14 L \le 13 U + 238.$$
   Asymptotically $U \ge \left(\frac{1}{2} + \frac{1}{\sqrt 3}\right) L - O(1) \approx 1.077350\,L - O(1)$
   (rational slope $14/13 \approx 1.076923$), sharpening the earlier four-block bound
   `U^2 ≥ 4mU + m^2` and `18L ≤ 17U + 234` ($18/17 \approx 1.058824$).
   For example, $L = 4900, t = 71$ ($U = 5184$) passes `18L ≤ 17U + 234`
   ($88200 \le 88362$) and fails `14L ≤ 13U + 238` ($68600 > 67630$).

2. **Digit-type refinement (`dense_digit_type`, `long_word_sharp`).**
   $$2L + t_1^2 \le 2 t^2 + t_1 + 2 t_2.$$
   In particular, when $y$ uses only ternary digits $\{0, 1\}$ ($t_2 = 0$),
   **`dense_binary` / `long_word_binary`** doubles the leading constant to
   $$24 m U + 16 m^2 \le 3 U^2, \qquad 28 L \le 13 U + 476,$$
   i.e. $U \ge \left(1 + \frac{2}{\sqrt 3}\right) L - O(1) \approx 2.154701\,L - O(1)$.

3. **Arithmetic-window contrapositive (`first_sharp`).**
   For $2y^2 + 1 = 2x^2 + 3^L$ with $2x^2 < 3^L$, failing either sharp inequality
   forces a first interior digit $2$ of $x^2$ at some $2 \le i < L - 1$.

## Key algebraic identity

With $a, b, c, d \ge 0$, $S = a + b + c + d$, $M \le a(a+2b)$, $M \le d(d+2c)$, and
$3M + 2ad + 2bc \le S^2$, the exact identity
$$S^2 + 4ad + 4bc = 6ad + 2(a+2b)(d+2c) + (a+b-c-d)^2$$
together with AM-GM on $6ad$ and $2(a+2b)(d+2c)$ gives
$$48 M^2 \le 48ad(a+2b)(d+2c) \le (S^2 + 4ad + 4bc)^2 \le (3S^2 - 6M)^2,$$
which simplifies directly to $12MS^2 + 4M^2 \le 3S^4$ (`core_opt`). Shifting
$(a, b, c, d) \mapsto (2a+1, 2b, 2c, 2d+1)$ and $M = 4m$ absorbs the linear terms
with zero slack (`optimize_sharp`).

## Scope and replay

This is a partial necessary condition for [OEIS A402459](https://oeis.org/A402459)
([R2.H1.R1.H2](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2)). It imposes no
primitivity, parity, order, or return assumption, and uses only Mathlib (zero ABC).
It does not resolve H1 or H2.

Run `bash replay.sh` with Lean 4.33.1 and Mathlib on `LEAN_PATH`.
Reused base files `Support.lean`, `FourBlocks.lean`, `Density.lean`, and `Shift.lean`
are verbatim from `../four-block-support`.
