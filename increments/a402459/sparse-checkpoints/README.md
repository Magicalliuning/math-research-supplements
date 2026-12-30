# Nineteen precision checks for high valuations in A402459

Liuning Peng (@Magicalliuning), 30 December 2026. OpenAI Codex assisted with the argument, formalization, tests and exposition.

## Result

Let $L=2n+e$ with $e\in\{0,1\}$. Suppose the original word of length $L$ has trits 0 or 1, leading trit 1 and value $x^2$. Incrementing each trit gives $y^2$. Take $v=\nu_3(x)$.

For $n\ge10$ and $n\le2v$, both length parities satisfy

$$\boxed{n-v\ge5001.}$$

This holds without primitivity or order restrictions. With $n\ge10001$ the estimate needs no internal trit condition at all. It suffices to assume

$$2y^2+1=2x^2+3^L,\quad 3^{L-1}\le x^2,\quad y^2<3^L,\quad 3^{2v}\mid 2y^2+1.$$

See [SparseCheck.lean](SparseCheck.lean), specifically `Checkpoint.large`, `canonical_bound` and `words`.

### Odd zero remainder

For [R3.H1.R1.H2](https://lefttosolve.com/p/oeis-a402459.R3.H1.R1.H2), take $m=n-v$. Assume $10\le v+m$, $m\le v$, $B=u^2+2\cdot3^m u$, $2B<3^{2m}$, all trits of $B$ are 0 or 1, and $2y^2+1=3^{2v}(2(3^m+u)^2+3^{2m+1})$. Then `odd_zero` gives $5001\le m$ and $29v\le225m+995$. In particular $n\ge10002$. The theorem treats both parities of $v$ together and requires no congruence on $u$ modulo 4.

## Argument

The [previous offset bound](../valuation-frontier/) combines an earlier Hensel certificate through $n=10000$ and an integer Padé estimate. It gives $n\ge10001$, $m\ge1139$ and $29v\le225m+995$ in the high-valuation case. For $n\ge10001$ the Padé step applies independently of the digits. If $m\le5000$ it follows that $29n\le254\cdot5000+995$, hence $n\le43827$.

Consider an interval $a\le n\le b$ and $k>b$ with $k+10000\le2a$. Then $k\le2v$ for any putative counterexample with $n-v\le5000$. Write $P=3^k$ and choose $0\le r<P$ satisfying $2r^2+1\equiv0\pmod P$. The same holds for $y$, and $0<y<2\cdot3^n<P$. The two roots are $r$ and $P-r$ by factoring the difference of the two squares, as in [the interval argument](../precision-intervals/).

A single check covers every $n$ in this interval if both residues are at least $2\cdot3^b$. On singleton intervals the exact real sizes allow a second test. The ratio $y/3^n$ is in $(9/10,1)$ or $(79/50,87/50)$. Both residues outside these bands suffice even if the first test does not apply.

The 19 kernel checks use the following consecutive intervals. After the first five entries, consecutive interval widths double up to the final truncated interval.

| First half-length | Last half-length | Precision |
|---:|---:|---:|
| 10001 | 10001 | 10002 |
| 10002 | 10002 | 10004 |
| 10003 | 10004 | 10006 |
| 10005 | 10005 | 10010 |
| 10006 | 10010 | 10012 |
| 10011 | 10014 | 10022 |
| 10015 | 10022 | 10030 |
| 10023 | 10038 | 10046 |
| 10039 | 10070 | 10078 |
| 10071 | 10134 | 10142 |
| 10135 | 10262 | 10270 |
| 10263 | 10518 | 10526 |
| 10519 | 11030 | 11038 |
| 11031 | 12054 | 12062 |
| 12055 | 14102 | 14110 |
| 14103 | 18198 | 18206 |
| 18199 | 26390 | 26398 |
| 26391 | 42774 | 42782 |
| 42775 | 43827 | 75550 |

The function `seed` doubles the working precision with integer arithmetic. Its output is only a proposed witness. At each precision the Lean kernel checks the congruence, the two size tests and the endpoints directly. The proof relies on no external search result.

## Scope and replay

The [original problem](https://oeis.org/A402459) by Himesh Neupane remains open in this work. In particular the result still permits unbounded offsets and lower valuations. [The valuation reduction](https://github.com/lefttosolve2/open-math-agents/pull/408622) uses the earlier lower bound. There is no claim of platform acceptance or priority.

Keep the adjacent `precision-intervals`, `valuation-frontier` and `hensel-collapse-10000` directories and run `lake env bash /absolute/path/to/sparse-checkpoints/replay.sh` in a Lean 4.33.1 Mathlib project. The replay builds the four dependencies and prints and checks the axiom reports for this file. The proof does not use ABC or Vojta.
