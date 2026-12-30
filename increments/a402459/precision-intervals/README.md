# Disjoint precision intervals for odd ternary square shifts

Liuning Peng (@Magicalliuning), 30 December 2026, with OpenAI Codex assistance in the argument, Lean implementation and exposition.

Write $L=2n+e$, $e=0,1$ and $n\ge3$. In a canonical arithmetic window,

$$2y^2+1=2x^2+3^L,\qquad 3^{L-1}\le x^2,\qquad y^2<3^L.$$

Assume $3^{2v}\mid2y^2+1$. These first results do not require internal digit legality.

* For two distinct windows, the integer intervals $[n+1,2v]$ do not intersect.
* A second family of disjoint intervals uses $[n,2v]$ for odd length and $[n+2,2v]$ for even length. Empty intervals are allowed.

[IntervalPacking.lean](IntervalPacking.lean) proves both rules as `OddPacking.meet`. At a common index $k$, both shifted roots solve $2Y^2+1\equiv0\pmod{3^k}$, so they are equal or opposite modulo $H=3^k$. In the odd case $79\cdot3^n<50y<87\cdot3^n$. The three cases $n\le k-2$, $n=k-1$ and $n=k$ put $y/H$ into

$$(0,87/450),\quad (79/150,87/150),\quad (79/50,87/50).$$

Within this union neither opposite residues nor distinct congruent residues occur. The first interval also covers even word lengths when $n\le k-2$. For the other family, $n<k$ allows the first interval to be replaced by $(0,1/3)$ and the third interval to be omitted. The common root fixes the length and the other square.

## Counting actual candidates

For an odd length with $n\ge10$, $n\le2v$ and exact $v=\nu_3(x)$, assume every trit of $x^2$ is 0 or 1. Put $m=n-v$. In this setting the exact valuation of $2y^2+1$ is $2v$. With $m\le M$, the [previous bound](../valuation-frontier/) gives $10001\le n$ and $29v\le225M+995$.

For two such candidates ordered by $v<v'$, disjointness gives $2v<n'$, so $2(v+1-M)\le v'+1-M$. For $N+1$ candidates in strict valuation order we obtain

$$29\cdot 2^N\max(0,10002-2M)\le196M+1024.$$

See `count`, `single` and `at_most_fifteen`. Together with [uniqueness at each valuation](../valuation-frontier/Valuation.lean), these give at most one candidate over the entire range $m\le1856$ and at most fifteen for $m\le5000$. This does not prove existence or settle [OEIS A402459](https://oeis.org/A402459) by Himesh Neupane. See also [the odd zero-remainder step](https://lefttosolve.com/p/oeis-a402459.R3.H1.R1.H2).

## Replay

Keep the adjacent `valuation-frontier` and `hensel-collapse-10000` directories. Run `lake env bash /absolute/path/to/precision-intervals/replay.sh` in a Lean 4.33.1 Mathlib project. The script rebuilds the dependency sources before checking the 27 axiom reports from this file.
