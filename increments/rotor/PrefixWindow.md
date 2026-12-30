# Explicit all-site and elapsed-time bounds for A402155

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0.

Write $e_n(m)=c(n,m)-nq(m)$ for the [south-first walk](https://oeis.org/A402155). The following estimates hold without fixing a site or a starting time.

* [ExplicitLog.lean](ExplicitLog.lean) gives $|e_n(m)|\le\pi^{-1}\log(n+1)+12505700$ for every $n,m$.
* [DeltaLog.lean](DeltaLog.lean) gives $|e_n(m)-e_n(j)|\le (4/\pi)(1+\log(d+4))+25031734$ whenever $|m-j|\le d$.
* [TimeWindow.lean](TimeWindow.lean) gives
$$
|c(a+h,m)-c(a,m)-h q(m)|\le (8/\pi)(1+\log(h+4))+50063469
$$
for **every** $a,h\ge0$ and every integer $m$. No rotor is reset at $a$. The bound depends on the elapsed walkers alone.

[Alper Ferudun, §§3.5 and 3.7](https://oeis.org/A402155/a402155.txt) already proves the logarithmic orders in the first two statements. Our earlier Lean proof of an all-site logarithmic bound is in [LogBoundAll.lean](LogBoundAll.lean). The explicit coefficient above comes from the signed row estimate of [Fields.md](Fields.md) and the height bound of @joaotiagojose. The additive constants are loose. The coefficient is an upper bound. The signed cancellations needed for [bounded discrepancy](https://lefttosolve.com/p/oeis-a402155.R1.H4) remain open.

## Argument

The finite-difference model costs at most $2/(\pi y)$ per row. The actual height is at most $\sqrt{121n}$, giving the first estimate. For the second estimate split at height $d+4$. The lower rows cost two harmonic sums. In the high rows the absolute change per unit translation is at most $20500/(d+4)$, by an inverse-cube shell estimate. The third estimate follows by applying spatial comparison at both endpoints and averaging over $h+1$ consecutive sites. For any finite set of sites the sum of its window counts lies between $0$ and $h$ and the sum of the corresponding probabilities lies between $0$ and $1$. The latter statement is also verified by taking large square inputs in the prefix bound.

## Two local tools

[CauchyPatch.lean](CauchyPatch.lean) expresses the rational angular term by complex inversion. With $z=(x-m)+i(y-1)$ and $w=[r\in\{1,2\}]+i[r\in\{2,3\}]$, the term after division by $\pi$ is $\operatorname{Re}(w/z^2)/\pi$. Replacing $1/z^2$ by $1/z-1/(z+1)$ costs at most $145$ in total absolute error on any finite set of positive-height sites. Inverses at zero are defined as zero. The difference now telescopes in the target coordinate.

[Truncated.lean](Truncated.lean) extends the exact test identity to arbitrary floor values and bounds the contribution of a block at each site for the triangular cutoff $((R-y)^2-x^2)_+$ below height $R$, zero above. Complete turns cancel in the positive region. The four possible partial sums have range at most $4(R-y)$ there. At zero sites monotonicity of the four departure counts gives a nonpositive contribution.

## Reproduction

After [Direction.md](Direction.md) and [Fields.md](Fields.md), with the short height assembly from `geometry.py`, run in a Lean 4.33.1 Mathlib environment
```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in ExplicitLog DeltaLog TimeWindow CauchyPatch Truncated
do lean -j1 -o "$m.olean" "$m.lean"
done'
```
[PrefixWindow.txt](PrefixWindow.txt) reports individual checks on the verified imports. The two style warnings in CauchyPatch concern a redundant ring tactic after simplification.
