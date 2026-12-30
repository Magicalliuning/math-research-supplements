# A spatial cutoff determined by the duration of the walk

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0.

For the [actual all-south walk](https://oeis.org/A402155), take **any** starting time $a$, duration $h$, and observation site $m$. Set
$$
B_H(m)=\{(x,y): |x-m|\le H,\ 1\le y\le H\}.
$$
Write $A_n(H,m)$ for the sum in [Direction.md](Direction.md) **divided by $\pi$ and restricted to this box**, using the arrows at the end of the first $n$ walks. The central cell contributes zero.

[Horizon.lean](Horizon.lean), `RotorMode.finite_window`, proves for $H\ge4$ and $h\le H^2$
$$
|c(a+h,m)-c(a,m)-h q(m)+A_{a+h}(H,m)-A_a(H,m)|\le 50225045 .
$$
The radius is independent of $a$. In particular $H=\lfloor\sqrt h\rfloor+4$ suffices. Only the two endpoint patterns in $O(h+1)$ cells are used, with no dependence on how far earlier walkers traveled. The additive constants are deliberately loose.

* If the two patterns agree, the window discrepancy is bounded by $50225045$.
* For two windows of the same length, if their starts agree in the box and their finishes agree in the box, their landing counts at $m$ differ by at most $100450090$. A start need not agree with a finish.
* At any fixed $m$, bounded prefix discrepancy is equivalent to uniform boundedness of $A_{a+h}(H,m)-A_a(H,m)$ for all $a,h,H$ in this range. This last bound is open. The box grows with duration, so these matching conditions alone do not give a fixed finite coloring for arbitrarily long windows.

[HighBand.lean](HighBand.lean), `RotorMode.time_log`, sharpens the previous duration estimate to
$$
|c(a+h,m)-c(a,m)-h q(m)|\le (2/\pi)\log(h+1)+50235500 .
$$
The proof uses the actual states at both times. There is no rotor restart.

## Why the cutoff works

[StripMean.lean](StripMean.lean) first bounds the mean low-row angular contribution over any $H$ consecutive target sites by $176$ in absolute value, on any finite set of sites of heights $1$ to $H$ and for arbitrary phase labels. The discrete Cauchy primitive telescopes in the target coordinate. The errors and the two end terms are summable by [the strip bounds](MomentWindow.md). Compare @joaotiagojose's spatial averaging argument in [note 3161971](https://lefttosolve.com/api/desk/board?problem=oeis-a402155.R1.H4&since=3161970).

For the remaining high rows, changing the observation site by at most $3H$ costs at most $61500$ by the inverse-cube tail. Use an interval of $H$ targets within that distance, chosen entirely outside $[-H,H]$. [BandAverage.lean](BandAverage.lean) bounds the actual number of block landings there by $5H$ via the truncated moment and bounds the predicted mass using the Green estimate. The high-row term therefore has bounded change between the two endpoints, uniformly in their absolute times. Cutting off the horizontal tails of the low strip costs at most $4$ per endpoint. The logarithmic estimate uses the signed row variation bound before this last cut.

This continues [Ferudun's spatial comparison](https://oeis.org/A402155/a402155.txt), [the prefix and window tests](PrefixWindow.md) and [the truncated moment](MomentWindow.md). It does not decide [R1.H4](https://lefttosolve.com/p/oeis-a402155.R1.H4).

## Reproduction

After the dependencies listed in [MomentWindow.md](MomentWindow.md), use Lean 4.33.1 with matching Mathlib.
```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in StripMean BandAverage HighBand Horizon
do lean -j1 -o "$m.olean" "$m.lean"
done'
```
[Horizon.txt](Horizon.txt) records the individual checks against verified imports.
