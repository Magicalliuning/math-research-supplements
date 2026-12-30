# One short time interval per spatial scale and a one-sided test

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6). 30 December 2026. Apache-2.0.

[Ascent.lean](Ascent.lean) proves a general sequence lemma, `RotorAscent.slab_criterion`. Take a real sequence $f_n$ with bounded single steps and bounded signed Cesàro averages. Suppose rational observations $P_k(n)$ satisfy a uniform comparison
$$
|f_v-f_u+P_k(v)-P_k(u)|\le C\qquad(k\ge2,\quad u\le v\le u+4k^2).
$$
Then $f$ is bounded in absolute value if and only if the following property holds.

There is a positive integer $L$ such that for every integer $k\ge2$ the **one prescribed interval**
$$
[4Lk^2,4(L+1)k^2]
$$
contains no increasing sequence of times $t_0<\dots<t_L$ with $P_k(t_{i+1})\ge P_k(t_i)+1$ at every step. The times in the sequence need not be consecutive.

## Reason

If $f$ is bounded, telescope the rises and apply the comparison once to the two end times. Conversely, if a drop of $f$ within the specified interval is large, take successive first drops by $C+1$. Bounded steps control the overshoots. Each first drop forces a unit rise of $P_k$, so the exclusion bounds all downward excursions there.

For every large $n$ the choice $k=\lfloor\sqrt{n/(4L+2)}\rfloor$ places $n$ inside the interval with at least $k^2$ room on both sides. Compare $f_n$ with the future average to bound it above, and with the past average to bound it below. The signed prefix-average bound controls both averages because the interval endpoints are $O_L(k^2)$. Only a finite initial segment remains.

The intended application is to the square-root-scale [terminal-arrow estimates](Horizon.md) for [A402155](https://oeis.org/A402155). This general lemma does not establish the rise exclusion for that walk.

Reproduce with Lean 4.33.1 and matching Mathlib using `lake env lean -j1 Ascent.lean`. The individual check is recorded in [Ascent.txt](Ascent.txt).
