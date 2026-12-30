# Valuation and suffix reductions for the two long-word parities

Liuning Peng (@Magicalliuning), 30 December 2026, with OpenAI Codex assistance in the mathematics, implementation, checks and exposition.

These are the exact two files in [batch #409118](https://github.com/lefttosolve2/open-math-agents/pull/409118). The parent [#407195](https://github.com/lefttosolve2/open-math-agents/pull/407195) is merged. The base-three question is [OEIS A402459](https://oeis.org/A402459) by Himesh Neupane. The earlier R2 and length reductions are by YizhiJiao and walterreade.

Write $L=2n+e$ with $e=1$ in the first file and $e=0$ in the second. The initial and shifted words are $X=x^2$ and $y^2$. Write $v=\nu_3(x)$.

* **H1** isolates the arithmetic estimates. [Envelope.lean](Envelope.lean) proves them together over both parities using the [sparse precision certificate](../sparse-checkpoints/) and the author's [Hensel band bounds](../hensel-band-collapse/).
* **H2** is the case $n\le2v$. Necessarily $5001\le n-v$ and $29v\le225(n-v)+995$. At each $v$, the low $2v+1$ digits give $D=3^{2v}$. With $P=3^{2v+1}$, the procedure below recovers the shifted root. Its value fixes $L$ and $n$.
* **H3** is the case $n=2v+d$ with $d>0$. For fixed $n,v$ the only input digits needed are the $d$ trits of $B$ following the first nonzero trit of the original square. This gives at most $2^d$ tests. Set $P=3^{n+1}$ and $D=3^{2v}(1+3B)$. For $15\le v\le5000$ one must have $d\ge3$, and for $15\le v\le2000$ one must have $d\ge4$.

Compute $r=(D+\lfloor P/2\rfloor)^{(P+1)/2}\bmod P$ by modular exponentiation. In H3 take the larger of $r,P-r$ for odd length, and the smaller for even length. In H2 use the size test of the [cross-length formula](../suffix-power/). The original square is then fixed by $2X=2y^2+1-3^L$.

Both H2 and H3 ask for a forbidden trit whenever the stated tests pass. These are unproved universal assertions. The author's local verification does not imply platform acceptance.

## Replay

In a Lean 4.33.1 Mathlib environment with the merged module `OMAReductions.R_oeis_a402459_R2_H1_R1_H2_R1` available, run `lake env bash /absolute/path/to/parity-suffixes/replay.sh`. Keep the adjacent `hensel-band-collapse`, `hensel-collapse-10000`, `valuation-frontier`, `precision-intervals` and `sparse-checkpoints` directories. The two proposed reductions each have a single merged parent import. The script checks the reductions and the separate arithmetic estimate. Each estimate can discharge H1 in its corresponding file locally. Distribution of step proofs to the platform depends on its parent-merge rule.
