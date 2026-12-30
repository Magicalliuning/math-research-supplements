# Separation of signed repetitions in the shifted root

Liuning Peng (@Magicalliuning), 29 December 2026. OpenAI Codex assisted with proof development, code, checks and writing.

Consider [OEIS A402459](https://oeis.org/A402459) at base three. Let a word of length $L$ with digits 0 and 1 represent $x^2$ and let its digitwise increment represent $y^2$. For $t>0$ put $T=3^t$. Test whether for **either** $D=T-1$ or $T+1$ there is an integer $p$ with

$$|p|<T,\qquad Dy\equiv p\pmod{T^3}.$$

This test uses the low $3t$ digits of the shifted **root**. It includes three identical initial blocks of length $t$, and three blocks with the middle one complemented digitwise and the other two equal, provided the first block is nonzero. See [ExactGap.lean](ExactGap.lean). Signs may differ between tests.

**Theorem.** If the tests hold at $t<u$ and $3t+2\le L$, then

$$2t<u,\qquad 7t\le 3u+1.$$

Only the first $3t+2$ input digits need be legal under the arithmetic identity $2y^2+1=2x^2+3^L$. When $2x^2<3^L$, failure of the second inequality forces the first 2 at an index $2\le i<3t+2$ with $i+1<L$. Indices start at zero. The theorem is uniform in both parities, common factors, and orders. It does not guarantee that two such lengths occur. The long primitive step remains open.

## Argument

1. The identity forces $9\mid x^2$. Write $x^2=9Z$. A lift of the congruence to $9T^3$ would give $9D^2 Z\equiv K\pmod{9T^3}$ with $K=p^2+D^2/2$ and $0<2K\le3D^2$. Split $Z$ into three legal blocks $A,B,C$ of width $t$, starting low. After expanding, the coefficient of $T^2$ in $K/9$ must be 0 or 1 for $D=T-1$, and 0 or $-1$ for $D=T+1$. The block bounds and absence of nonconstant three-term arithmetic progressions in ternary 0/1 words exclude every case. [ThreeParts.lean](ThreeParts.lean) proves this directly.
2. For any even $E$ coprime to 3 with $Ey\equiv q\pmod{9T^3}$, the determinant $Dq-Ep$ is an even multiple of $T^3$. Vanishing would give the impossible lift. Thus $|Dq-Ep|\ge2T^3$. In particular $|E|\le T^2+1$ forces $|q|\ge T^2$. Taking $E=3^u\pm1$ proves $u>2t$. See [Separation.lean](Separation.lean) and [GapApplication.lean](GapApplication.lean).
3. Write $u=2t+v$, $R=3^v$, $D=T+s$, $E=RT^2+r$ with $s,r\in\{-1,1\}$. The two tests imply

$$q+r(T-s)p\equiv (R+r)T^2y\pmod{T^3}.$$

The left side is a multiple $aT^2$ with $|a|\le R$. Since $3\nmid y$ we have $|a|<R$. Consequently $(R+r)y\equiv a\pmod{3^t}$. If $3v+2\le t$ this would be a forbidden lift at width $v$. The result follows. See [Shortening.lean](Shortening.lean), in particular `TernaryGap.seven`, `first_seven` and `word_seven`.

## Context and verification

[The upstream word statement](https://github.com/lefttosolve2/open-math-agents/blob/c6f1bcac64c99544fc15e7d5e54ac0ceb9fc1a1a/reductions/oeis-a402459.R2.H1.R1.lean) uses least-significant digit first. [Earlier work](https://github.com/Magicalliuning/math-research-supplements/tree/8b02b5647b2a51313c7397333c8f1f2d97b34891/ternary-squares) includes spacing criteria for small residues of the input square. The test here is on signed residues of the shifted root. The single-width argument builds on the author's RootWindow and RootFlip calculations, and the endpoints on HalfRuns.window_first. No claim of priority or acceptance by Left to Solve is made.

From a Mathlib project using Lean 4.33.1, run `lake env bash /path/to/replay.sh`. The seven modules rebuild with fresh local outputs. [GapChecks.lean](GapChecks.lean) covers small cases and [GapAudit.lean](GapAudit.lean) checks all 30 named declarations.
