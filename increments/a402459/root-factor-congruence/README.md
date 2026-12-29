# Two powers of three in a congruence between the root factors

Liuning Peng (@Magicalliuning), 29 December 2026. OpenAI Codex assisted with proofs, implementation, checks and exposition.

Let $x^2$ have $L$ ternary digits, all 0 or 1, with leading digit 1. Suppose incrementing each digit gives $y^2$. For **all** integers $0<t<u$ and either $e=1$ or $e=-1$,

$$(1+3^u)(y+ex)\not\equiv (1+3^t)(y-ex)\pmod{3^L}.$$

No assumption on the parity or factorization of $L$, the common factor of the roots, or the primitivity of the word is needed. [SlopeResult.lean](SlopeResult.lean) proves this in `TwoPowers.factors` and locates the first internal 2 in `first` when a congruence occurs in an arithmetic window. [SlopeWord.lean](SlopeWord.lean) uses the original digit lists. The [long primitive step](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2) is open. A general candidate has not been shown to give such a congruence.

## Shorter precision

Write $T=3^t$, $W=3^{u-t}$, $X=x^2$. If $t+u<L$, already the congruence modulo $3^{t+u+1}$ forces **all** of

$$u=2t,\quad t\text{ odd},\quad 4t+1<L,\quad 8(X\bmod 3^{4t+1})=T^2(3T-1).$$

This is [short_class](SlopeFull.lean). Multiplying the two linear forms and using the square shift gives divisibility of

$$8(1+T)(1+TW)X+T^2(W-1)^2$$

by $3^{2t+u+1}$. The second linear form contributes at least $t$ extra factors of 3. The shift identity has error divisible by $3^{L+2t}$, so this argument also allows $2t+u+1>L$. The upper digits in this case are padded by zeros.

The [local classification](SlopeMain.lean) divides the comparison into $u-t<t$, equality, and $u-t>t$. In the last case with $t$ even, the truncated residues for $-1/(8(1+T))$ can be obtained by repeating $(T-1)/8$ in width $2t$. The resulting bound in [baseline](SlopePeriod.lean) makes the next correction by $W$ fall in a forbidden interval. In the exceptional case $u=2t$, the residue displayed above is too small to have length $L$ when $L\le4t+1$. For larger lengths the full linear form is even and has magnitude less than $2\cdot3^L$, and equality to zero is excluded by the size window.

## Large indices

If $L\le t+u$, the congruence implies $3^L\mid8(1+T)X+T^2$. This forces $T\mid x$ and $2t<L$. [SlopeEnd.lean](SlopeEnd.lean) uses the upper size bound, parity and a Pell calculation to prove $4t+1<L$. Now $3^L$ divides $T(-Ty+e(T+2)x)$ by the original congruence. Its magnitude is less than $3^L$, and the exact ratio is impossible. See [SlopeBridge.lean](SlopeBridge.lean).

## Scope and verification

The source is [OEIS A402459](https://oeis.org/A402459), Himesh Neupane. The Pell step adapts the author's earlier ReturnCut calculation. The first-digit endpoints adapt [HalfRuns.window_first](https://github.com/Magicalliuning/math-research-supplements/blob/8b02b5647b2a51313c7397333c8f1f2d97b34891/ternary-squares/lean/TernaryWindow.lean). The [signed-root gap](../signed-root-gap/README.md) tests repetitions in one root. The present condition couples both roots. No priority or platform acceptance claim is made.

Run `lake env bash /path/to/replay.sh` from a Lean 4.33.1 Mathlib project. [SlopeChecks.lean](SlopeChecks.lean) tests simultaneous square congruences, including the exceptional residue and a failure one digit later. These are local examples. [SlopeAudit.lean](SlopeAudit.lean) prints the axiom dependencies of all 39 named declarations.
