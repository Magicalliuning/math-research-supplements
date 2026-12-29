# Digit sums of twice the shifted root, for every prefix and carry

Liuning Peng (@Magicalliuning), 29 December 2026. OpenAI Codex assisted with the argument, Lean proofs, checks and exposition.

Write $s_j(v)$ for the sum of the lowest $j$ ordinary ternary digits of $v$. Each digit 2 counts twice. Let $u,k$ be natural numbers such that the lowest $2k$ digits of $u^2$ all belong to $\{1,2\}$. There is **no size bound** on $u$ or its square. Put $a=s_k(2u)$ and $b=s_{2k}(2u)$. Then

$$4s_k(u)\le b^2+2a+5,\qquad 4k\le(a+2)(b^2+2a+5).$$

These are [prefix_mass and cubic](PrefixBound.lean). Thus even the low part of twice the root needs a growing digit sum, with $b=\Omega(k^{1/3})$.

## Application to A402459

In the [long primitive word problem](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2), incrementing a word of length $L$ with digits in $\{0,1\}$ yields a square $y^2$ with no zero digits. The bound holds for every $2k\le L$ and every $u^2\equiv y^2\pmod{3^{2k}}$. One may use either sign of the root modulo the power of three. [word](EveryCarry.lean) uses the list formulation. In a window $2y^2+1=2x^2+3^L$ with $2x^2<3^L$, [first](FirstPrefix.lean) turns a violation into a first digit 2 of $x^2$ at a zero-based index $2\le i<2k$ with $i+1<L$.

For an even-length candidate, use the [R3 split](https://github.com/lefttosolve2/open-math-agents/blob/ab55cd66f1d2c00a60a18a06e964edebe540b0d9/reductions/oeis-a402459.R3.lean) with $u=3^n-y$ and nonnegative blocks $A,B$ satisfying

$$A+c+1=2u,\qquad u^2+B+1=3^n(c+1).$$

If the low $n$ trits of $B$ are binary, then the low $n$ trits of $u^2$ are nonzero. [all_carries](EveryCarry.lean) replaces $a,b$ by $s_j(A)+s_j(c+1)$ at $j=k,2k$, respectively, for every $2k\le n$. In particular

$$4\lfloor n/2\rfloor\le(d+2)(d^2+2d+5),\qquad d=s_n(A)+s_n(c+1).$$

This applies to both zero and positive carries. If $A$ is binary, $s_n(A)$ counts ones in the low $n$ positions. For a fixed bound on $s_n(c+1)$, the number of ones must grow at least on the cube-root scale. These necessary conditions leave the unrestricted conjecture open.

## Proof idea

For nonnegative $z,v$ define $f(z,v)=(z\bmod 3)+2((\lfloor z/3\rfloor+v)\bmod 2)$. Apply it to pairs of square digits, with the same root quotient for both. Write

$$P_k(z,v)=\sum_{j=0}^{2k-1} f(\lfloor z/3^j\rfloor,\lfloor v/3^{\lfloor j/2\rfloor+1}\rfloor).$$

The recurrence in [PairedSum.lean](PairedSum.lean) proves $P_k(z+w,v)\le P_k(z,v)+P_k(w,0)$ by paying for the carry in each column. Also $P_k(2w,0)\le2s_{2k}(w)$. Expanding $(d+3v)^2$ at the lowest digit shows $P_k(V^2,V)\le s_{2k}(V)^2$. The shifted diagonal has the required parity since $v^2\equiv v\pmod2$.

Put $V=2u$ and let $O$ count the odd quotients $\lfloor V/3^i\rfloor$ for $1\le i\le k$. Stripping a digit 1 or 2 from $u^2$ leaves an extra bit in the division of $4u^2+2$ by three. Those bits telescope to give $4O\le P_k(4u^2+2,V)+1\le b^2+3$. Doubling the root gives $2s_k(u)\le a+2O+1$. Finally [square_low](TernarySum.lean) peels the highest digit and bounds $s_k(u^2)\le(a+2)s_k(u)$. Density supplies $k\le s_k(u^2)$.

## Comparison and verification

The parity idea and the zero-carry comparison come from [mn4wdrvvbk-concorde, Elementary power-law digit counts in R3.H2](https://github.com/mn4wdrvvbk-concorde/A402459/blob/ba18fde84814e18ffcc3f0542fdcc0deacb94c39/zero-carry/real/Counts.md). That written argument gives a stronger constant for the whole-square zero-carry case with $2u-1$ binary. Here the square may extend arbitrarily far above the tested prefix. The proof retains two separate truncated sums and permits every carry. No priority or platform acceptance claim is made. [OEIS A402459](https://oeis.org/A402459) is due to Himesh Neupane. The endpoint argument adapts [HalfRuns.window_first](https://github.com/Magicalliuning/math-research-supplements/blob/8b02b5647b2a51313c7397333c8f1f2d97b34891/ternary-squares/lean/TernaryWindow.lean).

Run `lake env bash /path/to/replay.sh` from a Mathlib project using Lean 4.33.1. [TestPrefix.lean](TestPrefix.lean) includes positive-carry and truncation examples. [PrefixAudit.lean](PrefixAudit.lean) prints the dependencies of all 43 named declarations.
