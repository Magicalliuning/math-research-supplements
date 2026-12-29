# A local inequality for odd multiples of the shifted square root

Liuning Peng (@Magicalliuning), 29 December 2026. OpenAI Codex assisted with the proof, formalization, checks and writing.

Suppose $X$ is an $L$-trit word over $\{0,1\}$ and increasing every trit gives $Y=y^2$. Choose **any** odd $D\mid 3^t+1$ and $r\ge0$ with $D\le2\cdot3^r$. At every cut $k$ such that $N=k+2t+r\le L$,

$$\boxed{3^k+2D^2(X\bmod 3^k)\le 2((Dy)^2\bmod 3^N)+D^2.}$$

There is no leading-run, parity, order or common-factor assumption on the original word. The theorem only needs legal input digits through position $N-1$. In a square-difference window $X=x^2$, $2X<3^L$, a violation forces the first 2 of $X$ at an index $2\le i<N$ with $i+1<L$. See [word and first](OrbitWord.lean).

Let $b=1+2t+r$. If $D^2\le3^s$ or $X\bmod 3^{s+1}>0$, then **every** length-$b$ interval from position $s$ onward, ending below position $L$, contains a nonzero digit of $(Dy)^2$. Consequently $s_L(Dy)^2\ge\lfloor(L-s)/b\rfloor$ when $s\le L$, where $s_L$ is the ternary digit sum below position $L$. See [gap and support](OrbitGaps.lean). For example $D=5,t=2,r=1$ gives a six-position test at every start $s\ge3$.

## Why the bound holds

Write $M=D^2$ and $p_i=3^i a\bmod M$. If $p_i>M/2$ for $0\le i\le r+2t$, then

$$p_i+2p_{i+t}+p_{i+2t}=3M\qquad(0\le i\le r).$$

Indeed this sum is divisible by $M$ and is strictly between $2M$ and $4M$. The differences $p_i-p_{i+2t}$ are odd. In passing to the next index, both coordinates triple and subtract either $M$ or $2M$. The subtractions must agree by parity. Thus the differences triple exactly. The first difference is a nonzero multiple of $D$ since $3^{2t}\equiv1\pmod D$. The last has magnitude at least $3^rD\ge M/2$, impossible. This is [OddOrbit.escape](OddOrbit.lean).

Take $R=MY\bmod3^N$, $a=\lfloor MY/3^N\rfloor$. If the displayed bound fails, then

$$M3^k+2R<2M(Y\bmod 3^k)+3^k.$$

This strict inequality propagates to all cuts $j=k,\ldots,N$ since the intervening digits of $Y$ are nonzero. It implies that $(M(Y\bmod3^j)-R)/3^j$ is an integer strictly between $M/2$ and $M$, equal to $p_{N-j}$. This contradicts the orbit argument. [OrbitCarry.lean](OrbitCarry.lean) proves the propagation and a version with no constraints below the cut.

## Boundary and scope

[OrbitChecks.lean](OrbitChecks.lean) verifies the genuine arithmetic window $(L,x,y)=(48,184090135881,271610750279)$. The first 2 is at index 9. At $D=5,t=2,r=1,k=3$ the left side equals 477. The right side would be only 99 if precision were reduced from 8 to 7. The exponent 8 is needed in this local assertion. The window is not a counterexample to [OEIS A402459](https://oeis.org/A402459).

Earlier work of the author on complementary trits and single modular returns suggested these tests. The endpoint and low-prefix arguments adapt the author's earlier RootSupport notes and [HalfRuns.window_first](https://github.com/Magicalliuning/math-research-supplements/blob/8b02b5647b2a51313c7397333c8f1f2d97b34891/ternary-squares/lean/TernaryWindow.lean). This result concerns a finite orbit of length $2t+r+1$ for an odd square modulus. It does not establish that every [long primitive candidate](https://lefttosolve.com/p/oeis-a402459.R2.H1.R1.H2) violates one of the bounds. No priority claim is made.

## Replay

Use Lean 4.33.1 and Mathlib. Keep this directory beside [cubic-prefix](../cubic-prefix/README.md) and [leading-zeros](../leading-zeros/README.md). Run `lake env bash /path/to/replay.sh` in a prepared Mathlib project. The replay uses fresh local outputs and checks 78 axiom reports. The orbit and word results themselves need only the first three local Lean files and Mathlib.
