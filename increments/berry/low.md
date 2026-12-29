# A uniform quadratic bound for the whole low-mean interval

Liuning Peng (@Magicalliuning), with OpenAI Codex. 29 December 2026. Partial result on [Berry's finite-horizon conjecture](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html).

## Theorem

Let $X=(a,b)$ and $Y=(c,d)$ have independent beta priors with arbitrary positive real parameters. Set $s=a+b$, $t=c+d$, $x=a/s$ and $y=c/t$. Assume $s\le t$ and $y\le x$. Let $n+1$ be the total number of pulls, including the first.

[QuadraticLow.lean](QuadraticLow.lean), theorem `BerryShift.low_uniform`, proves that the first arm is optimal if

$$
ny\le1 \quad\text{and}\quad
\bigl(n\le9\ \text{or}\ (3n-7)^2\le32(t+n-1)\bigr).
$$

The condition covers the entire interval $0<y\le1/n$ for $n\ge1$, including $x=y$ and arbitrarily small concentration gaps. The [earlier quadratic result](uniform.md) asked that the means straddle $1/n$ and that $n^2\le5n+2t+1$. At 101 pulls the present bound needs $t\ge2583.78125$. The checked instance `lower_example` has $s=2599$, $t=2600$, $x=y=1/200$. It also checks strict failure of the earlier sufficient thresholds. No counterexample is asserted.

## Proof

Write $X_r=(pr,(1-p)r)$ with $p=y$, and let $G_m$ be the first action gap for $m+1$ pulls. Write $D_m=[-G_m]_+$ for the cost of forcing the first arm. The proof uses two comparisons of $D_m$. It retains a success count that is lost if the opponent's mean alone is used.

**An interval comparison.** Suppose the opponent has parameters $C,D$ and mass $T=C+D>t+1$. If $(T+h)p\le C$, $(h+1)p\le1$ and

$$
(1-p)t+h\le T+3+\min(p,1/7)T,
$$

then $D_h(X_r,(C,D))$ is nondecreasing for $0<r\le t$. [Rival.lean](Rival.lean) proves this by induction. An ordinary failure at a nonpositive first gap cannot turn it positive under these bounds. Indeed, the [failure comparison](failure.md) would require $h-1\ge4$ and $T+2+\min(C,\max(D-C,0))<(1-p)r+h-1$. The [moment estimate](moment.md) forces $p\le C/T<3/7$, a contradiction. This applies at every intervening concentration. A change of sign is handled by stopping at a tie using continuity. Success of the first arm is ordered by matching later observations.

**A comparison at the actual prior.** Now take $T=t+j$, $1\le j$, $C\ge pt+1$, $h+j\le n$. The crucial hypothesis $C\ge pt+1$ means that the opponent has seen at least one success. [RivalCount.lean](RivalCount.lean) proves the shortfall comparison between the given masses $s,t$ by induction on $h$. At $h=m+1$, if $G_m(X_t^-,(C,D))\le0$, the exchange identity gives the result by applying induction at both opponent children and matching the first success. Here $X_t^-$ denotes one ordinary failure.

Otherwise the matched all-success comparison gives
$$
((1-p)t+1)(t+j+m)<D(t+1+m).
$$
Use $D\le(1-p)t+j-1$ to obtain
$$
t+1<(j-1)pt+m(j-2).
$$
Since $(j-1)p\le1$, we have $j\ge3$. Failure of the preceding interval condition would give $n>9$ and thus $p\le1/7$, followed by $2pt+2j+3<n$. Combining the two strict inequalities and $m\le n-j-1$ gives
$$
2t < 3nj-5n-4j^2+j+5.
$$
Completing the square using $(8j-3n-1)^2\ge0$ contradicts $(3n-7)^2\le32(t+n-1)$. Hence the interval comparison is available whenever the direct induction needs it.

Finally compare the fresh arm at mass $s$ against a fresh copy at $t$. Only the opponent's success branch needs the comparison just proved, starting at $j=1$. Its failure branch has zero shortfall by the previous horizon and coordinate ordering. This proves the equal-mean claim. Raising the first mean at fixed mass proves the general statement. The argument covers $n=0$ directly.

The exchange identity and coordinate ordering are from [R3](https://github.com/lefttosolve2/open-math-agents/pull/386835). The all-success comparison uses [TommyMaHaoKun's matched-history method](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing). See [the main note](README.md) for the earlier results, remaining open cases and reproduction.

**Scope of this contribution.** A stronger numerical bound in this low-mean range can already be inferred on paper from the displayed small-mean inequality in the cited posterior comparisons. For $np\le1$ that inequality at a least violation gives $2(t+2)<(n-3)^2/4$ at its index. This follows by dropping the factor $t/(t+1)$ and maximizing the quadratic. The present proof formalizes a different propagation argument with a weaker quadratic constant. It establishes an unconditional Lean result, with no priority claim for the order of growth.
