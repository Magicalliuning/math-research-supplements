# A quadratic sufficient condition at low prior means

Liuning Peng (@Magicalliuning) with OpenAI Codex, 29 December 2026. Partial result on [Berry's finite-horizon conjecture](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html). [Lean theorem](Uniform.lean) and [replay instructions](README.md).

Let the two independent beta priors be $X=(a,b)$ and $Y=(c,d)$, with all four parameters positive reals. Write $s=a+b$, $t=c+d$, $x=a/s$, $y=c/t$, and assume $s\le t$ and $y\le x$. Let $n+1$ be the number of pulls including the first.

## Result

[BerryShift.between](Uniform.lean) proves that starting with $X$ is optimal if some $p\in[y,x]$ satisfies

$$
np\le1,\qquad n\le5+pt+\min(p,1/7)(t+1).
$$

This is uniform over the first concentration $0<s\le t$. For $n\ge7$ take $p=\min(x,1/n)$. In particular, [BerryShift.quadratic](Uniform.lean) applies throughout

$$
y\le\frac1n\le x,\qquad 2t\ge n^2-5n-1 .
$$

For $x=y=1/n$ the required second concentration is quadratic in $n$. The sufficient condition $t\ge4(n-1)^3/27$ in [TommyMaHaoKun's posterior comparisons](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing) applies across all means. The present quadratic condition concerns the displayed mean range. It gives no conclusion for $y>1/n$.

For instance, take 101 pulls, $X=(50,4950)$, $Y=(50.01,4950.99)$. Both means are $1/100$, the concentration gap is one, and $t=5001$ exceeds the required $4749.5$. The declaration `near_equal` checks optimality and the strict inequalities putting this instance in the low-mean remainder of [PR 399828](https://github.com/lefttosolve2/open-math-agents/pull/399828), below the preceding cubic threshold.

## Proof

1. Write $X_r=(pr,(1-p)r)$. The shortfall $D_m(X,Y)=\max(-G_m(X,Y),0)$ is the loss incurred by insisting on the first arm. [Slice.lean](Slice.lean) proves that $D_m(X_r,Y)$ is nondecreasing for $0<r\le c+d$ when the opponent has concentration at least $T$ and
   $$(m+1)p\le1,\qquad m+p\le4+(p+\min(p,1/7))T.$$
2. In the inductive step, $m=k+1$. As in the [tie argument](failure.md), compare successes by matching observations, handle a nonpositive gap by moving the opponent mean to a tie at fixed concentration, and handle a change of sign across first concentrations by stopping at an intermediate tie. The opponent concentration never goes below $T$. At a tie with $r+1\ge c+d$, comparison at the previous index uses the new concentration $r+1$, which is still at least $T$.
3. The only remaining obstruction is a tie at which a failure makes the lower-mean arm strictly better. If $r+1<c+d$, [the failure bound](Wide.lean) forces $k\ge4$ and $c+d+2+e<(1-p)r+k$, where $e=\min(c,\max(d-c,0))$. The [moment estimate](Seven.lean) gives $p<c/(c+d)<3/7$, so $e\ge\min(p,1/7)(c+d)$. Combining these inequalities gives $k+p>3+(p+\min(p,1/7))(c+d)$, contradicting the induction range.
4. For the equal-mean first decision, only the shortfall comparison with one fewer pull and an updated opponent is needed. It suffices to take $T=t+1$ and $m=n-1$. The result is exactly the stated condition. The case $n=0$ is immediate. Coordinate monotonicity transfers from the common mean $p$ to the original means $x,y$.

The proof uses R3's exchange and coordinate monotonicity and builds on the [matched-observation argument](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing). Further credits and source links appear in the [main note](README.md). The general conjecture remains open in this work.
