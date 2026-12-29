# A two-arm moment bound and a stricter necessary test

Liuning Peng (@Magicalliuning) with OpenAI Codex, 29 December 2026. See [the statement and credits](README.md). The results here hold for arbitrary positive real beta parameters and finite undiscounted horizons. The two residual cases of [the reduction](https://github.com/lefttosolve2/open-math-agents/pull/399828) remain open.

## An inequality valid at every state

Write $X=(a,b)$, $Y=(c,d)$, $s=a+b$, $t=c+d$, $x=a/s$, $y=c/t$, and $G_n$ for the advantage of pulling the first arm when $n+1$ pulls remain. Define

$$
M(X)=\frac{ab}{s(s+1)},\qquad
U(X,Y)=x(1-y)-M(X)M(Y).
$$

[Harmonic.lean](Harmonic.lean) proves

$$
\max(G_n(X,Y),0)\le U(X,Y),\qquad
G_n(X,Y)\ge x-y-n U(Y,X).
$$

Both bounds sharpen the corresponding inequalities using $x(1-y)$ alone whenever the correction contributes. The proof works directly with the Bellman recursion. Under one beta update the averages of $x$ and $M(X)$ stay fixed. Hence $U$ averages to itself under either update. It is nonnegative, and $U(X,Y)-U(Y,X)=x-y$. This proves the initial positive-part bound. For the induction drop the nonnegative opponent term in the exchange formula. To get the lower bound, keep the signed first term, charge the opponent at most $U(Y,X)$ per step and average. This gives a necessary condition for $G_n>0$,

$$
\frac{bc}{d} + \frac{nabc}{(s+1)(t+1)} < (n+1)a .
$$

## Improved sufficient condition in both residual regions

For equal prior means $p$, put $X^+=(a+1,b)$ and let $n=k+1\ge1$ count pulls after the first. Take $0\le r\le1$ such that $r(d+k)\le(1-p)(t+1+k)$. Then [Gain.lean](Gain.lean) proves that

$$
\frac{b}{s+1} + k U(Y,X^+) \le r\frac{d}{t+1}
\quad\Longrightarrow\quad G_n(X,Y)\ge0.
$$

This follows from the lower bound after first-arm success and the original affine upper bound after second-arm success. The same two inequalities remain valid at smaller indices, so induction removes the shorter-horizon premise. The old left side was $b/(s+1)+kp b/(s+1)$. For $k>0$ the improvement is strictly positive.

The declarations `inside1` and `inside2` check the strict residual hypotheses and the resulting nonnegative action gap at $n=100$ for $(p,s,t)=(1/100,2/3,3)$ and $(1/5,1/30,3)$ respectively. They witness a strict enlargement of the certified region.

## Restrictions on a failure reversal

Keep the notation of [the failure test](failure.md), where $r$ now denotes the first concentration. [Seven.lean](Seven.lean) proves that a failure of the low-mean claim implies a tie reversal with all the restrictions from `tighter` and

$$
p < \frac c{c+d}<\frac37,\qquad p(c+d)+j < (1-p)j(c+d-r).
$$

For the upper bound let $y=c/(c+d)$ and assume $y\ge3/7$. Apply the necessary condition above after an ordinary failure of the first arm, with $a=pr$ and $b=(1-p)r+1$. Using $j\ge4$, $(j+2)p\le1$ and $c+d>r+1$ gives

$$
\frac34\le\frac cd < (j+2)p\left[\frac r{r+1}-\frac{2r(r+1)}{7(r+2)^2}\right]\le\frac34.
$$

The last inequality follows by clearing positive denominators. For the other restriction, [Witness.lean](Witness.lean) uses the identical-observations comparison of [TommyMaHaoKun](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing). Even after $j$ more successes the failed arm's mean must be capable of exceeding the corresponding mean of the opponent. The inequality follows by multiplying out the posterior fractions and using $p<y$.
