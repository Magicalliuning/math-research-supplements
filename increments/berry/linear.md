# A linear concentration bound for the low-mean Berry problem

Liuning Peng (@Magicalliuning) with OpenAI Codex. 29 December 2026. Partial result for [Berry's finite-horizon conjecture](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html).

## Result

Let $s=a+b$, $t=c+d$, $x=a/s$, $y=c/t$ for independent beta priors with any positive real parameters. Assume $s\le t$ and $x\ge y$. With $n+1$ pulls available, [LinearLow.lean](LinearLow.lean) proves the first arm is optimal under

$$
ny\le1,\qquad t\ge3n-24.
$$

The sharper sufficient condition in `linear_boundary` is $ny\le1$ and $(c+1)(3n-16)\le4(t+2)$. No separation of the initial concentrations is required. For $n=100$ the simpler threshold is $276$. The Lean example uses means $1/100$ and concentrations $279,280$, inside the range left by [the quadratic condition](low.md).

## Information bound from the lower posterior means

Write $G_m(A,B)$ for the advantage of pulling $A$ with $m+1$ pulls available and $V_m$ for the optimal value of $m$ pulls. Let $z_A,z_B$ be the current means. [Free.lean](Free.lean) proves

$$
G_m(A,B)\le z_A-z_B+z_A\bigl(V_m(A^+,B)-m z_B\bigr).
$$

Indeed the expected value after a free observation of $B$ is at least the initial value, by induction and commutation of observations on distinct arms. An observation of failure on $A$ cannot raise the value, and always playing $B$ guarantees $m z_B$. The usefulness of a free observation is also used in [TommyMaHaoKun's posterior comparisons](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing).

[FloorLaw.lean](FloorLaw.lean) retains a lower bound on **both** posterior means at every step. Suppose each mass is at most $T$ and each success parameter is at least $LT$. If $\alpha\ge0$ and $L\le\alpha T$, after one step the same facts hold at $T+1,L-\alpha$. The stepwise maximum of the two means is at most their sum minus the lower bound. Both means average to themselves under an update, so induction yields

$$
V_m(A,B) \le m(z_A+z_B-L)+\frac{m(m-1)}{2}\alpha .
$$

## Why this gives linear growth

Put $p=y$, $X_r=(pr,(1-p)r)$. The [shortfall comparison](Rival.lean) after the first success of the opponent requires considering $A=X_t^-$ against an opponent $B=(C,D)$ with $C\ge pt+1$, $C+D=t+j$ and $m+1+j\le n$. A positive $G_m(A,B)$ requires $j\ge3$ by [reach_count](RivalCount.lean). Set

$$
z_A=\frac{pt}{t+1},\quad z=\frac{pt+1}{t+2},\quad
T=t+j,\quad L=\frac{pt+1}{T},\quad \alpha=\frac zT.
$$

Apply the posterior bound to $A^+,B$. The two estimates above force

$$
1 < z_A\left[j-1+m z\left(j-2+\frac{m-1}2\right)\right].
$$

If $m\ge j+3$, then $4(j-2+(m-1)/2)\le3n-16$. By the sharper sufficient condition the product of $z$ with the parenthesized expression is at most one. The right side of the strict inequality is then at most $np\le1$. Therefore $m\le j+2$. This implication is [short_after_win](LinearBarrier.lean).

For this remaining range the comparison in [restricted](Rival.lean) is available directly, since $(1-p)t+m\le t+j+2$. Thus both cases in the posterior shortfall induction close. Theorems `diagonal` and `recovery_test` in [LinearLow.lean](LinearLow.lean) separate the propagation from this estimate. Finally $(c+1)(3n-16)\le4(t+2)$ follows from $nc\le t$ and $3n\le t+24$.

The sufficient condition `CannotRecover` in the same file concerns only two posteriors of one concentration. It is proved under the displayed bounds. The [integer recurrence](arithmetic.md) shows it cannot hold in general, which leaves the original problem open. The unrestricted comparison remains open. See [reproduction and credit](README.md) for the pinned inputs and axiom checks.
