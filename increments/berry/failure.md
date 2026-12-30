# A necessary reversal at indifference for a low-mean counterexample

Liuning Peng (@Magicalliuning), with OpenAI Codex, 29 December 2026. This concerns the first residual hypothesis of [PR 399828](https://github.com/lefttosolve2/open-math-agents/pull/399828). It is a sufficient test. It does not prove that the test holds in general.

Let $X_r=(pr,(1-p)r)$, $X_r^-=(pr,(1-p)r+1)$, and $Y=(c,d)$. As in the [main bound](README.md), $G_n$ is the advantage of starting on the first arm with $n+1$ total pulls. Write $D_n=\max(-G_n,0)$.

## What a counterexample would require

[FailureTest.lean](FailureTest.lean) proves that if the low-mean hypothesis H1 fails, there are an integer $j\ge2$ and positive real $p,r,c,d$ satisfying

$$
(j+2)p\le1,\quad r+1<c+d,\quad p<\frac{c}{c+d},
\qquad G_{j+1}(X_r,Y)=0,\quad G_j(X_r^-,Y)>0.
$$

The posterior uses one ordinary failure. Even after that failure the first arm has smaller concentration. This differs from a comparison at fixed information or a change of horizon alone. The occurrence of such a reversal would defeat the sufficient test. It need not disprove Berry.

## An unconditional bound on the loss of one trial

[Bound.lean](Bound.lean) and [Barrier.lean](Barrier.lean) give an additional restriction. For arbitrary positive real parameters, let $X=(a,b)$, $Y=(c,d)$, $t=c+d$, $x=a/(a+b)$ and $y=c/t$. For every nonnegative integer $m$,

$$
 b+m\le t\quad\Longrightarrow\quad G_m(X^-,Y)\le G_{m+1}(X,Y).
$$

If $x\le y$, the positive parts satisfy the same comparison under $b+m\le t+1$. In particular the witness in the first section must have

$$
 j\ge3,\qquad r+1<c+d<(1-p)r+j-1.
$$

For the base case, a pull of the second arm raises the expected positive part of its advantage over $x$ by at most $x(1-x)/(t+1)$. This follows by splitting according to the locations of the posterior means relative to $x$. A pull of the first arm cannot reduce its expected positive part. Under $b\le t$ the loss $x/(a+b+1)$ from a failure is at least that second-arm information bound. For the induction, a success leaves $b$ unchanged, a failure increases it by one, and a pull of the other arm increases $t$ by one. The exchange identity preserves all four comparisons because success has the larger positive part and its probability is smaller after a failure. When $x\le y$, an initial string of first-arm failures cannot increase the first mean. At the terminal comparison the left positive part vanishes along this string. Every other path has at least one unit of extra slack. This proves the additional unit for positive parts.

## A stronger restriction using both parameters

Write $e=\min(c,\max(d-c,0))$. [Offset.lean](Offset.lean) and [Wide.lean](Wide.lean) prove the following sharpenings. Each line is sufficient for the indicated inequality. The index $m$ counts subsequent pulls.

| Hypotheses | Conclusion |
| --- | --- |
| $b+m\le t+e$ | $G_m(X^-,Y)\le G_{m+1}(X,Y)$ |
| $b+m\le t+1+e$ | The positive parts obey the same ordering. For $m\ge1$ the signed inequality also holds. |
| $b+m\le t+2+e$ and $x\le y$ | The positive parts obey the same ordering. |

Consequently the same necessary witness must satisfy

$$
j\ge4,\qquad r+1<c+d<(1-p)r+j-2-e.
$$

For the signed bound at index zero, the only new case has $b>t$ and therefore $c<d$. Split the second mean $y$ at the first failure mean and at $x$. Below the first cut one compares the gain after a second-arm success directly. Between the cuts the two distances from $y$ to the endpoints weight the two available estimates. Above $x$ the quadratic term $(y-x)(1-x-y)$ is nonnegative because $y\le1/2$. For the positive part at index zero, only the case below the first cut can contribute, giving one extra unit. After a success of the second arm, $e$ can drop by at most one. A failure of that arm cannot decrease it. These inequalities and the increase in $t$ close the induction. For the final line the first two indices follow separately from ordering and R3's lost_one. At higher indices apply the signed comparison to the second-arm children and the positive comparison to the first-arm success. Only another first-arm failure needs the induction hypothesis.

## Why the test works

1. [Shift.lean](Shift.lean) proves a comparison after success by matching future observations. When $(k+1)p\le1$, one initial success keeps the empirical success count at least as large as the original mean times the number of observations for all the next $k$ observations. Consequently the success child of $X_s$ has at least the action gap of the success child of $X_t$ for $s\le t$, against the same opponent.
2. [Reversal.lean](Reversal.lean) uses the induction hypothesis that $D_k(X_s,Y)\le D_k(X_t,Y)$ for $s\le t\le c+d$. Taking $Y=X_t$ gives a quantitative bound $G_{k+1}(X_s,X_t)\ge(1-p)\max(G_k(X_s^-,X_t),0)$. This settles a tie at equal means. If the observed arm already reaches the opponent's concentration on failure, the previous index and coordinate monotonicity suffice.
3. [Transfer.lean](Transfer.lean) handles the remaining switches. Starting with a nonpositive gap, decrease the opponent's mean to a tie at fixed concentration. The test rules out a gain on failure there and monotonicity transfers the conclusion back. To compare two shortfalls, if the signed gap crosses zero as concentration increases, use continuity to stop at an intermediate tie. This proves the induction on shortfalls. One final application of the equal-mean bound gives the claimed implication.
4. The cases $j=0,1$ are excluded by coordinate ordering and R3's lost_one lemma. The low-mean test only needs smaller indices. For $n+1$ total pulls the proof in Transfer uses $j<n-1$.

The matched-observations method appears in [TommyMaHaoKun's posterior comparisons](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/main/indifference-test-for-berrys-bandit-conjecture/crossing). The continuity and cost argument is related to [that author's earlier reduction at indifference](https://github.com/lefttosolve2/open-math-agents/pull/373569). This test uses a failure at a tie, with the low-mean restriction. The R3 exchange, coordinate ordering and lost_one are credited in the main note.
