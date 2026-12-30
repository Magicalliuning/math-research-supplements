# The low-mean remainder reduces to a single prior and a unique boundary

Liuning Peng (@Magicalliuning) with OpenAI Codex. 29 December 2026. The conditions here are necessary for a counterexample in the low-mean branch of [PR 399828](https://github.com/lefttosolve2/open-math-agents/pull/399828). Excluding the conditions suffices for that branch. Their occurrence alone would not refute Berry.

## Integer observation history

Let $X=(pt,(1-p)t)$ and $Y=(pt+\ell,(1-p)t+j-\ell)$, and set $q=\mu(Y)$. These are the same prior before and after $j$ observations including $\ell$ successes. If the low-mean claim fails, [Duel.lean](Duel.lean) and [SinglePrior.lean](SinglePrior.lean) give a first sign change at index $n=m+1+j$ and a witness satisfying

$$
3\le j,\quad 1\le\ell\le j,\quad m\ge j+3,\quad np\le1,
\qquad 4(t+2)<(pt+1)(3n-16),
$$

$$
t+j+2+\min(p,1/7)(t+j)<(1-p)t+m,
$$

$$
G_m(X^-,Y)>0,\qquad
0<pG_m(X^+,Y)<q G_m(Y^+,X).
$$

The original smaller concentration drops out. The comparison still retains the order of observations. In the induction that orders the cost of a fresh-arm pull, a strict violation first requires $G_m(X^-,Y)>0$. This kills the opponent-failure loss in the preceding comparison by coordinate ordering. The matched success update bounds the positive term below. The induction hypothesis on the opponent-success child bounds the negative term above. The strict weighted comparison follows. This replaces a [false unconditional exclusion](arithmetic.md) of the first inequality by itself.

## The tie

[FailureTie.lean](FailureTie.lean) increases the success parameter of $Y$ at fixed mass $t+j$ to $C$ and decreases the failure parameter to $D$. For $B=(C,D)$, the new witness obeys

$$
C>pt+\ell,\quad C+D=t+j,\quad D>0,\quad
G_m(X^-,B)=0,\quad G_m(X,B)>0,\quad G_{m+1}(X,B)<0.
$$

There is at most one such tie for given $m,j,p,t$. Existence from the preceding witness follows from continuity and a comparison near the high-mean endpoint. Strict coordinate ordering proves uniqueness. The weighted inequality persists while the opponent improves. At the tie the ordinary failure contribution vanishes exactly. The exchange identity forces the last strict sign.

Theorem `tie_suffices` shows that to settle the low-mean branch it suffices to prove $G_{m+1}(X,B)\ge0$ at these ties, even using only $C>pt+1$ and the index and mean restrictions in `TieTest`. This test is still open. It uses an ordinary failure and removal of that failure. The [earlier indifference test](https://github.com/lefttosolve2/open-math-agents/pull/373569) compares replacing a neutral observation by a success. The two updates are different. The numerical search is not part of the Lean proof.
