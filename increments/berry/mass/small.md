# A small concentration bound uniform in the horizon and the means

Liuning Peng (@Magicalliuning), 29 December 2026. Research, text and Lean proofs with OpenAI Codex. Partial result on [Berry's conjecture B](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html).

For any positive real Beta parameters with $s=a+b\le t=c+d$ and $x=a/s\ge y=c/t$, the first arm is optimal with $n+1$ total pulls whenever

$$7ns\le 1.$$

The [stronger result](README.md) improves the coefficient 7 to 2. This note presents the shorter argument for 7. There is no upper bound on $t$. The conclusion is weak optimality, including ties. [SmallAll.lean](SmallAll.lean) proves `small_first_mass`. [SmallGuard.lean](SmallGuard.lean) checks the necessary reverse inequality for a counterexample and a 101-pull instance with $x=y=1/2$, $s=1/700$, $t=11/7000$. That instance lies in R3.H2 and violates the earlier sufficient threshold in [the first reduction](../Reduction.lean).

## Loss from commitment

Use the [run scores](../runs.md) $R_h$ with $h$ **total** pulls and their positive difference $S_h$. Let $V_h$ denote optimal value, and let $C_h(A,B)$ require playing $A$ until its first failure or the end, with optimal play after that failure. [Regret.lean](Regret.lean) proves

$$0\le V_h(A,B)-C_h(A,B)=S_h(B,A)\le 1.$$

In fact, the one-step loss is the positive advantage of $B$ and the only possible future loss occurs on success. This gives the original recurrence for $S_h$. Also, when the success parameter of $A$ goes up and its failure parameter goes down, both $V_h$ and $C_h$ increase weakly by at most $h$ times the increase in the mean. Subtract $h\mu(A)$ before induction to prove the upper bounds. The commitment recursion uses the optimal value after failure, making the two inductions compatible.

By monotonicity at fixed concentration it suffices to treat a common mean $p$, with $0<s<t$. Write $X_r=(pr,(1-p)r)$. Let $A$ be $X_t$ after $i\ge1$ successes and $F$ be $X_s$ after those successes. Use the following notation from the [first-failure comparison](../runs.md).

$$M=S_h(A^-,X_s),\qquad L=S_h(F^-,X_t),\qquad W=R_h(A^+,X_s).$$

[Perturb.lean](Perturb.lean) bounds the effect of changing the fresh arm on the loss by $2hp(t-s)$. The two priors have the same first-draw law. After that draw, compare both children to those of the arm with parameters $(pt,(1-p)s)$, applying the preceding mean estimate. [SafetyMargin.lean](SafetyMargin.lean) gives the analogous $hp(t-s)$ bound on changing the arm that has already failed. Thus

$$M-L\le 3hp(t-s).$$

When $M>0$, the clipped identity and monotonicity of the score imply $W-M\ge R_h(X_s,A^-)\ge p(1-hs)$. The second inequality keeps just an initial success followed by further successes.

## Closing the comparison

At a last reversed score comparison along successive successes, the run recursion would force

$$s(t+i)(M-L)> i(t-s)(W-M),\qquad M>0,\quad h\le n.$$

If $t\le1$, use $t+i\le 2i$ and $6hs\le 1-hs$. If $t\ge1$ and $np\ge1$, use $M-L\le 1$, $p(1-hs)\ge6s$ and $t+i\le6i(t-s)$. Both contradict the strict inequality. This is the induction in [Small.lean](Small.lean).

For $t\ge1$ and $np\le1$, $n\ge1$, the earlier sufficient threshold $(1+(n-1)p)s/(s+1)\le t/(t+1)$ holds directly. The base case $n=0$ compares means. [SmallAll.lean](SmallAll.lean) combines these cases with the run-score decision rule and the fixed-concentration comparison.

## Scope and sources

[JasonZhu314's desk note 3252240](https://lefttosolve.com/api/desk/board?problem=finance-berry-two-armed-bandit&since=3252239) gives earlier small-concentration estimates, including a strict gap lower bound for $t\le1/(10n^2)$ and an all-$t$ sufficient range for $s$. The result above enlarges that uniform sufficient range. The estimate on optimal value is related to [TommyMaHaoKun's posterior comparisons](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing). See also [Yu](https://doi.org/10.3150/16-BEJ862) on optimal values, [Zhang and Wu](https://doi.org/10.3390/math11030733) on other parameter ranges, and [R3](https://github.com/lefttosolve2/open-math-agents/pull/386835) for the exchange framework. No priority claim. No conclusion for unrestricted first concentration follows here. See [replay and credits](../README.md).
