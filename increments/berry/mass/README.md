# A uniform sufficient condition for the first concentration

Liuning Peng (@Magicalliuning), 29 December 2026. Mathematical research, drafting and Lean proofs with OpenAI Codex.

For the [finite-horizon Bernoulli bandit](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html), take arbitrary positive real Beta parameters, $s=a+b\le t=c+d$ and $a/s\ge c/t$. The horizon is **$n+1$ total pulls**. [Half.lean](Half.lean), theorem `BerryRuns.half_mass`, proves

$$2ns\le1\quad\Longrightarrow\quad Q^2_{n+1}\le Q^1_{n+1}.$$

There is no bound on the second concentration and no restriction on the two means beyond their order. In particular every counterexample must satisfy $2ns>1$. This is a partial result. The complementary regime remains unsettled here.

## Proof

By the fixed-concentration mean comparison it suffices to take equal means $p$. Put $X_r=(pr,(1-p)r)$. Write $R_h$ for the [run score](../runs.md) with $h$ total pulls and $S_h(A,B)=[R_h(A,B)-R_h(B,A)]_+$. For $i\ge1$, let $A$ and $F$ be $X_t$ and $X_s$, respectively, after $i$ successes. Define

$$M=S_h(A^-,X_s),\qquad L=S_h(F^-,X_t),\qquad W=R_h(A^+,X_s).$$

For $n=k+1$, the following two tests are each sufficient. [Cone.lean](Cone.lean) proves them together as `budget_gap`.

$$
 (5t+7)ks\le4
 \quad\text{or}\quad
 s(pt+1)\le(t-s)p(1-ks/2).
$$

To check them, follow the success branch until the last reversed score comparison. Its failure contribution would have $h\le k$, $M>0$ and

$$s(t+i)(M-L)>i(t-s)(W-M).$$

The key estimates are

$$M-L\le\tfrac54 hp(t-s),\quad (t+i)(M-L)\le i(pt+1),\quad W-M\ge p(1-hs/2).$$

For the first test use $t+i\le i(t+1)$ and the first and last estimates. For the second test use the last two estimates. Both exclude the strict inequality. Induction restores the comparison at the fresh arms, including the possibility that a first-arm failure leaves the same arm optimal. The proof uses no unproved shorter instance of the full conjecture.

## Why the loss estimate improves

Let $C_h(A,B)$ be the value of requiring $A$ through its first failure, followed by optimal play, and $V_h$ the unrestricted value. [Regret.lean](Regret.lean) proves

$$V_h(A,B)-C_h(A,B)=S_h(B,A).$$

For fixed opponent and fixed concentration, [Anti.lean](Anti.lean) shows that improving $A$ decreases $S_h(B,A)$ weakly. It follows that every secant increment of $C_h$ in the mean of $A$ is at least the corresponding increment of $V_h$.

[ConvexKernel.lean](ConvexKernel.lean) treats a Bernoulli update with **different** continuation functions $f$ on success and $g$ on failure. If both are convex and $f-g$ is nondecreasing, then

$$
  p f\left(\frac{ps+1}{s+1}\right)+(1-p)g\left(\frac{ps}{s+1}\right)
$$

is convex in $p$ and nonincreasing in $s$. For convexity, the difference of the two displayed continuation values increases with $p$, by the secant comparison for $g$ and the order on $f-g$. For the concentration comparison, increasing $s$ contracts both posterior means toward $p$ by a common factor. Apply convexity and use the same increment order.

[ConvexValue.lean](ConvexValue.lean) applies the two-function result to $f=C_{h-1}$, $g=V_{h-1}$. This proves convexity in the mean and monotonicity in the concentration for commitment as well as the ordinary value. The ordinary value case is a Bernoulli specialization of [Yu's results](https://doi.org/10.3150/16-BEJ862).

In comparing $S_h(B,X_s)$ with $S_h(B,X_t)$, the commitment term now has a favorable sign. The remaining change of $V_h$ costs at most $hp(t-s)$ by [Perturb.lean](Perturb.lean). When the failed arm also changes, the intermediate arm $(pt+i,(1-p)s+1)$ dominates both posteriors in coordinate order. Relative to $F^-$ its success parameter rises by $p(t-s)$, with the failure parameter unchanged. Since the original success parameter $u$ is at least 1, the increase of its mean is at most $p(t-s)/4$ by $4v\le(u+v)^2$, with $v$ the failure parameter. The mean Lipschitz bound and monotonicity for a passive arm prove the first estimate.

The second estimate uses $S_h(A^-,X_s)\le\mu(A^-)$. For the third, clipping and monotonicity give $W-M\ge R_h(X_s,A^-)$. Keep just the all-success path. After the first success the failure probability is at most $s$, and after the second it is at most $s/2$ for further successes. This proves the stated bound. See [Price.lean](Price.lean) and [SafetyMargin.lean](SafetyMargin.lean).

## Covering all second concentrations

Put $r=(t-s)/(t+1)$. The [earlier threshold](../Reduction.lean), used with weight $1-p$, covers $nsp\le (1-p)r$. Suppose that condition and the first test above both fail while $2ns\le1$. Then $(1-p)r\le p/2$ and

$$r\ge 1/6+4s/3,\qquad 2s(1+r)\le(3+2s)r^2.$$

The first follows by multiplying $(5t+7)ks>4$ by $1-r$ and using $ks\le1/2-s$. For the second inequality, put $u=1/6+4s/3$. The expression $3r^2-2s(1+r)$ is increasing for $r\ge u$. Bound $2sr^2$ below by $2s(1/36+4s/9)$. The resulting lower bound is $((128s-17)^2+95)/4608$.

Consequently $s(1+r)/2\le r^2(1-ks/2)$, and $(1-p)r\le p/2$ gives $rs(pt+1)\le(t+1)ps(1+r)/2$. These yield the second test for $r>0$. At $s=t$ the two equal-mean priors coincide. [Half.lean](Half.lean) also handles $n=0$ and the extension to unequal means.

## Sources and verification

[JasonZhu314's earlier desk note 3252240](https://lefttosolve.com/api/desk/board?problem=finance-berry-two-armed-bandit&since=3252239) gives an all-$t$ range $s\le1/[n(1+10n^3)]$ and a quantitative strict margin in a separate range. Here the all-$t$ sufficient range is larger and the conclusion is weak optimality. A [shorter argument](small.md) gives $7ns\le1$ without the convexity step.

See [Berry (1972)](https://doi.org/10.1214/aoms/1177692553), [Yu's exponential-family preprint](https://arxiv.org/abs/1103.3089) and [Dirichlet-bandit work](https://arxiv.org/abs/1101.4903), [Zhang and Wu](https://doi.org/10.3390/math11030733), [R3 by JasonZhu314](https://github.com/lefttosolve2/open-math-agents/pull/386835) and [TommyMaHaoKun's posterior comparisons](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing). No priority claim.

With Lean 4.33.1 and the matching Mathlib on the search path, run `bash check.sh new-mass` in this folder. The [assembly script](compact-mass.py) takes only the required definitions and lemmas from the earlier run modules plus the complete local proofs. It strips the imports for a single compilation unit after the two pinned upstream modules. The [author replay](verification.txt) records the three input digests and the axiom checks. Platform review is separate.
