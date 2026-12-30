# A finite-horizon bound for Berry's Bernoulli bandit

Liuning Peng (@Magicalliuning), 29 December 2026. Mathematical development, drafting and Lean proofs with OpenAI Codex. Partial result. The full conjecture remains open in this work.

[A finite algebraic test](ray/finite/README.md) restricts each rational ray to adjacent tie locations among roots of nonzero rational polynomials of degree at most $2n-1$.

[Two exact ties on a rational ray](ray/README.md) give a midpoint test equivalent to the whole conjecture. Its two end regions are proved. The midpoint test is open.

[A uniform small-concentration theorem](mass/README.md) proves optimality at every mean if $2n(a+b)\le1$, without any upper bound on $c+d$. The horizon is $n+1$.

[A recursion that preserves all first-action decisions](runs.md) reduces the search for a proof to one weighted inequality after a single run of successes and a failure, with an untouched opponent. This applies at every prior mean.

[The equivalent remaining comparison](finalstep.md) combines the bounds at a single transition from a nonnegative to a negative action gap.

[A weighted test at the first failure](allowance.md) further restricts any least violation. In the low-mean case its opponent history must be empty.

## Exact arithmetic and the low-mean test

[An integer recurrence](arithmetic.md) using every positive update size is equivalent to the entire positive-real problem. It certifies a counterexample to a stronger auxiliary test only. [A boundary comparison at a unique tie](tie.md) still suffices for the low-mean remainder.

## A bound for intermediate means

[Posterior count spacing](mesh.md) gives a second quadratic bound. Whenever the means bracket $1-A/B$, the inequality $A(n-2)^2\le4(t+n-1)$ is sufficient. It includes a real interval version, and [Narrow.lean](Narrow.lean) combines the restrictions into an equivalence with the full problem.

## Information retained by the moment bound

[A family of decision tests](probe.md) gives opposite strictly optimal actions after the same first failure, even at identical prior means, joint moment bounds and fixed two-bit disclosure charges. The two individual moments, together with the means, recover the priors.

## A linear bound at low means

[LinearLow.lean](LinearLow.lean) proves the first action is optimal if $ny\le1$ and $t\ge3n-24$. [The sharper statement and derivation](linear.md) track both posterior means through the remaining pulls.

## A uniform quadratic bound at low means

[QuadraticLow.lean](QuadraticLow.lean) proves the action order whenever $ny\le1$ and either $n\le9$ or $(3n-7)^2\le32(t+n-1)$. [Proof and example](low.md). The first mean can also be below $1/n$.

## Earlier quadratic concentration bound at low means

[Uniform.lean](Uniform.lean) proves optimality for all positive real beta parameters with $s\le t$, $n\ge7$, $y\le1/n\le x$ and $2t\ge n^2-5n-1$. Here $x,y$ are the two prior means, $s,t$ are the concentrations and $n+1$ is the total number of pulls. A more general [sufficient condition and proof](uniform.md) covers an interval of means. Both residual branches still have uncovered cases.

## Stronger results

[The two-arm moment bound](moment.md) improves the sufficient condition below in both remaining regions. It also restricts the opponent mean at a necessary low-mean failure reversal to below $3/7$.

## The bound

Use the [Weber formulation](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html) of [Berry's conjecture B](https://doi.org/10.1214/aoms/1177692553). The two independent beta priors have equal mean $p$ and arbitrary positive real concentrations $s,t$. Put $S=s/(s+1)$ and $T=t/(t+1)$. With $n+1$ total pulls, $n\ge1$, define

$$
r_* = \min\left(1,\frac{(1-p)(t+n)}{t(1-p)+n-1}\right).
$$

[Reduction.lean](Reduction.lean) proves that the first arm is optimal whenever

$$
(1+(n-1)p)S\le r_*T.
$$

In particular $r_*=1$ for $np\le1$. Both the inequality and the horizon are non-asymptotic. [Guard.lean](Guard.lean) checks two instances in the strictly open region of R3.H2, at $n=100$. Their $(p,s,t)$ are $(1/100,1/2,3)$ and $(1/5,1/50,3)$.

## Proof

Write $G_k$ for the advantage of starting on the first arm with $k+1$ pulls, and $x,y$ for the current means. The exchange recursion from [R3](https://github.com/lefttosolve2/open-math-agents/pull/386835) subtracts two expected positive parts. Dropping the subtracted term gives an affine upper bound. For $0\le r\le1$ satisfying $r(b+k)\le(1-y)(a+b+k)$, the bound is $G_k\le (1-y)-r(1-x)$. It is nonnegative at all descendants reached by sampling the first arm alone. The martingale identity preserves it under averaging. This is the lemma `chord`.

Taking $r=1-y$ gives $G_k^+\le x(1-y)$. Retaining the whole signed first term in the exchange recursion and applying this cap to the second term gives `lower`, namely $G_k\ge x-y-ky(1-x)$. If the shorter equal-mean gap is nonnegative, monotonicity kills the gain from a second-arm failure. Apply the lower bound after a first-arm success and the affine upper bound after a second-arm success. The result proved in `margin` is

$$
G_n\ge p(1-p)\left[rT-(1+(n-1)p)S\right].
$$

The same $r\le r_*$ stays admissible at every shorter positive index. The threshold on $S$ only weakens. Starting at $G_0=0$ discharges the shorter-horizon premise by induction in `region`. The reduction's `main` now restricts [R3.H2](https://lefttosolve.com/p/finance-berry-two-armed-bandit.R3.H2) to two residual cases, $np\le1$ and $np>1$, each with the strict reverse of this new inequality. Neither residual case is proved. A negative bound gives no counterexample.

## A further reduction at low means

[The failure test](failure.md) derives a necessary event for a low-mean counterexample. At a shorter horizon there must be a tie between actions with unequal means at which an ordinary failure of the lower-mean arm makes that arm strictly optimal. An unconditional bound on the cost of one failure restricts the concentration gap at that tie. The two residual cases remain open.

## Reproduction and credits

[Bridge.lean](Bridge.lean) proves that the original statement is equivalent to the conjunction of these two residual cases. The forward direction specializes the original. The converse applies this reduction, the merged R3.H1 proof and the R3 implication. The theorem `counterexample_iff` also verifies the negative direction. A counterexample exists exactly when one of the two restricted comparisons fails. The [submitted reduction](https://github.com/lefttosolve2/open-math-agents/pull/399828) uses only the implication required by the platform.

Use Lean 4.33.1 with the matching Mathlib on the search path. Run the following from this folder.

```sh
python3 prepare.py new-dir
(cd new-dir && bash ../check.sh)
```

The script downloads five public inputs by commit and digest, removes the challenge placeholder, and substitutes its literal type in R3. It checks that the bridge has the same original proposition. [The clean author replay](verification.txt) checked the four main estimates, reduction, both examples, upstream R3 implication, upstream R3.H1 proof and both equivalences. Platform review is separate.

The statement is by @nlhoahiep. R3 is by @JasonZhu314 and credits @TommyMaHaoKun for exchange and monotonicity. The one-arm positive-part estimate is related to @JasonZhu314's [desk note 3251380](https://lefttosolve.com/api/desk/board?problem=finance-berry-two-armed-bandit&since=3251379). See also [R3.H1 by @chrisneeley](https://github.com/lefttosolve2/open-math-agents/pull/387127), [Zhang and Wu](https://doi.org/10.3390/math11030733) and [posterior comparisons by @TommyMaHaoKun](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/main/indifference-test-for-berrys-bandit-conjecture/crossing). No priority claim.

The [standalone proof of the run recurrence](order/README.md) checks H1 of [PR 400524](https://github.com/lefttosolve2/open-math-agents/pull/400524) under its proposed parent. The weighted inequality H2 is open.

[Two integer-only tests](integer/README.md) split the exact recurrence according to whether the first arm still wins after failure. Their conjunction is equivalent to the original problem.
