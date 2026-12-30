# Moving the horizon by the prior mass difference

Liuning Peng (@Magicalliuning), 30 December 2026. Mathematics and Lean formalization with OpenAI Codex.

## Uniform finite-horizon statements

For all positive real Beta parameters $(a,b),(c,d)$ with $s=a+b\le t=c+d$ and $a/s\ge y=c/t$, set $N=n+1$ (total pulls) and $T=n+s-t$. The first arm is optimal in **each** of these regions.

* $N\le t-s+8$, at every mean.
* $N\le t-s+9$ if $y\le 1/2$.
* $T\le\max(7,2\lfloor 1/y\rfloor+4)$ and $c\le1$.
* Under the same bound on $T$, one may instead require $(c-1)(T-4)\le2$. A more general scalar test sets $L=d+T-1$ and $z=\min(T-2,L/2)$. When $T\ge2$ it suffices that $(c-1)z(L-z)\le2c(c+L)$. For $T<2$ no scalar test is needed.

The statements are in [MassGap.lean](MassGap.lean) and [FreshPrice.lean](FreshPrice.lean), especially `seven_gap`, `eight_gap_low`, `unit_range`, `easy_drift` and `real_drift_scalar`. The examples include $n=100$, $s=29$, $t=121$, $y=3/10$, and $n=114$, $s=10$, $t=41$, $y=1/40$. Neither prior needs to have integer parameters.

## The count argument

Pair two assignments of the initial priors to a pair of observed histories. At a first crossing below the reference mean, write $i,j$ for the record lengths and $k,l$ for their success counts, with $1\le k<yi$ and $yj\le l$. Let $C$ be the updated larger prior after the first record and $B$ the updated smaller one after the second record. The integer determinant $li-kj$ is at least one. Its real posterior counterpart $B.a\,s_C-C.a\,s_B$ is at least as large.

If $s_B\le s_C$, the finite range in R3 applies. Otherwise put $u=s_B-s_C>0$ and let $h$ count the later pulls. A strict positive gap for $C$ would force $1<h(B.b-C.b)<h(1-y)u$ by the matched-observation estimate. For $i\ge3$, the length bound gives $h+u\le2$. For $i=2$, it gives $h+u\le3$ with $y>1/2$. Either case is impossible. The proof also treats zero later pulls.

For the remaining comparison against a fresh arm, an unpaid strict failure requires at least six later pulls by `long_charge`. The mass order at that event consumes over one additional unit. This yields `short_prior` and the first two uniform bounds.

## Charging successive observations

[Price.lean](Price.lean) uses the potential of [the two-success argument](../two_successes/README.md). When the rival still has the higher mean after its failure the terminal negative average is affine. At the other points a separate bound handles clipping. If $A$ is the fresh arm, the cost criterion uses $z=B.a-A.a$ and $w=A.b+1$. With $x=A.a$ it suffices that

$$(x-1)zw\le2x(x+z+w).$$

An observation can raise the future allowance of either $z$ or $w$ by one. Their sum has a joint budget. Maximizing over $0\le z\le R$ and $0\le w\le L-z$ gives the clipped quadratic at $z=\min(R,L/2)$, as proved in `exact_paid`. For the original problem $R=T-2$ suffices. Restarting at the shorter failure comparison decreases $T$ by at least two.

## Logical scope

Under the open H2 of [the first-obstruction reduction](../contacts/Gate.lean), the proof would cover the entire region $Ty\le2$. This is `early_from_gate`. The conjunction of this entire early region with a possible first reversal only above $Ty=2$ is equivalent to the original conjecture by `split_exact`. The unconditional results are the regions stated at the top. The general case is open here.

See [Berry (1972)](https://doi.org/10.1214/aoms/1177692553), [Weber](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html), [Rishi Popawala, Step 10](https://github.com/Rishi0507/berry-bandit-conjecture-1972/tree/aa2359eb77098d6e927df427e6f201503f664d49) for $N\le t-s+6$, [JasonZhu314's R3](https://github.com/lefttosolve2/open-math-agents/pull/386835) after TommyMaHaoKun, [JonRad2001's proof](https://github.com/lefttosolve2/open-math-agents/pull/405248) and the [earlier single-failure bounds](../linear.md). These comparisons make no claim of priority. No numerical search is used as a proof.

With Lean 4.33.1 and matching Mathlib available on the search path, run `bash check.sh fresh-directory` here. The [author verification](verification.txt) lists the sources and their axiom checks. The earlier dependency assembly is described in [the posterior comparison](../posterior/README.md).
