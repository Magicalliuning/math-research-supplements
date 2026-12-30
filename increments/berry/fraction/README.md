# Two ways to isolate the open comparison

Liuning Peng (@Magicalliuning), 30 December 2026. Mathematics and Lean proofs with OpenAI Codex. Partial results on [Berry's finite-horizon conjecture B](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html).

The index $m$ in $G_m$ counts pulls remaining **after** the first action. The signed gap is the value of pulling the left arm first minus that of pulling the right arm first. Write $p_A=A.a/(A.a+A.b)$ for the mean, $s_A=A.a+A.b$ for the mass and $A^+,A^-$ for the two updates.

## A sufficient inequality on a strip

[Fraction.lean](Fraction.lean) reduces the middle step of [PR 408779](https://github.com/lefttosolve2/open-math-agents/pull/408779) to the following inequality at **one horizon**. Take two positive real priors $A=(a,b),B=(c,d)$ and suppose

$$
2<a,\qquad c<a<c+1,\qquad s_A\le s_B+1,\qquad m+s_B+a<3b+3.
$$

Only the sign pattern $G_m(A^-,B)>0>G_m(A,B^+)$ remains. The inequality to prove is

$$
p_B\left(-G_m(A,B^+)\right)\le p_A\left(G_m(A^+,B)-G_m(A^-,B)\right).
$$

The comparison is called `StripTest`. It is **open**. The reduction `strip_pays` is proved. Its proof propagates a signed inequality through the interior of the ordered success counts. At the first step where their order reverses, an integral offset is settled by coordinate order. A fractional offset enters precisely the strip above. The expression $m+s_B+a-3b$ stays constant when $B$ is updated or $A$ succeeds, and decreases by four when $A$ fails. The admissible initial value follows from the horizon restriction of H2 and the one-step loss comparison in R3.

The unrestricted boundary inequality `Rim` is equivalent to the family of clipped comparisons `Edge r` of [the previous note](../offset/README.md). The narrower `StripTest` suffices for H2. Along with H3 in [the reduction](../contacts/Gate.lean), it would imply the full conjecture by `strip_and_late`. Necessity of the strip test for the original problem is not claimed.

## A necessary record with one success

[OnePath.lean](OnePath.lean) gives a second restriction. Let $X,Y$ be positive real priors with common mean $r$ and $s_X\le s_Y$. Suppose $nr\le2$ and the first comparison switches from $G_{n-1}(X,Y)\ge0$ to $G_n(X,Y)<0$. There exist integers $i,m$ with $i+m+1=n$ and $ri\le1$. Set

$$
B=(X.a+1,X.b+i-1),\qquad C=(Y.a+1,Y.b+i-1).
$$

The Lean statement gives these parameters by their success counts and total masses. At the resulting states

$$
G_m(Y^-,B)>0>G_m(Y^-,C),\qquad
G_{m+1}(C,X)>0,\qquad G_{m+1}(C,Y)>0.
$$

It also gives a strict unpaid success comparison. To see the mechanism, keep the observed arm at the larger prior and vary only the fresh arm. The [integral shift](../offset/FirstTools.lean) controls the fresh failure because the two arms now differ by the integer number of observed successes. Once the history has two successes, the signed common-rival comparison applies on the other side as well. Thus only a single success survives, with both strict signs at the same time. See `move_fresh`, `observed_defeat`, `twice_observed`, and `first_exact`.

These are necessary conditions for the reversal. They do not exhibit a reversal or prove that the conditions cannot occur. The index is exactly conserved. The formal existential statement allows $i=0$ in its notation. The stated mass and count conditions and the two opposite signs force different initial arms. The construction starts at $i=1$ and increases $i$ only at failure.

## References and replay

See [Berry (1972)](https://doi.org/10.1214/aoms/1177692553), [R3 by JasonZhu314 after TommyMaHaoKun](https://github.com/lefttosolve2/open-math-agents/pull/386835), [JonRad2001's low-mean proof](https://github.com/lefttosolve2/open-math-agents/pull/405248), and the [earlier comparison](../two_successes/README.md). The two strict signs are a specific comparison of related posteriors. More general forms of monotonicity may fail, as shown in [JonRad2001's results on Conjecture C](https://github.com/JonRad2001/berry-conjecture-c).

With Lean 4.33.1 and matching Mathlib on the search path, run `bash check.sh new-directory`. The modules listed in the [author replay](verification.txt) were built from source with warnings treated as errors. No platform acceptance or priority claim is implied.
