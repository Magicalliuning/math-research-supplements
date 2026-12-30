# A prime-power test for an imaginary quadratic discriminant

Write the discriminant as $-d$, where $d>0$ and $d$ is congruent to $0$ or $3$ modulo four. Consider the following condition.

> If $4p^k c=b^2+d$ with $p$ prime, $1\le k\le3$, $4p^k<d$ and $b,c$ nonnegative integers, then $p$ divides both $b$ and $c$.

The point of the condition is that the form $[p^k,b,c]$ would otherwise be primitive. If the form is properly equivalent to the principal form then $p^k$ is the norm of a primitive pair of integers $x,y$. In particular
$$4p^k=(2x+(d\bmod2)y)^2+d y^2.$$
The size bound forces $y=0$. Primitivity now forces $|x|=1$, incompatible with $p^k>1$.

## Consequences

For even $d$, insert the following pairs $(p^k,b)$ into the condition and keep only those with integral $c$. The pairs are $(2,0),(2,2),(4,0),(4,4),(4,2),(8,2),(8,6)$. The remaining even possibilities are $4,8,12,16,28$. The tests with 8 matter, for example $[8,6,3]$ has discriminant $-60$.

For odd $d>28$, the test $(2,1)$ excludes $d\equiv7\pmod8$. Suppose $d$ is composite. Write $d=pm$, where $p$ is its least prime divisor. Then $m\ge p\ge3$, and $m>4$. Since $pm\equiv3\pmod4$, the integer $c=(p+m)/4$ gives the test form $[p,p,c]$. Thus $p\mid c$ and $p\mid m$.

Write $d=p^2 n$. Now $n\equiv3\pmod4$, and $n$ cannot equal $3$, since that would give $p=3$ and $d=27$. The two test forms with leading coefficient $p^2$ and middle coefficients $p$ and $3p$ have integral last coefficients $(n+1)/4$ and $(n+9)/4$. Both would be multiples of the odd prime $p$, although they differ by two. This contradiction leaves only primes congruent to three modulo eight above 28.

For the remaining prime branch, a bound $d\le324$ is enough. The split-witness lemma in SmallDiscriminants gives a prime $4p<d$ with $p\mid t^2+t+(d+1)/4$ outside the small list. Taking $b=2t+1$ forces $p\mid b$ and hence $p\mid d$, impossible for such a prime.

The argument isolates the local norm input and the size estimate. It does not derive either of them from an integral singular modulus.

## Lean verification

[SmallNorms.lean](SerreUniformity/SmallNorms.lean) proves the shape restriction for all d. [NormClassification.lean](SerreUniformity/NormClassification.lean) derives the obstruction from the primitive norm representation and uses [SmallDiscriminants.lean](SerreUniformity/SmallDiscriminants.lean) for the finite prime branch. The size hypothesis concerns only primes congruent to three modulo eight.

Both modules passed single-threaded Lean 4.36.0 checks using existing Mathlib artifacts. The axiom checks for `discriminant_shape`, `obstruction_of_principal` and `class_discriminant_of_bound` printed only the three standard axioms. SmallNorms issued linter suggestions about an unused final tactic on line 77.
