# Removing the exceptional primes

Write $\omega^2=t\omega-C$ with $t=d\bmod2$, $C=(d+t)/4$ and $d\equiv0,3\pmod4$. Then

$$N(X,Y)=X^2+tXY+CY^2,\qquad4N(X,Y)=(2X+tY)^2+dY^2.$$

Suppose that, outside a finite set, every prime $\ell$ with a root of $N(z,1)$ modulo $\ell$ is itself a norm. Only **one** representation of each such prime is needed. We can remove the exceptional set in the prime-power test.

Let $A=p^k$ and $4Ac=b^2+d$. Suppose $p$ does not divide both $b$ and $c$. Put $y=1$ for $p=2$ and $y=2$ otherwise. For each exceptional prime $\ell$, including 2, at least one of $x=0,1,2$ makes $n=Ax^2+bxy+cy^2$ nonzero modulo $\ell$. Otherwise the second difference gives $\ell\mid2A$. At $p$ this contradicts primitivity because $p\nmid y$, and for $\ell=2\ne p$ the value at 1 is odd. By the Chinese remainder theorem we can choose a single $x$ avoiding all these primes.

Write $X=Ax+\lfloor b/2\rfloor y$. Then $N(X,y)=An$. Every prime factor $\ell$ of $n$ satisfies the root condition, since $\ell>2$ and $y$ is a unit modulo $\ell$. Each such prime has a representation $N(u,v)=\ell$. We may remove this factor from a norm using

$$(uY-vX)((u+tv)Y+vX)=\ell Y^2-v^2 N(X,Y).$$

One factor on the left vanishes modulo $\ell$. Conjugating $u+v\omega$ if needed makes it the first factor. Since $\ell\nmid v$, this implies $\ell\mid (u+tv)X+CvY$ as well. Thus the quotient by $u+v\omega$ has integral coordinates. Every common divisor of the quotient coordinates divides both original coordinates.

Iteration gives $N(r,s)=p^k$ with $p$ not a common divisor of $r,s$. If $4p^k<d$ then $s=0$ and $p\mid r$, a contradiction. In particular this argument uses no ray class character or assumption equating two different choices of prime above $\ell$.

## Checked implications

[Avoidance.lean](SerreUniformity/Avoidance.lean) supplies the Chinese remainder argument. [NormDescent.lean](SerreUniformity/NormDescent.lean) proves the conjugate choice, division and iteration. [PrincipalBySplit.lean](SerreUniformity/PrincipalBySplit.lean) combines them in `small_forms_of_split_norms`.

[CollisionNorm.lean](SerreUniformity/CollisionNorm.lean) and [SplitRoot.lean](SerreUniformity/SplitRoot.lean) supply the preceding step. For large primes away from $2a$, a norm root gives $k$ with $ak^2-bk+c\equiv0\pmod\ell$. If every such neighbour $(\tau+k)/\ell$ is equivalent to $\tau$ under the modular group, the determinant of the resulting fixed matrix represents $\ell$ by the principal norm. The orbit condition remains an input.

The direct Lean 4.36.0 checks of the five modules succeeded. Axiom checks of the main implications reported only `propext`, `Classical.choice` and `Quot.sound`. Linter messages concerned a deprecated lemma name, a redundant tactic and instance-binding style.
