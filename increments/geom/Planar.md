# Planar strips with monotone concave half-width

Liuning Peng · Lean 4 development with OpenAI Codex

The theorem and the concrete half-disk application are both in [MonotonePlane.lean](src/MonotonePlane.lean). The problem is the uniform law on the whole closed body. All three entries in a triple have that same law. No independence is required.

## Reduction to heights

Scale the wider end to half-width 1. Let $m=\int_0^1 xg(x)\,dx/\int_0^1g(x)\,dx$. For a height tuple $x$ we impose

$$\sum_i x_i=nm,\qquad 2g(x_i)\le\sum_j g(x_j)\quad\text{for every }i.$$

The required marginal height density is proportional to $g$. For each allowed tuple, the interval laws of half-widths $g(x_i)$ admit a coupling of sum zero. The proof uses [weighted interval mixing](src/Rectangles.lean) and [the conditional coupling lemma](src/FiberLift.lean). [WidthLaw](src/WidthLaw.lean) checks both the height marginals and the two-dimensional volume identity.

It suffices to show that $\int_0^1 g f\ge0$ whenever a continuous scalar test $f$ has nonnegative sum on all allowed height tuples. Indeed, minimize the sum on this compact set and subtract its average per entry from the test. Cyclic relabellings then give the inequalities for distinct row tests. Compact separation produces a single probability law. This last argument is formalized in [one_height_test and coupled_heights](src/WidthLaw.lean).

## The difficult count

The constant width case follows from an interval coupling. Otherwise $1/3\le m<1/2$. For $n\ge4$, the length inequalities follow from $g(x)\ge 1-x$ and the sum of the heights. For three copies write $S=3m$. [WidthMoment](src/WidthMoment.lean) and [WidthCutoff](src/WidthCutoff.lean) give a number $2m<b\le1$ such that every triple of sum $S$ in $[0,b]$ is allowed, and

$$g(z)+g(S-z)\le 1\qquad (b<z<1).$$

Here is the main estimate behind this step. Put $a=1-g(m)$. Compare $(x-m)g(x)$ with the corresponding expression using the chord through 0 and $m$, extended to the right. Its integral gives $a\le1/3$. If $m>1/3$ and $g(2m)\le a$, concavity gives $mg(x)\le a(3m-x)$ on $[2m,1]$. Use the first chord up to $2m$ and the latter bound thereafter. Integrating against $x-m$ bounds the zero moment above by $-a(3m-1)^2/3<0$, a contradiction. At $m=1/3$ one can take $b=1$.

## Comparing increments

Adding a linear multiple of $x-m$ to $f$ preserves the integral against $g$ and all triple sums. The [scalar slope lemma](src/ScalarSlope.lean), rescaled to $[0,b]$ in [WidthTest](src/WidthTest.lean), allows the adjustment to be chosen so that the primitive $G(t)=\int_0^t f$ satisfies

$$G\ge0\text{ on }[0,b],\qquad G(t)\le G(2m-t)\text{ on }[0,m].$$

Write $F(t)=\int_0^t gf$ and $H(t)=F(t)-g(t)G(t)$. Then $H$ is nondecreasing on $[0,b]$, and $F(b)\ge 2H(m)$. In the [proof of the second inequality](src/ConcaveWidth.lean), compare $H(m+t)+H(m-t)$ at successive points. The drop in $g$ on the right is at least the corresponding drop on the left. Freezing $g$ at either end leaves a function with derivative zero there. A [one-sided comparison lemma](src/LocalComparison.lean) makes this argument valid for nonsmooth widths.

For $b<z<1$ choose $0\le p<q\le m$ with $p+q=S-z$ and $g(p)-g(q)=g(z)$. Every triple $(z,x,p+q-x)$ with $p\le x\le q$ is allowed. Integrating in $x$ yields

$$g(z) f(z)+2\frac{g(z)}{q-p}G(q)\ge0.$$

[The right endpoint retreats](src/TailPartner.lean) by at least $z-y$ between $y$ and $z$ for $b<y<z<1$. Give it the value $q(b)=m$. Concavity implies that the width drop from $q(z)$ to $q(z)+(z-y)$ is at least $(z-y)g(z)/(q(z)-p(z))$. These inequalities give a left comparison with nonnegative derivative for $F(z)-2H(q(z))$. The continuous part is $F$ and the remaining part is nondecreasing. The [tail argument](src/TailComparison.lean) therefore gives $F(z)\ge2H(q(z))\ge0$. Continuity of $F$ suffices to take the limit at 1. There is no derivative or measurable-selection assumption on the endpoints, including when $g(1)=0$.

## Prior work and scope

This argument grew out of Peng's [earlier notes on monotone sections](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/a29dd4527cfffee9dfd78d09b60e3bc2bfa0a5dd/docs/MONOTONE_PLANE.md) and [the simplex-cone development](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/tree/c78a11b3a7e0f7b791958259a5fac28674249b93/formalization/src/simplex-cone). The files IntervalMix, IntervalSelect, PrefixContact and ScalarSlope reuse or adapt its scalar test lemmas. For related material see [Wang and Wang on monotone densities](https://sas.uwaterloo.ca/~wang/papers/2011Wang-Wang-JMVA.pdf), [Kulhia on explicit mixes](https://zenodo.org/records/25421222) and the earlier [half-disk and related width arguments by @JasonZhu314](https://lefttosolve.com/api/desk/board?problem=finance-convex-body-complete-mixability&since=3240838). The Lean proof includes its scalar inputs. It does not resolve general planar bodies, where interval centres can move nonlinearly with height.
