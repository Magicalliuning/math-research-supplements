# A point-containment problem in one extra dimension

Liuning Peng · Developed with OpenAI Codex

For a compact convex body $K\subset\mathbb R^d$ of positive volume, write $\mu=U(K)$, $c=\int x\,d\mu(x)$, and fix $n\ge2$. For a measurable subset $B\subset K\times[0,1]$, let $nB$ denote its $n$-fold Minkowski sum, allowing repetitions. Fix an arbitrary closed set $A\subset\mathbb R^d$.

[Wang.Layer.hit_free](src/DenseCylinder.lean) proves the equivalence of the following assertions.

1. There is a probability law on $K^n$ supported on $\sum_i x_i=nc$. Every row has the same law $\nu$, and $\nu|_{A^c}\le\mu$.
2. Whenever $B$ is compact, contains $(K\cap A)\times[0,1]$, and satisfies $n|B|>(n-1)|K|$, we have $(nc,n-1)\in nB$.
3. For all measurable $B$ with the same inclusion and strict volume inequality, $\{nc\}\times[1,n-1]\subseteq nB$.

The third assertion uses [middle_iff](src/CylinderCriterion.lean). The volume on the left of the inequality is $(d+1)$-dimensional and that on the right is $d$-dimensional. When $A$ is empty, [hit_exact](src/DenseCylinder.lean) gives precisely the original coupling. The problem in all dimensions reduces to testing $n=d+1$ by [additive_reduction](src/DenseCylinder.lean). The universal containment itself remains open. In the [contact version](src/DenseCylinder.lean), the full columns are needed only at the vertices of an interior simplex meeting the common-cover restriction.

## From one law to an interval of sums

If measurable sets $E_i\subset[0,1]$ have total deficit $\delta=\sum_i(1-|E_i|)<1$, then their sumset contains $(\delta,n-\delta)$. For two sets and a prescribed $t$ in this interval, $[0,1]\cap[t-1,t]$ has length greater than the total missing length, so one can choose both points. For each further summand, the open interval of possible choices leaving an admissible sum for the remaining sets overlaps $[0,1]$ in length greater than the deficit of that summand. [SumIntervals](src/SumIntervals.lean) proves the induction.

Take $g(x)=1-|B_x|$ for the vertical fibre $B_x$. This function vanishes on $K\cap A$. Fubini and domination give $\int g\,d\nu\le1-|B|/|K|$. Some balanced tuple then has total fibre deficit less than one. Apply the interval lemma on this tuple. [CylinderSlice](src/CylinderSlice.lean) allows arbitrary measurable fibres.

For the original exact marginals a quantitative extension is [tube](src/DenseCylinder.lean). Write $\eta=1-|B|/|K|$. For every $0<r\le1$ with $n\eta<r^d$, the sumset contains

$$ n\big(rc+(1-r)K\big)\ \times\
      \left(\frac{n\eta}{r^d}, n-\frac{n\eta}{r^d}\right). $$

Indeed scaling the horizontal sample toward a fixed $y\in K$ by the factor $r$ multiplies its density upper bound by $r^{-d}$. The same deficit argument applies.

## From a single point back to one law

The [fixed-set duality proof](src/RowPrices.lean) shows that the first assertion is equivalent to having, for every continuous nonnegative $g$ vanishing on $A$, a balanced tuple with $\sum_i g(x_i)\le n\int g\,d\mu$. The key is to include row prices whose **sum as functions** is nonnegative and vanishes on $A$. Nonnegative separation and cyclic permutation give one probability satisfying them simultaneously. Taking opposite row prices forces equality of the marginals. [OffSetDual](src/OffSetDual.lean) uses continuous separation of closed sets to recover domination on $A^c$.

If a test fails, compactness gives $m>0$ strictly between $n\int g\,d\mu$ and the minimum cost of a balanced tuple. Take

$$ B=\{(x,t)\in K\times[0,1]: g(x)\le m(1-t)\}. $$

Its missing relative volume is at most $\int g\,d\mu/m<1/n$. It contains every required full column. A representation of $(nc,n-1)$ by $n$ of its points would give a balanced tuple of cost at most $m$, a contradiction. See [under_mass, under_sum and top_test](src/CylinderCriterion.lean). No density is imposed on the resulting coupling.

## Finite alphabets

In the maximum product metric on $\mathbb R^d\times\mathbb R$, a closed ball of radius $r$ is a horizontal Euclidean ball times a closed interval of radius $r$. Let $S$ be a finite set of centres. Suppose their union of closed balls of radius $r>0$ lies inside $K\times[0,1]$ and has volume larger than $(1-1/n)|K|$. The following finite-choice condition is equivalent to the fixed-set coupling in assertion 1 above.

Choose $n$ letters $(x_i,t_i)$ from $S\cup((K\cap A)\times\{1\})$, allowing repetition, with

$$ \left\|\sum_i x_i-nc\right\|\le nr,\qquad \sum_i t_i\ge n-1-nr. $$

The condition must hold for all $S,r$. If $A$ is empty this is an exact criterion for the original problem, by [alphabet_reduction](src/FiniteAlphabet.lean) and the critical-count argument.

**Necessity.** Add the required full columns over $K\cap A$ to the union of balls and use the compact sumset result. Replace each selected ball point by its centre, and each selected column point by the top of its column. Each horizontal change is bounded by $r$. A column replacement only increases the last coordinate.

**Sufficiency.** In a putative counterexample use the compact subgraph $B$ from the preceding proof. Discard the ambient cylinder's null boundary and take a compact part of $B$ still exceeding the volume threshold. At arbitrarily small common radii this part admits a finite cover by closed balls centred on it and contained in the cylinder. The balls may extend beyond $B$. Only their centres, and the permitted top contacts, are used to form the word. All these points belong to $B$. A subsequential limit gives a tuple in $B$ with the prescribed horizontal sum and vertical sum at least $n-1$, contradicting the strict cost gap. See [BallWords](src/BallWords.lean) and [FiniteAlphabet](src/FiniteAlphabet.lean).

The finite alphabet tests retain the geometric restrictions from the parent step when used to address lower-dimensional contact sets. The [hyperplane test](Widths.md) uses isolated intersections of active equations and a fixed quadratic term. This criterion uses the extra coordinate and a finite list of ball centres.

## Context

This derives a sumset version of the earlier [contact and reflection reduction](https://github.com/lefttosolve2/open-math-agents/pull/399162) and [common-cover reduction](https://github.com/lefttosolve2/open-math-agents/pull/399384). The compact separation argument uses the positive-multiplier lemma in [the width development](Widths.md). The extra coordinate in this theorem records a cost. The earlier [projection through a cylinder](src/Reduction.lean) serves a separate purpose, relating counts in different dimensions. See [Wang's original question](https://doi.org/10.1214/14-PS250). No priority claim is made.
