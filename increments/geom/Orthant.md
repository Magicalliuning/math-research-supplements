# A simplex comparison for orthant bodies

Liuning Peng · Developed with OpenAI Codex

Let $D=\{x\in\mathbb R^d:x\ge0,\sum_j x_j\le1\}$, with $d\ge1$, and suppose $D\subseteq K\subseteq\mathbb R^d_+$ with $K$ compact and convex. In [simplex_domination](src/SimplexDomination.lean), a uniform point $Y$ of $K$ is coupled to uniform barycentric coordinates $(S,Z_1,\ldots,Z_d)$ on the simplex of total mass one. Any coordinate can be designated as $S$. The same pair satisfies

$$Z\le Y,\qquad Y\in(1-S)K,\qquad Y+SK\subseteq K.$$

In particular $Z$ is uniform on $D$ and every coordinate is dominated simultaneously. The result allows $K$ to have slices $[a,b]$ with $a>0$.

## Recovering a radial distribution

Write $\mu=U(K)$. Use an independent radius $R$ having density $d r^{d-1}$ on $[0,1]$. There exists a probability $\nu$ on $K$ such that $R\Theta\sim\mu$ when $\Theta\sim\nu$. Here is the [compact separation argument](src/RadialLaw.lean). For bounded continuous $f$ let $G(x)=\mathbb E f(Rx)$. The [one-dimensional fundamental theorem of calculus](src/RadialAverage.lean) gives

$$ \lim_{s\uparrow1}\frac{\int G(x)\,d\mu(x)-s^d\int G(sx)\,d\mu(x)}{1-s}
=d\int f\,d\mu.$$

If $G\ge0$ on $K$, the numerator is nonnegative by $sK\subseteq K$. Subtracting the minimum of $G$ on $K$ from $f$ now gives $\min_K G\le\int f\,d\mu$. Applying the compact moment criterion proves existence. Applying the formula with $\nu$ in place of $\mu$ identifies the radial derivative of the integral of $f$ against $\mu$.

## The endpoint inequality

For a coordinate $j$, let $B_j(x)$ replace that coordinate by the upper endpoint of the corresponding slice of $K$. The [coordinate projection argument](src/CoordinateRoof.lean) supplies Borel measurability. For a bounded increasing continuous $f$, the crucial bound is

$$d\int f\,d\nu \ \ge\ \sum_{j=1}^d\int f(B_j(x))\,d\mu(x).$$

To see the role of the lower endpoint, suppress the other coordinates and write $g$ for the restricted test. For $0\le s<1$ the [exact slice identity](src/EndpointFlux.lean) is

$$\int_a^b [g(t)-s g(st)]\,dt=\int_s^1[b g(br)-a g(ar)]\,dr\ \ge\ (1-s)(b-a)g(sb).$$

For $a=0$ there is also an upper bound $(1-s)b g(b)$. [Telescoping over the coordinates](src/RadialFlux.lean) and passing to the limit proves the bound, with equality when all nonempty slices start at zero.

## Comparing the angular laws

Choose a uniform coordinate $J$ independently and let $Pf(x)=\mathbb E f(Rx+(1-R)e_J)$. The updated point lies in $K$ and is coordinatewise below $B_J(Rx)$. Hence $\int Pf\,d\nu\le\int f\,d\nu$. For $K=D$, uniform measure $\sigma$ on $\sum_j x_j=1$, $x\ge0$, gives the [radial law of the solid simplex](src/OrthantBase.lean). The update then hits the upper endpoint exactly. The lower endpoints vanish, so [the comparison becomes equality](src/VertexAveraging.lean).

For a Lipschitz test, $P$ multiplies its Lipschitz bound by $\mathbb E R<1$ and preserves monotonicity. [Iteration](src/AngularOrder.lean) proves $\int f\,d\sigma\le\int f\,d\nu$ for every bounded increasing Lipschitz test. The [compact monotone transport proof](src/OrderTransport.lean) uses a penalty for violated coordinates to convert the two separating functions into one increasing Lipschitz test. This gives a pair $X\le\Theta$ with the two laws. Taking $S=1-R$, $Z=RX$ and $Y=R\Theta$ gives the claimed conclusion.

## Consequences and limits

[spare_rows](src/SpareRows.lean) starts with the [weighted simplex array](src/Height.lean), in which all column totals equal $T$. The [row gluing lemma](src/RowGluing.lean) keeps this array constraint and prescribes the full comparison law of each row separately. The bodies may differ between rows. The result is the weighted statement in the [overview](README.md).

For $n=d+1$ and unit weights, let $H_i=Y_i-Z_i$. Then $H_i\ge0$. In the identical-body problem, to obtain a constant sum by this construction one would still need $\sum_iH_i=(d+1)c_K-\mathbf 1$ almost surely, where $c_K$ is the volume centroid. The lower bounds alone do not give this equality. The [planar rigidity theorem](Rigidity.md) rules out keeping the full reserve condition in this proposed extension for every non-triangular planar orthant body.

The comparison builds on [earlier notes in Peng's convex-body project](https://github.com/Magicalliuning/math-research-supplements/blob/a19c2f8578eab78790ec65fd87d774763aca25f0/research-20261229/supplements/B-%E5%87%B8%E4%BD%93%E6%B7%B7%E5%90%88/06-%E5%8E%BB%E6%8E%89%E4%B8%8B%E9%97%AD%E6%80%A7%E4%B8%8E%E5%85%B1%E5%90%8C%E5%8D%8A%E5%BE%84%E9%9A%9C%E7%A2%8D.md). For context see [the earlier account of varying radii](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/a29dd4527cfffee9dfd78d09b60e3bc2bfa0a5dd/docs/MULTIRADIUS.md) and [Kulhia's work on joint mixes](https://zenodo.org/records/25421222). This development supplies its own finite-difference and compact transport proofs. No claim of mathematical priority is intended.
