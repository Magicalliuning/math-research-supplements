# A volume-preserving cyclic move on a polygon times an interval

Liuning Peng · Developed with OpenAI Codex

Let $F$ be a nonempty finite collection of linear forms in the plane. Write $p(x)=\max_{a\in F}a(x)$, $w(x)=p(x)+p(-x)$ and $C=\{w\le2\}$. Assume $C$ compact. For a gauge $p$ the target identity is a prescribed gauge perimeter. In general some values of $p$ may be negative. Adding a linear form to $p$ changes neither $w$ nor the sum of $p$ on a zero-sum triple.

## Locating the next point

A state is $(x,u)\in C\times[0,2]$. Discard the null set of boundary points, the origin, ties for the maximizing form at $x$, and the two endpoint labels. Write $a$ for the maximizing form at $x$ and $g_a=p-a$. Choose $y$ to maximize the oriented area determinant $[x,y]$ subject to

$$ g_a(y)\le u,\qquad g_a(-x-y)\le2-u. $$

The feasible set is compact because these inequalities imply $w(y)\le2$. The point $-ux/2$ has both inequalities strict and can be perturbed to reach positive determinant. Both inequalities must be tight at the maximum. For example, if the first has slack, move $y$ a small amount in direction $-x$. The second then has slack because moving $-x-y$ towards $x$ strictly decreases every positive active gap. The determinant is unchanged and one can now increase it, a contradiction. See [TurnExistence](src/TurnExistence.lean).

Put $z=-x-y$, so $p(x)+p(y)+p(z)=2$. Take maximizing forms $b$ at $y$ and $c$ at $z$. Write $\alpha=(a-b)x$ and $\beta=(a-c)x$. Both are in $(0,2)$. The functional

$$ H=\beta(b-a)-\alpha(c-a) $$

annihilates $x$, and $H(y)=\beta u+\alpha(2-u)-\alpha\beta>0$. Thus $H$ is a positive multiple of the determinant functional $[x,\cdot]$. The two active inequalities imply $H(y)$ is maximal on the feasible set. Any other solution of the two equalities with positive orientation is therefore also maximal. The two solutions would differ by a multiple of $x$, which the strict gap decrease excludes. [TurnUnique](src/TurnUnique.lean) proves uniqueness and the invertibility of the chart below.

## Volume and the three marginals

Define $T(x,u)=(y,g_b(z))$. Use the same coordinates $(X,Y)=((b-a)x,(c-a)x)$ for the input and output planes. In that chart the rule is

$$ (X,Y,u)\longmapsto (u,u-2-Y,2+X). $$

This is a swap, a linear involution, and a translation. Conjugating each involution by a linear chart preserves its involutive property. Thus the absolute determinant is one in the original coordinates too. The [volume calculation](src/TurnVolume.lean) uses only the determinant of an involution.

There are finitely many charts. [FiniteMotion](src/FiniteMotion.lean) selects a measurable branch, discards the preimages of exceptional states and uses injectivity on the remaining set. [TurnMotion](src/TurnMotion.lean) checks injectivity because a regular output determines the next planar point uniquely, hence also the preceding point by the zero-sum relation. The preceding label follows from the unique form at that point. These steps prove invariance of volume. Cyclically repeating the move returns to the original state almost surely. The first coordinate of the normalized product has uniform law on $C$, giving [all three marginals](src/PolygonPerimeter.lean).

## Passing to an arbitrary gauge

[Support](src/FiniteSupport.lean) assumes a continuous positively homogeneous function $p$ with a supporting linear form at every point and $p(x)+p(-x)>0$ for $x\ne0$. On the unit sphere the width has a positive minimum $m$. By compactness a finite selection of supports has maximum $p_n$ with

$$ 0\le p(x)-p_n(x)\le\frac{m}{4(n+1)}\|x\|. $$

Thus $C\subset C_n=\{p_n(x)+p_n(-x)\le2\}\subseteq\overline B(0,4/m)$. The indicators of $C_n$ converge everywhere to the indicator of $C$, including on the boundary because every approximating body contains $C$. This gives convergence of normalized area integrals by domination.

For each triple of bounded continuous test functions use the polygonal coupling to choose one admissible triple whose cost is at most its expected cost. Take a convergent subsequence in the fixed ball cubed. The error estimate controls $p_n$ even at these moving points. The limiting triple satisfies both identities and the test inequality. [Compact moment separation](src/PerimeterLimit.lean) gives one coupling satisfying all the marginal conditions.

For a Minkowski functional, [support_gauge](src/GaugePerimeter.lean) obtains a supporting linear form by separating the radial boundary point from the open interior and normalizing the separator. Compactness and the interior condition imply positivity away from zero. When the body is symmetric, $p(-x)=p(x)$, so the unit body itself carries the marginals. The scale factors $r_i=p(X_i)$ give exactly the radial condition required in [the classification](Rigidity.md). This limit argument gives a law. The deterministic period-three extension above is proved for the finite maximum case.

## Related proofs

The fixed-perimeter idea appears in [Peng's earlier analytic note](https://github.com/Magicalliuning/math-research-supplements/blob/a19c2f8578eab78790ec65fd87d774763aca25f0/research-20261229/geometry-graphs/A/GAUGE_PERIMETER.md). The proof here uses finite charts and the additional interval coordinate. [Boulden, §2.3](https://zenodo.org/records/25027076) constructs ordinary planar zero-sum triples for symmetric bodies. [Peng's earlier Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/386539) gives ordinary three-copy mixability in all dimensions under central symmetry. This result adds an exact perimeter restriction in the planar setting. No priority claim is made. Uniformity is on the symmetrized body $C$. This does not establish Wang's claim for the possibly asymmetric body $\{p\le1\}$.
