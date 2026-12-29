# Occupied spectral points, common majorants and matching quadrature

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782) · 29 December 2026

In the [unrestricted two-copy cloning game](https://arxiv.org/abs/2608.00930), fix any real $s>2$ and any integer $k\ge0$. A scalar majorant of degree at most $k$ can be chosen separately for each set of gates and each endpoint direction, with inequalities imposed only at spectral points of positive weight, **if and only if a single polynomial of that degree works simultaneously on the entire interval and for all finite instances**. The following third formulation identifies an exact obstruction. The existence of such a polynomial at the conjectured sharp threshold remains open for $k\ge4$.

## The three tests

Use [Abdul-Hadi's endpoint reduction](https://github.com/nazeeh111/open-physics/blob/8e61568fd66184e9d45a92d1488cd1461fe8c8c5/problems/two-copy-cloning/paper/trines.tex#L1068-L1106). For a unit endpoint vector $v$ take $b=s-\langle v,Ev\rangle$ and let $\mu$ be the spectral measure of $h=Vv$ for the signed mixed block $M$. Its mass at $x$ is the squared norm of the corresponding projection of $h$. The measure has finite support in $[-2,2]$ and need not have mass one. The target is $\int g\,d\mu\le b$ for all resulting pairs, where $g(x)=1/(s-x)$. This target is equivalent to $\omega_2\le(4+s)/16$.

The following stronger tests are equivalent to one another at every fixed degree.

1. For every physical $(\mu,b)$ there is a real $p$ of degree at most $k$ with $p\ge g$ on the support of $\mu$ and $\int p\,d\mu\le b$.
2. One such $p$ satisfies $p\ge g$ on all of $[-2,2]$ and $\int p\,d\mu\le b$ for every physical pair.
3. For every physical $(\mu,b)$ and every finite nonnegative measure $\nu$ of finite support in the interval with the same moments of orders zero through $k$ as $\mu$, we have $\int g\,d\nu\le b$.

Allowing dependence on the entire gate realization in test 1 makes no difference since the constraints depend only on the pair. Requiring majorization on the full spectrum of each particular block is intermediate between 1 and 2. A violating quadrature in 3 excludes all these methods at that degree. To improve the true game value one still needs an actual physical violation. The substituted measure need not be physically attainable with the same budget.

The proof works for any finite-dimensional real linear space of functions on the interval. In that case require matching integrals of those functions in 3. Take a basis $F_1,\ldots,F_d$ dual to $d$ independent point evaluations, so that the vectors $F(x)$ include every coordinate vector. Indeed the evaluations span the dual since a function vanishing at every point is zero. For polynomials use Lagrange interpolation at any $k+1$ distinct points. Write $m(\mu)=\int F\,d\mu$. Every function in the space is $p(F(x))$ for a real linear functional $p$.

## A flag with positive weight at a prescribed point

The physical pairs form a convex set $S$. Combine any two instances by direct sums on both players, using matching orthogonal private flags on the endpoint vectors and square roots of the desired probabilities as amplitudes. Each insertion preserves the flag pair. Functional calculus preserves this decomposition as well, so the endpoint costs and the full spectral laws mix linearly. No finite bound on the private dimensions is assumed.

We use the [phase flag of Abdul-Hadi](https://github.com/nazeeh111/open-physics/blob/8e61568fd66184e9d45a92d1488cd1461fe8c8c5/problems/two-copy-cloning/paper/trines.tex#L1212-L1221) with a nonzero endpoint direction. For any $x\in[-2,2]$ choose $z$ of unit modulus with $2\Re z=x$. In wire order $R_1,R_2,A_1,A_2,B_1,B_2$ the three relevant insertion columns, omitting a common factor of $1/2$ and summing over $i,j\in\{0,1\}$, are
$$
 |i,j,i,j,0,0\rangle,\quad |i,j,i,k,j,l\rangle,\quad
 z_i |i,j,j,k,i,l\rangle,\qquad (z_0,z_1)=(z,\bar z).
$$
These use the identity endpoints, selected-bit-first identities for both players at 01 and Alice at 10, and Bob's diagonal phase on the selected bit at 10. Put the entire unit endpoint vector on the displayed 00 column, so $b=s$. After the Gram scaling by four the mixed off-diagonal block is $xI$. The two mixed components of $h$ are $2$ and $\bar z$ on the common free label $(0,0)$ and vanish on all others. The symmetric and antisymmetric combinations yield
$$
 \mu_x=\tfrac{5+2x}{2}\delta_x+\tfrac{5-2x}{2}\delta_{-x}.
$$
Each coefficient is at least $1/2$. At zero the atoms add. Thus every point can be occupied. This strengthens the use of a zero-amplitude flag in a full-spectrum test.

## Why the equivalence holds

Suppose 1 holds and 3 fails. For the violating quadrature $\nu$, choose a physical pair $(\eta,c)$ occupying every point of its support by mixing finitely many phase flags. For any small $t>0$ mix the original physical pair and this one with weights $1-t,t$. Apply 1 to that mixture. Its majorant dominates $g$ on both $\nu$ and $\eta$. Since $\mu$ and $\nu$ agree on the function space, we get
$$
 (1-t)\int g\,d\nu+t\int g\,d\eta\le(1-t)b+tc.
$$
This contradicts the strict violation for sufficiently small $t$. No coefficient bound or limit of the selected functions is needed.

For 3 implying 2, form the convex cone
$$
 K=\{(m(\nu),u):\nu\ge0\text{ of finite support},\ u\le\textstyle\int g\,d\nu\}.
$$
It contains the positive orthant times the negative half-line, by the coordinate vectors and $g\ge0$. Its interior misses the convex image $(m(\mu),b)$ of $S$ since an interior point admits an increase of the last coordinate. A nonzero separating functional $f(m,u)=L(m)+cu$ is nonpositive on the cone by scaling and nonnegative on the image by the origin. The downward ray gives $c\ge0$. If $c=0$, then $L(F(x))\le0$ everywhere and its integral is nonnegative on every physical law. Occupancy forces equality at every point, so $L=0$, a contradiction. Hence $p=-L/c$ gives 2. The implication from 2 to 1 is immediate.

This uses classical convex separation and finite moment duality. A related [common matrix price lemma](https://github.com/nazeeh111/open-physics/blob/8e61568fd66184e9d45a92d1488cd1461fe8c8c5/problems/two-copy-cloning/paper/prices.tex#L231-L247) uses simultaneous matrix feasibility on direct sums. Here a single weighted scalar inequality is imposed on each direction, and the majorant may initially ignore unoccupied spectral points. The [earlier minimax argument](../minimax) treated a specific two-parameter family.

## Reproduction

Run `lake env bash /absolute/path/to/duality/replay.sh` from a built Mathlib v4.33.1 workspace. [Laws.lean](Laws.lean), [Cone.lean](Cone.lean) and [Separate.lean](Separate.lean) prove the equivalence for arbitrary finite-dimensional feature coordinates and convex families covering each point. [Phase.lean](Phase.lean) checks the Bell overlap counts, real phase weights, occupancy and the specialization to the inverse under the stated assumptions on the family. The physical interpretation, direct sums, spectral theorem and coordinate selection by interpolation are written arguments. [Audit.lean](Audit.lean) prints the axiom dependencies. OpenAI Codex assisted with discovery, formalization and exposition.
