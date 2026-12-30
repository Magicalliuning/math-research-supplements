# Finite integer lattice tests with one quadratic price and hyperplane cuts

Liuning Peng · Developed with OpenAI Codex and Google Antigravity

For a nonempty finite subset $A\subset\mathbb Z^d$, call $A$ *midpoint-rounded* if for all $a,b\in A$ there exists $c\in A$ with
$$|a_i+b_i-2c_i|\le 1\qquad\text{for every }i\in\{1,\dots,d\}.$$
Write $\operatorname{near}(A)=\{z\in\mathbb Z^d:\exists a\in A,\ \max_i |z_i-a_i|\le d+2\}$. For a convex body $K\subset\mathbb R^d$ and scale $m\ge 0$, the floor-index image $A_m=\{\lfloor (m+1)x\rfloor : x\in K\}$ is finite, nonempty, and midpoint-rounded.

Two equivalent finitary integer criteria for Wang's Problem 5 are formally proved in this development:

1. **Arbitrary nonnegative integer prices (`Wang.Grid.Check`).** In [IntegerWords.lean](src/IntegerWords.lean) and [GridLimit.lean](src/GridLimit.lean), `Check d n` asks that for every nonempty midpoint-rounded $A\subset\mathbb Z^d$, every integer bound $r\ge \max_{a\in\operatorname{near}(A),\,j}|a_j|$, and every price table $f:\operatorname{near}(A)\to\mathbb Z_{\ge 0}$, there exists an $n$-tuple $b:\operatorname{Fin} n\to\operatorname{near}(A)$ satisfying simultaneously the $2d$ signed coordinate bounds
   $$|A|\sum_{i=1}^n (r+s\,b_{i,j}) \le n \sum_{a\in\operatorname{near}(A)} (r+s\,a_j+1)\qquad (j\in\operatorname{Fin} d,\ s\in\{1,-1\})$$
   and the cost bound
   $$|A|\sum_{i=1}^n f(b_i) \le n \sum_{a\in\operatorname{near}(A)} f(a).$$
   Theorem [Wang.Grid.check_iff](src/GridLimit.lean) proves that for every $d$ and every $n\ge 2$,
   $$\operatorname{Check}(d,n)\iff \forall K\subset\mathbb R^d\ \text{convex body},\ \operatorname{CompletelyMixable}(n, U(K)).$$
   Theorem [Wang.Grid.integer_reduction](src/GridLimit.lean) gives
   $$\operatorname{WangProblem}\iff \forall d\ge 2,\ \operatorname{Check}(d,d+1).$$

2. **Structured prices: one quadratic potential and finitely many hyperplane cuts (`Wang.Grid.EnergyCutCheck`).** In [GridWidths.lean](src/GridWidths.lean), the arbitrary price table $f:\operatorname{near}(A)\to\mathbb Z_{\ge 0}$ is restricted to
   $$f(a) = c_0\Bigl(dr^2-\sum_{j=1}^d a_j^2\Bigr) + \sum_{k=1}^M w_k\Bigl|\sum_{j=1}^d u_{k,j}a_j - t_k\Bigr|$$
   with integer parameters $c_0,w_k\in\mathbb N$, $u_k\in\mathbb Z^d$, and $t_k\in\mathbb Z$, keeping the same $2d$ signed coordinate bounds. Theorem [Wang.Grid.energyCut_iff](src/GridWidths.lean) proves that for every $d$ and $n\ge 2$,
   $$\operatorname{EnergyCutCheck}(d,n)\iff \operatorname{Check}(d,n)\iff \forall K\subset\mathbb R^d\ \text{convex body},\ \operatorname{CompletelyMixable}(n, U(K)).$$
   Theorem [Wang.Grid.energyCut_reduction](src/GridWidths.lean) gives
   $$\operatorname{WangProblem}\iff \forall d\ge 2,\ \operatorname{EnergyCutCheck}(d,d+1),$$
   and [Wang.Grid.energyCut_split](src/GridWidths.lean) isolates any finite dimension range $2\le d<D$ given a high-dimensional theorem at $d\ge D$. Explicit finite-test corollaries [energyCut_planar_22](src/GridWidths.lean), [energyCut_spatial_192](src/GridWidths.lean), and [energyCut_four_1540](src/GridWidths.lean) follow from the adaptive reserve bounds in [ReserveChoice.lean](src/ReserveChoice.lean).

No measure theory, topology, or real numbers appear in the statements of `Check` or `EnergyCutCheck`.

## Proof outline

- **Forward direction (`check_of_pointwise`).** Given a nonempty midpoint-rounded set $A\subset\mathbb Z^d$, consider the convex body $H(A)=\operatorname{conv}(\iota(A))+[0,1]^d$ ([GridCells.lean](src/GridCells.lean)). By [rounded_hull](src/RoundedHull.lean), every point of $\operatorname{conv}(\iota(A))$ lies within $\ell_\infty$-distance $d$ of $\iota(A)$, so $H(A)$ is trapped between the union of unit half-open cubes indexed by $A$ and the union indexed by $\operatorname{near}(A)$, giving $|A|\le \operatorname{vol}(H(A))\le |\operatorname{near}(A)|$. Sampling a pointwise balanced tuple on $H(A)$ and flooring each point yields a word in $\operatorname{near}(A)$ passing both all $2d$ signed coordinate bounds and the price bound.
- **Limit from lattice words (`test_tuple`, `exact_of_check`).** For any convex body $K\subset\mathbb R^d$, apply `Check d n` to $A_m=\{\lfloor (m+1)x\rfloor : x\in K\}$ at scale $m+1$ ([GridScale.lean](src/GridScale.lean)). The outer cells shrink into any compact neighborhood of $K$, and their normalized cell sums converge to $\int_K g\,dx$ for every continuous $g$ ([GridAverages.lean](src/GridAverages.lean)). Passing the same winning word through all $2d$ affine coordinate tests and one continuous $g\ge 0$ ([GridPrices.lean](src/GridPrices.lean)) and taking a subsequential limit recovers a point tuple $x\in K^n$ with exact sum $n c_K$ and $\sum_i g(x_i)\le n\int g\,dU(K)$ ([GridLimit.lean](src/GridLimit.lean)). Applying the cylinder equivalence [Layer.cylinder_iff](src/CylinderCriterion.lean) produces an exact coupling.
- **Eliminating arbitrary price tables (`testPrices_of_energyCut`).** For any integer energy weight $c_0\in\mathbb N$ and finite list of tuples $(p,v,s)\in\mathbb N\times\mathbb Z^d\times\mathbb Z$, scaling the cuts at level $m+1$ to $(v,(m+1)s,p(m+1))$ satisfies the exact identity
  $$\operatorname{structuredPrice}((m+1)R,c_0,\operatorname{cuts}_m,a) = (m+1)^2\left(c_0\Bigl(dR^2-\|a/(m+1)\|_2^2\Bigr)+\sum_{(p,v,s)}p\bigl|v\cdot(a/(m+1))-s\bigr|\right)$$
  with zero discretization error. Passing $m\to\infty$ yields exact barycentric tuples for all integer-parameter combinations, then approximating arbitrary real weights $w_0,w_j\ge 0$, normals $u_j\in\mathbb R^d$, and offsets $t_j\in\mathbb R$ via $\lfloor(Q+1)\cdot\rfloor/(Q+1)$ and applying dominated convergence and compactness yields `Wang.Width.TestPrices n K`. Finally [Wang.Width.prices_exact](src/CommonPrices.lean) and [Wang.Width.trace_rigidity](src/TraceRigidity.lean) recover the exact uniform-marginal coupling.

3. **Logarithmic neighborhood radius and nonnegative orthant (`Wang.Grid.EnergyCutCheckLog`).** In [LogRoundedHull.lean](src/LogRoundedHull.lean), a balanced binary-tree Carathéodory rounding argument ([rounded_hull_clog](src/LogRoundedHull.lean)) replaces the linear hull-distance bound $d$ with $\lceil\log_2(d+1)\rceil$, shrinking the outer neighborhood to
   $$\operatorname{nearLog}(A) = \{z\in\mathbb Z^d:\exists a\in A,\ \max_i |z_i-a_i|\le \lceil\log_2(d+1)\rceil+1\}$$
   (at $d=8999$, radius $15$ instead of $9001$; at $d=2$, radius $3$ instead of $4$). By translating any convex body into the positive orthant and noting that $|A_m|/|\operatorname{nearLog}(A_m)|\to 1$, `EnergyCutCheckLog` also restricts to $0\le a_j\le r$, arbitrarily tight boundary-to-volume ratios $Q|\operatorname{nearLog}(A)|\le (Q+1)|A|$, and unit-weight cuts `cuts : List (Site d × ℤ)`. Theorem [energyCutLog_iff](src/LogRoundedHull.lean) proves equivalence for all $n\ge 2$.

4. **Parameter-free integer lattice criterion (`Wang.Grid.PureLatticeCheck`).** In [PureLattice.lean](src/PureLattice.lean), the energy weight $c_0$ is eliminated entirely (fixed to $1$). Along the subsequence $m = q(k+1)-1$ (`scale m = q(k+1)`), scaling an integer cut $(p,t)$ to $((k+1)p, (k+1)^2 t)$ satisfies the exact zero-error identity
   $$(d((m+1)R)^2-\|a\|_2^2)+\sum_{(p,t)}|((k+1)p)\cdot a - (k+1)^2 t| = (m+1)^2\left(dR^2-\|a/(m+1)\|_2^2+\sum_{(p,t)}\Bigl|\frac{p}{q}\cdot\frac{a}{m+1}-\frac{t}{q^2}\Bigr|\right).$$
   Approximating real cut normals by $\lfloor q u\rfloor/q$ and offsets by $\lfloor q^2 t\rfloor/q^2$, then sending $\lambda_m = w_0 + (m+1)^{-1}\to w_0$, recovers `Width.TestPrices` without any weight parameter $c_0$ or cut weights. Theorems [pureLattice_iff](src/PureLattice.lean), [pureLattice_reduction](src/PureLattice.lean), and [pureLattice_split](src/PureLattice.lean) establish the exact equivalence with Wang's Problem 5, with corollaries [pureLattice_planar_22](src/PureLattice.lean), [pureLattice_spatial_192](src/PureLattice.lean), and [pureLattice_four_1540](src/PureLattice.lean).

## Status

The full problem remains open across dimensions; no counterexample is claimed. Note from [Sign.md](Sign.md) that in the continuous directional test formulation, neither the offsets nor the quadratic moment term can be dropped. The upstream reduction PR [#402652](https://github.com/lefttosolve2/open-math-agents/pull/402652) targets `finance-convex-body-complete-mixability.R3.H2` using the `EnergyCutCheck`-style criterion (`c₀ > 0`, radius `d + 2`) and passed `lint.py --code`, `-DautoImplicit=false`, `oma_guard`, and standard-axiom checks locally.
