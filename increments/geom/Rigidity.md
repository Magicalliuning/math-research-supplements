# A planar obstruction to retaining the radial budget

Liuning Peng · Developed with OpenAI Codex

The [orthant comparison](Orthant.md) gives a reserve $S_i$ in every row. At three unit weights in the plane, putting $r_i=1-S_i$ gives $X_i\in r_iK$ and $\sum_i r_i=2$. Could one choose this coupling to attain the actual vector total as well?

## Classification

For a compact convex set $K\subset\mathbb R^2$ with interior and $0\in K$, consider three points with common law $U(K)$ and almost surely constant sum $b$. Impose the additional condition that almost surely there exist $r_i\in[0,1]$ with $X_i\in r_i K$ and $\sum_i r_i\le 2$. [Fits and RadialTriple](src/TripleSupport.lean) express these quantifiers directly.

* Either $b=0$ and $K=-K$, or there is a linear isomorphism taking $K$ to the solid coordinate triangle $D$ and $b$ to $(1,1)$.
* In the triangle case such a coupling exists. This proves an [if and only if](src/TripleRigidity.lean) for every body lacking symmetry about the chosen origin. The symmetric converse follows from [the independent perimeter construction](Perimeter.md). Together they give [radial_classification](src/GaugePerimeter.lean), with both directions fully formalized.

The statement concerns an added restriction. The [unit square example](src/RadialBoundary.lean) separates three different requirements. A coupling with constant sum exists. A coupling with the row reserves exists. They cannot hold for a single coupling about the corner.

## A strict face inequality in any dimension

In $\mathbb R^d$ write $Lx=\sum_j x_j$ and $D=\{x\ge0:Lx\le1\}$. Suppose $d\ge2$, $D\subsetneq K\subset\mathbb R^d_+$ and $e_j+w\in K$ for every coordinate vector. For $c$ the volume centroid, [strict_offset](src/ShiftedFace.lean) proves

$$ d+Lw<(d+1)Lc. $$

Here are the two ingredients. For any bounded convex cap $A$ and nonnegative affine $f$ on $A$, homothetic contraction towards $v\in A$ gives $f(v)|A|\le(d+1)\int_A f$. The [integral calculation](src/FaceMoment.lean) works directly on a nonclosed cap. Applying it separately on $D$ to the coordinates and on $K\setminus D$ to $L-1$ gives, for any $v\in K$ with $Lv>1$,

$$ (d+1)|K|Lc\ \ge\ d|K|+Lv\,(|K|-|D|). $$

This suffices if $Lw\le0$. Otherwise take $v=e_j+w$ and use $|K|>(1+Lw)|D|$. Indeed $x\mapsto x+(Lx)w$ maps $D$ into $K$ with determinant $1+Lw$. Its image misses a coordinate vertex. If $w_i>0$, take $e_j$ with $j\ne i$. A preimage $x\in D$ would have $Lx>0$ but $x_i+(Lx)w_i=0$. Since $K$ is full dimensional, strict containment of this compact image implies strict inequality of volumes.

## From the support to two distinguished directions

Put $R=K\cap(b-K)$. By [full support and compactness](src/TripleSupport.lean), every $x\in K$ has a representation $x=ru$, $b-x=(2-r)v$ with $u,v\in K$, $0\le r\le1$. Indeed the other two points lie in copies whose scale factors sum to at most $2-r$. Convexity and $0\in K$ allow the remaining weight to be placed at zero. The attainable set of first points is closed.

For nonzero $x$ choose $x=tu$, $u\in K$, with $t\in[0,1]$ minimal. The preceding representation applied to $u$ forces $r=1$, hence $u\in R$. If $b\in K$ this implies $b-K=K$. Reflection gives centroid $b/2$, while the triple gives $b/3$, proving the [symmetric alternative](src/RadialCore.lean).

Otherwise there is a linear functional positive on $R$ by strict separation. Normalize points of $R$ by its value. A coordinate of the normalized points has distinct minimum and maximum, since $K$ has interior. Choosing the two attaining directions as coordinate vectors gives a [linear frame](src/CoreFrame.lean) with $D\subseteq K\subseteq\mathbb R^2_+$ and $b-e_1,b-e_2\in K$ in the new coordinates. In dimension two these are exactly the vertices $e_2+w,e_1+w$ for $w=b-(1,1)$. Strict containment would imply

$$ Lb=2+Lw<3Lc=Lb.$$

Thus $K=D$. Conversely the simplex array already has the required totals, and the sum of each row's two coordinates is an admissible scale.

## Context

The motivating observation in [Peng's earlier notes](https://github.com/Magicalliuning/math-research-supplements/blob/a19c2f8578eab78790ec65fd87d774763aca25f0/research-20261229/supplements/B-%E5%87%B8%E4%BD%93%E6%B7%B7%E5%90%88/06-%E5%8E%BB%E6%8E%89%E4%B8%8B%E9%97%AD%E6%80%A7%E4%B8%8E%E5%85%B1%E5%90%8C%E5%8D%8A%E5%BE%84%E9%9A%9C%E7%A2%8D.md) concerned the obstruction from the maximum of two linear forms on a quadrilateral. The present argument treats arbitrary planar convex bodies with a specified anchor. For the original unconstrained problem see [Wang](https://doi.org/10.1214/14-PS250), [Grunspan on quadrilaterals](https://zenodo.org/records/25563853) and [Kulhia on explicit joint mixes](https://zenodo.org/records/25421222). No outside mixability theorem is used as a hypothesis.
