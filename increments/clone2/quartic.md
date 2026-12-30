# One parameter for the fourth-degree inverse test

Liuning Peng · 29 December 2026

We give a common fourth-degree majorant that passes the three-cycle data, the entire singlet partial-swap moment curve specified below, and all their finite mixtures. The minimum degree for a common scalar majorant on this family is exactly four. For the unrestricted problem we reduce the existence of a degree-four certificate to a single moment inequality, still open for general data. Failure of that inequality would rule out the certificate method without necessarily improving the game score.

## Setting and earlier work

Use the normalization in [Abdul-Hadi, Endpoint agreement and the referee state in two-copy quantum cloning, Section 8](https://github.com/nazeeh111/open-physics/blob/600eae0d05c7b6140492302c97634614fe476847/problems/two-copy-cloning/paper/trines.tex#L1068-L1233). In endpoint and mixed order, write the shifted and rescaled insertion Gram matrix as
$$
\begin{pmatrix}E&V^*\\V&M\end{pmatrix},\qquad -2I\preceq M\preceq2I .
$$
Let $s$ be the largest root of $s^3-2s^2-17s+2=0$, so $5.197<s<5.198$. The conjectural winning probability is $(4+s)/16$. For any unit endpoint vector $v$, write $h=Vv$, $e_0=\langle v,Ev\rangle$ and $m_k=\langle h,M^k h\rangle$. The exact test for the upper bound requires
$$
 e_0+\langle h,(sI-M)^{-1}h\rangle\le s
$$
for every finite response choice and every such $v$. The cited paper rules out even instance-dependent scalar majorants of degree at most three on a specific instance with an unused flag. The [earlier Hermite comparison](https://github.com/nazeeh111/open-physics/blob/600eae0d05c7b6140492302c97634614fe476847/problems/two-copy-cloning/ROUTES.md#an-exact-obstruction) gives the quadratic numerator used here.

## Common versus adaptive parameters

Put $D=(s-2)(s+1)^2$, $L(x)=(2-x)(x+1)^2$ and
$$
 p_r(x)=\frac{s^2-3+sx+x^2 + L(x)((s-x)r^2-2r)}{D}.
$$
The identity $D((s-x)p_r(x)-1)=L(x)(1-r(s-x))^2$ proves majorization on $[-2,2]$ for any real $r$.

Define
$$
 B=(e_0-s)D+(s^2-3)m_0+s m_1+m_2,\quad
 d=2m_0+3m_1-m_3,\quad f=sd-2m_1-3m_2+m_4 .
$$
The scaled excess of this majorant is $C(r)=B-2rd+r^2 f$. In spectral coordinates, $d$ and $f$ are the sums of $L(x)$ and $(s-x)L(x)$ against the nonnegative spectral weights of $h$. Hence $f\ge(s-2)d\ge0$. There is some $r$ with $C(r)\le0$ exactly when
$$
 \boxed{\quad f>0\implies fB\le d^2,\qquad f=0\implies B\le0.\quad}
$$
The optimizing choice when $f>0$ is $r=d/f$. [Quartic.lean](Quartic.lean) proves the scalar identities, spectral comparison and singular case.

**Why a single parameter is enough.** The moment data are closed under finite convex mixtures by using matching orthogonal private flags on both sides. Block diagonal responses preserve the flags. Use the square roots of the mixture weights on the endpoint vectors. Each of $B,d,f$ is affine under this construction. For $f>0$ the acceptable parameters form a closed bounded interval. Two disjoint intervals would give, at a point strictly between them, two positive costs with opposite derivatives. Choose a convex combination with zero derivative there. Its minimum is positive, contradicting the boxed test on that mixture. Thus all nontrivial intervals intersect, including for an infinite family by taking the supremum of the lower ends. [OneParameter.lean](OneParameter.lean) proves this equivalence for arbitrary convex families of regular triples.

**Why this covers the common degree-four method.** Take any polynomial majorant on the whole interval of degree at most four passing the cycle data. Its correction $p$ to the numerator $s^2-3+sx+x^2$ must vanish at $-1,2$, since both have positive spectral weight in the cycle and the Hermite bound is exact there. Nonnegativity of $L(x)+(s-x)p(x)$ across $-1$ forces the double zero. Hence $p=L(x)(a+b(s-x))$, with $1+a(s-x)+b(s-x)^2\ge0$ on the interval. Divide this last quadratic by $(s-x)^2$ and set $t=1/(s-x)$. The resulting monic quadratic $t^2+a t+b$ dominates $(t-r)^2$ where $r$ is its vertex clipped to the allowed interval of $t$. Thus some $p_r$ is pointwise no greater than the proposed majorant. [Contacts.lean](Contacts.lean) and [QuarticReduction.lean](QuarticReduction.lean) verify the classification and domination, with $1/(s+2)\le r\le1/(s-2)$.

## The degree threshold on a continuous family

Use the two lists in the cited Section 8. The [partial-swap construction](https://gist.github.com/Magicalliuning/aea098e66946a274e83fe2e06cb9a87a/5e35bb21874f85697d043c28662714644106d32d) has a singlet on each free endpoint line. We keep the indicated equal endpoint combination and vary the real part $x$ of the unit phase over $[-1,1]$. This is a statement about these lists, with no claim covering every possible input to the partial-swap gates.

Both lists have $e_0=1$. The cycle moments through order four are $(16,16,48,80,176)$. For the singlet family put
$$
 A=10+6x,\qquad B_1=16+24x-18x^3-6x^4,\qquad C=4-3x^4 .
$$
The moments are $(A,B_1,AC,B_1 C,AC^2)$, using $M^2h=Ch$ on this component.

* For the cycle, $C(r)=0$ for every $r$.
* For the whole singlet curve, $C(1/4)\le-9/4$. The exact verifier [SwapFamily.lean](SwapFamily.lean) bounds $-16C(1/4)$ at the lower endpoint of the root interval after using the cubic identity. It expands the resulting polynomial minus 38 in positive multiples of $(x-l)^i(u-x)^{9-i}$ on $[-1,7/10]$ and $[7/10,1]$, then bounds the variation across the root interval. The unscaled margin is at least $9/(4D)$.
* [QuarticThreshold.lean](QuarticThreshold.lean) sums the bounds over arbitrary finite mixtures. Conversely, a cubic correction with the required contacts is a constant times $L$. Majorization at $-2$ bounds this constant below by $-1/(s+2)$. The singlet member $x=7/10$ then gives strictly positive excess. Thus even the cycle and this one additional member exclude a common cubic.

The finite-dimensional spectral theorem, physical Gram construction, moment lists and direct-sum interpretation are written inputs. Lean verifies the comparisons beginning from the stated scalar data, including the stronger unrestricted sufficient condition. We do not claim discovery of the cubic obstruction or a bound on the unrestricted optimum sharper than existing results. OpenAI Codex assisted with the derivation, numerical exploration, Lean formalization and writing. See the [replay instructions](README.md#verification).
