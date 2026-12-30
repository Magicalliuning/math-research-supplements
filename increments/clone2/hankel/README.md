# Two Hankel determinant tests for the unrestricted two-copy cloning game

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782) · 30 December 2026

There is one determinant sign per physical endpoint direction for the **entire scalar certificate method at each degree**, with no fitted parameters, inverses of moment matrices or separate rank conditions. A second determinant tests the actual game. Both tests use polynomial moments and retain the common underlying strategy. We prove the reductions in Lean for [the finite physical model](../physical/Game.lean) of [Naig and Fenner](https://arxiv.org/abs/2608.00930v1). We have not established the required universal signs at the conjectured threshold.

Take $s>2$ and $w=(4+s)/16$. For any legal finite pair of responses and unit endpoint direction $v$, let $\mu$ be the spectral measure of the mixed coupling vector against the signed mixed block $M$, and $b=s-\langle v,Ev\rangle$. See [the physical Schur equivalence](../physical/Schur.lean). The pair $(\mu,b)$ ranges over $\mathrm{PhysPairs}(s)$. Write $t=s-x$ for $x\in[-2,2]$ and $G=\int t^{-1}\,d\mu$.

## The true game

For $m\ge0$ use indices $0,\ldots,m$ and form
$$
 L^{(m)}_{ij}=\begin{cases}
 b & i+j=0,\\
 \int t^{i+j-1}\,d\mu & i+j>0.
 \end{cases}
$$
[Exact.lean](Exact.lean) proves
$$
\omega_2\le w \quad\Longleftrightarrow\quad
\forall (\mu,b)\in\mathrm{PhysPairs}(s),\ \forall m,\quad \det L^{(m)}\ge0.
$$
Equivalently, for each pair take only $m=|\operatorname{supp}\mu|$. Hence a negative determinant in **any** size yields $\omega_2>w$. Repeated eigenvalues contribute through their combined weights. The law of zero mass is allowed.

Indeed, with $P(t)=\sum_{i=0}^m v_i t^i$ the form is
$$
 (b-G)v_0^2+\int P(t)^2/t\,d\mu.
$$
If $b<G$, at the support size interpolate $P(0)=1$ and $P(t)=0$ on that support. The form is strictly negative there and positive definite on $v_0=0$ by the Vandermonde determinant at the support and zero. This forces a negative determinant.

## The scalar certificate at fixed degree

Now suppose $s^3-2s^2-17s+2=0$. For any $k=n+2\ge2$ put
$$
 m=\lfloor n/2\rfloor,\quad \epsilon=n\bmod 2,\quad
 D=(s-2)(s+1)^2,\qquad F(x)=(2-x)(1+x)^2.
$$

Use a second matrix of order $m+1$,
$$
 U^{(k)}_{00}=\int\frac{s^2-3+sx+x^2-\epsilon F(x)/(s+2)}{D}\,d\mu-b,
$$
$$
 U^{(k)}_{ij}=\int\frac{F(x)}D\left(1-\frac{t}{s+2}\right)^\epsilon
 t^{i+j-1}\,d\mu\qquad (i+j>0).
$$
The entries need only moments through degree $k$. [Entries.lean](Entries.lean) verifies both polynomial formulas.

[Certificate.lean](Certificate.lean) proves the equivalence
$$
\begin{aligned}
 &\exists p\in\mathbb R[X],\ \deg p\le k,\quad p(x)\ge (s-x)^{-1}\ \text{on }[-2,2],
 \quad \int p\,d\mu\le b\ \text{for every physical pair}
 \\
 &\hspace{18mm}\Longleftrightarrow\quad
 \det U^{(k)}\le 0\ \text{for every physical pair}.
\end{aligned}
$$
Either condition gives $\omega_2=w$ by the achieved three-cycle lower bound. A positive upper determinant rules out the whole degree-$k$ method. It does not certify a better strategy.

For example, degrees four and five both reduce to $U_{00}U_{11}\le U_{01}^2$, with the parity factor retained in degree five. Degrees six and seven use three-by-three determinants. The criterion applies **after universal quantification**. An isolated singular matrix of determinant zero need not give a successful certificate on its own.

## Why the singular cases need no extra tests

The upper form on $v_0=1$ is exactly the cost of a [cycle-tight polynomial](../normal) of degree at most $k$,
$$
 G-b + \int \frac{F(x)}{Dt}\left(1-\frac{t}{s+2}\right)^\epsilon P(t)^2\,d\mu .
$$
On $v_0=0$ only the nonnegative integral remains. The normal form gives a nonpositive direction whenever a common majorant exists. Conversely, suppose there is no common majorant. By [occupied-point duality](../duality) and its [physical realization](../physical/Unify.lean), there is a physical pair and a nonnegative quadrature $\nu$ matching moments through degree $k$ but with $\int t^{-1}d\nu>b$. Every degree-$k$ majorant then fails strictly on this one pair.

Choose $m+1$ distinct points $j/(m+1)$ for $j=0,\ldots,m$. A finite mixture of the phase flags occupies all of them. Mix a sufficiently small positive amount into the bad physical pair. Strict failure persists since all majorants on the added law dominate the true inverse. The new upper form is strictly positive on $v_0\ne0$ by normalization. Its restriction to $v_0=0$ is positive definite by the added points, the strictly positive weight there and Vandermonde injectivity. Its determinant is positive, as required. The perturbation uses only finite-dimensional legal strategies.

## Determinant sign argument and reproduction

[Sign.lean](Sign.lean) uses a reflection. For a symmetric form $H$ nonnegative on $v_0=0$, let $u_0=1$ and $u^THu\le0$. The matrix $R=I-2ue_0^T$ has determinant $-1$. Writing $v=h+v_0u$ gives $v^THRv=h^THh-v_0^2u^THu\ge0$. Even a nonsymmetric real matrix with nonnegative quadratic form has nonnegative determinant, by interpolation to the identity. Hence $\det H\le0$, strictly under the two strict hypotheses.

The general background is classical moment theory, for example [Golub and Meurant on matrices, moments and quadrature](https://www.gerard-meurant.fr/cgestbit_1997.pdf). For the game see [Abdul-Hadi's mixed-block comparison](https://github.com/nazeeh111/open-physics/blob/8af1d17f3744/problems/two-copy-cloning/paper/trines.tex#L1068-L1233) and the [earlier sixth-degree calculation](../sextic). The present upper test uses the physical mixing argument to remove degeneracies at all degrees.

Run `lake env bash /absolute/path/to/hankel/replay.sh` from a built Mathlib v4.33.1 workspace. [Audit.lean](Audit.lean) prints the axiom dependencies. OpenAI Codex assisted with discovery, formalization, verification and exposition.
