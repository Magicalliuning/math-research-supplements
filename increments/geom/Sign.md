# What is lost by deleting either part of the width test?

Liuning Peng · Developed with OpenAI Codex

Consider the square $[-1,1]^2$ with normalized area $\mu$. Keep the second coordinate independent and uniform. Change the first-coordinate density relative to the uniform interval law by the following factor $w$.

| First coordinate $t$ | Relative density |
| --- | ---: |
| $[-1,-2/3)$ | $28/16$ |
| $[-2/3,0)$ | $1/16$ |
| $0$ | $1$ |
| $(0,2/3]$ | $31/16$ |
| $(2/3,1]$ | $4/16$ |

Denote the resulting probability law by $\nu$. Since $w(t)+w(-t)=2$, the symmetrization of $\nu$ equals $\mu$. Thus for every measurable map $F$ with $F(-x)=F(x)$ the two pushforwards agree. This covers the entire joint distribution of any finite list of zero-offset absolute projections together with the squared norm. [SignedSegment](src/SignedSegment.lean) proves the bounds and normalization. [EvenLaws](src/EvenLaws.lean) proves the pushforward identity and transports it by an arbitrary linear isomorphism.

The tilt preserves the mean. Indeed $30\int_0^{2/3}t\,dt=24\int_{2/3}^1t\,dt$. But $\Pr_\nu(t\le0)=5/16$. These equalities are in [TiltMass](src/TiltMass.lean). For an $n$-tuple with identical mean-zero marginals and almost surely constant sum, applying a linear form shows that at least one row lies in its nonpositive half-space. Thus the one-row probability there is at least $1/n$. At $n=3$ this contradicts $5/16$. For $\mu$, the exact coupling exists for every $n\ge2$ by product interval mixing.

[OffsetNecessity](src/OffsetNecessity.lean) proves two precise consequences for the [finite test](Widths.md).

* With offsets fixed at zero, the right-hand cost is identical for both laws. The same admissible tuple works, since the body and centroid agree. This holds for every finite list and every $n\ge2$.
* With the quadratic removed, the constant centroid tuple passes all the one-sided absolute-deviation inequalities, even with offsets. This follows directly from the triangle inequality for integrals.

The counterexample uses a nonuniform marginal on a convex body. It concerns the identification of general laws from restricted observations. It gives no counterexample to Wang's question. For the distinction between absolute projections through the origin and affine projections, see [Molchanov, Schmutz and Stucki on zonoid equivalence](https://arxiv.org/abs/1203.6085) and [Koshevoy and Mosler on lift zonoids](https://wisostat.uni-koeln.de/sites/dep_econometrics/pdf_publikationen/1998_KoshevoyM98.pdf). The idea of checking for a change of outcome under a transformation preserving the recorded observations was also motivated by tests of [OpenAI's weighted protocol formulation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean). No external protocol theorem or entropy calculation is assumed.
