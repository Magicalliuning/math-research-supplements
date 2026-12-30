# A joint test by finite families of projected absolute deviations

Liuning Peng · Lean 4 development with OpenAI Codex

For a compact convex body $K\subseteq\mathbb R^d$ with nonempty interior, let $\mu=U(K)$, $c=\int x\,d\mu(x)$ and $n\ge1$. Given finitely many cuts $q_j=(L_j,t_j)$ with real linear forms $L_j$ and real offsets $t_j$, define

$$ H_q(x)=\sum_j|L_jx-t_j|-\|x\|^2. $$

[width_iff](src/FiniteWidths.lean) proves that an exact coupling exists if and only if for every such list there is a single tuple $x_i\in K$, $\sum_i x_i=nc$, with

$$ \sum_i H_q(x_i)\le n\int H_q\,d\mu. \tag{1} $$

Different tests may use different tuples. Each tuple is tested on all the listed directions together. Nonnegative weights are included by multiplying each form and offset by its weight. The empty list is allowed.

## Why one quadratic is enough

Write $D_\alpha(L,t)=\int |Lx-t|\,d\alpha(x)$. Suppose probability measures $\alpha,\beta$ are supported on one compact set, $D_\alpha\le D_\beta$ everywhere and $\int\|x\|^2\,d\alpha\ge\int\|x\|^2\,d\beta$. Then $\alpha=\beta$.

For $|s|\le B$ we have $\int_{-B}^B|s-t|\,dt=s^2+B^2$. Integration in $t$ therefore compares the two second moments in every direction, and summation compares $\int\|Ax\|^2$ for every linear map $A$. Taking $Ax=\|v\|^2x-\langle v,x\rangle v$ gives the reverse comparison in direction $v$, since

$$ \|Ax\|^2=\|v\|^4\|x\|^2-\|v\|^2\langle v,x\rangle^2. $$

Consequently the continuous nonnegative deficit $D_\beta-D_\alpha$ integrates to zero on every sufficiently large interval and vanishes identically. The right derivative of $D_\alpha(L,t)$ in $t$ is $2\Pr(LX\le t)-1$. This recovers the distributions including their atoms. Characteristic functions then recover the entire measure. See [the interval identity](src/AbsolutePotential.lean), [right derivatives](src/PotentialLaw.lean) and [trace_rigidity](src/TraceRigidity.lean).

## Why the tests yield one law

The forward implication of (1) follows by sampling a joint law. Conversely, first allow separate nonnegative prices on absolute deviations and on the negative squared norm. If the quadratic price is positive divide through by it. If zero, the constant tuple $(c,\ldots,c)$ works by convexity of absolute value. For prices assigned to named rows, sum over the row labels and apply (1). Cyclically permuting that tuple shows that one permutation pays at most the requested amount.

On the compact set of balanced tuples consider all probability laws. For any finite set of the row inequalities, the vectors of expected excess cost form a compact convex set. If it misses the nonpositive orthant, strict separation gives nonnegative prices contradicting the previous paragraph. Compactness allows all inequalities to be imposed on the same probability law. Each row then satisfies the hypotheses of trace rigidity, with $\beta=\mu$. See [the separation lemma](src/PositiveMoments.lean) and [common_prices](src/CommonPrices.lean). No independence, absolute continuity of the joint law or simultaneous differentiability is assumed.

## Contact count and finite candidate sets

Fix a minimizing tuple. For each row $i$ take the linear space $E_i$ of two-sided local motions inside $K$ tangent to the test hyperplanes through $x_i$. Along each such motion the sum of the absolute values is locally affine. If $\sum_i v_i=0$ with $v_i\in E_i$, changing the rows by $\pm sv_i$ gives the average change $-s^2\sum_i\|v_i\|^2$ in total cost. Minimality forces $v_i=0$ for every row. The addition map from the product of these spaces into $\mathbb R^d$ is injective. In particular,

$$\sum_i\dim E_i\le d.$$

At $n=d+1$ at least one row is pinned. This means that there is no nonzero two-sided displacement there preserving every active test plane. See [minimizer_rigid](src/WidthContact.lean) and [Rigid.rank](src/ContactRank.lean).

For a polytope presented by finitely many linear inequalities, $E_i$ is the joint kernel of the normals of all tight body inequalities and all active test planes in row $i$. The equivalent isolation condition in [PolyContacts](src/PolyContacts.lean) uses the vector sum equation and those tight equations. It requires uniqueness even among solutions in the full ambient space. An assignment of active equations to the rows identifies at most one candidate, so the number of candidates is finite. The cost on the right of (1) involves only first absolute moments and a single second moment of the given uniform law.

## From circumscribed polytopes back to Wang's question

[TangentApproximation](src/TangentApproximation.lean) adds the normal of every requested test to a finite family of supporting planes of $K$. Additional supports cut off the compact part of a bounding box at distance at least $1/(m+1)$ from $K$. Thus all the outer bodies contain $K$, lie in one box and use supporting planes that remain tight. For each fixed test the uniform integrals and centroid converge by domination. A subsequential limit of the finite witnesses satisfies (1) on $K$. There is no need to preserve isolation at the limit. This proves [finite_check_iff](src/FiniteReduction.lean) at each fixed dimension and count. The earlier [cylinder projection](src/Reduction.lean) gives the stated all-dimensions equivalence at critical counts.

## Scope and related work

The [Cramér–Wold theorem](https://doi.org/10.1112/jlms/s1-11.4.290) and [Koshevoy and Mosler's lift-zonoid theory](https://wisostat.uni-koeln.de/sites/dep_econometrics/pdf_publikationen/1998_KoshevoyM98.pdf) give classical context for recovery of a law from projected data. Kulhia's [projection examples](https://github.com/jaakkokulhia/mixes-lean/blob/c73d21a893530a7244fbc9627ce8f63fa938827e/Mixes/ProjMain.lean) concern more general laws and distinguish separate projected mixability from joint feasibility. See also Peng's [finite tests on pentagons](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/tree/8cb3cd458a26c604a7858c10f6ea94132929e893/increments/pent). This argument is dimension-independent and does not use a solution of the pentagon problem.

The comparison of weighted finite observations was motivated in part by OpenAI's [normalized mean width of pairs and triangles](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/SpectralBooks/TriangleWidth.lean) and [weighted finite protocols](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean). Each absolute deviation is the distance between the projected point and the offset in one dimension. The tensor pricing and entropy theorems are not used as inputs. The [logarithmic volume inequality](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/091.md) has origin symmetry hypotheses, which are absent from this reduction. No code or unverified theorem from those projects is imported.

The universal inequality remains to be proved or violated. Finiteness is per list. There is no bound here on the number of cuts needed to detect all failures.
