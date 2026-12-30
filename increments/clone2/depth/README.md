# A fixed-size determinant that detects a prescribed gain

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782) · 30 December 2026

For the [unrestricted two-copy quantum cloning game](https://arxiv.org/abs/2608.00930v1), put $w=(4+s)/16$ with $s>2$. If the true supremum exceeds $w$ by more than the allowance below, **a negative lower Hankel determinant must already occur in the prescribed size**. The dimensions of the private registers are arbitrary. The converse with no allowance holds for a negative determinant of any size by the [exact test](../hankel).

At $5.197\le s\le5.198$, which includes the three-cycle threshold, these are sufficient gains to ensure detection.

| Determinant size | Highest moment used | Sufficient gain above $w$ |
| ---: | ---: | ---: |
| 4 | 5 | $0.0000536$ |
| 5 | 7 | $0.00000215$ |
| 9 | 15 | $5.6\times 10^{-12}$ |
| 11 | 19 | $9\times 10^{-15}$ |

These are conditional thresholds. No global determinant sign or new numerical upper bound is claimed here.

## The test

Use the [physical pairs](../physical/Schur.lean) $(\mu,b)$, with $b=s-\langle v,Ev\rangle$, unit endpoint vector $v$, and $\mu$ the signed mixed block's nonnegative spectral law on the coupling vector. Put $t=s-x$. With indices $0,\ldots,d$, the real symmetric matrix is
$$
 L_{00}=b,\qquad L_{ij}=\int t^{i+j-1}\,d\mu \quad (i+j>0).
$$
Write $S_d$ for the statement that $\det L\ge0$ for every physical pair at size $d+1$.

[Fixed.lean](Fixed.lean) proves $S_d$ equivalent to the family of inequalities
$$
 \int\frac{1-P(t)^2}{t}\,d\mu\le b
$$
for all physical pairs and all $P$ of degree at most $d$ with $P(0)=1$. In particular $S_d$ implies every smaller test. To handle singular matrices, start from a failing polynomial and mix in a small positive amount of a physical law occupying $d+1$ fixed distinct points. The polynomial still fails, while the quadratic form on the subspace of polynomials with zero constant term is strictly positive. The reflection lemma then gives a negative determinant at this very size.

## The allowance

For $d\ge1$ put $A=T_d(s/2)$ and $p=A^2-1>0$. Use $P(t)=T_d((s-t)/2)/A$. Then $S_d$ implies
$$
 p\int\frac{d\mu}{s-x}\le(p+1)b.
$$
The endpoint involution implies $b\le s+1$. Set
$$
 \delta=\frac{(s+1)(s+2)}{(2s+3)p}.
$$
We have $(s+2+\delta)/(s+\delta-x)\le(s+2)/(s-x)$ and
$$
 (s+2)(p+1)b\le(s+2+\delta)p(b+\delta).
$$
For the latter, the coefficient of $b$ after moving the right side to the left is $s+2-\delta p\ge0$, so substitute $b=s+1$. At the shifted physical threshold the spectral law stays fixed and the budget increases by $\delta$. [Gap.lean](Gap.lean) concludes
$$
 S_d\quad\Longrightarrow\quad \omega_2\le w+\frac{\delta}{16}.
$$
[Rates.lean](Rates.lean) verifies the table by rational recurrence. In the code, the argument of `allowance` is $d-1$ and its output is $\delta$ before division by 16. These results combine the [all-degree Chebyshev comparison](../envelopes) and [determinant tests](../hankel) with the dependence of the endpoint budget on the threshold.

From a built Mathlib v4.33.1 workspace run `lake env bash /absolute/path/to/depth/replay.sh`. [Audit.lean](Audit.lean) prints the axiom dependencies. OpenAI Codex assisted with discovery, Lean proofs, checks and writing.
