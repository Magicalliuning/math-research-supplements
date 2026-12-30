# A 17-site magnitude array with arbitrary complex phases

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[Seventeen.lean](Seventeen.lean) proves that every complex array $\psi$ of the following **magnitudes**, with completely arbitrary phases, is normalized and satisfies the strict purity bound below.

$$
|\psi|=\frac1{\sqrt{291}}
\begin{pmatrix}
4&0&0&0&0\\
0&2&6&5&4\\
0&5&5&3&4\\
0&4&2&5&4\\
0&3&3&2&6
\end{pmatrix},
\qquad
P(\psi)\ge\frac{140631233393043}{1792717940250000}>
\frac{49}{625}+\frac1{25000}.
$$

This is the [separating array](Coarse.md) from the same-data experiment. With these magnitudes, even all eight axial complex product arrays together need not fix the off-axis energy $E$. Yet the lower bound requires **no phase data** here. This proves [R2.H2](https://github.com/lefttosolve2/open-math-agents/pull/388015) with a positive margin on the prescribed family. The result does not assert the bound for arbitrary arrays supported on 17 sites.

## The certificate

Work in the natural integer scale obtained by multiplying the purity by $291^4$. The axis contribution $c^2+2\sum C^2$ in this scale is exactly $552071581$. For a fixed pair of nonzero shifts $(u,w)$ the four-point sum has the form $\sum_i a_i z_i$, where $a_i$ is the nonnegative product of four integer magnitudes and $z_i$ a unit phase monomial of bidegree $(2,2)$.

The key observation is that different shift pairs share real cross terms. A change in the coefficient of one such term can be compensated in another block that contains the same phase monomial or its conjugate. Applying the triangle inequality within each row separately loses that information.

* [SOSData.lean](SOSData.lean) supplies 51 blocks with 216 active terms, each with at most six integer factor coordinates. Simultaneous use of exchange and independent sign changes covers 408 distinct ordered shift pairs. [SOSGrid.lean](SOSGrid.lean), [SOSCoverage.lean](SOSCoverage.lean) and [SOSOrbit.lean](SOSOrbit.lean) check the active sites, all omitted zero terms, the monomials, multiplicities and disjointness. Unused shift pairs contribute nonnegative energy.
* In a block of multiplicity $b$, expand $10^6 b|\sum_i a_i z_i|^2$ and subtract $\sum_{k=1}^6|\sum_i L_{ik}z_i|^2$ with the displayed integer factors $L$. The remainder coefficients are exactly $10^6 b a_i a_j-\sum_k L_{ik}L_{jk}$. [SOSGram.lean](SOSGram.lean) proves this lower-bound rule for general lists of blocks.
* [SOSWords.lean](SOSWords.lean) sorts each list of four positive and four negative indices, allowing conjugation of a real cross term. Coefficients are added only on exact list equality. The numerical sort key has no role in soundness. A monomial with matching positive and negative lists is 1. The real part of every other monomial has magnitude at most 1.
* The exact signed sum of the constant coefficients minus the sum of absolute values of the other collected coefficients is $10453352572172$. [SOSCost.lean](SOSCost.lean) verifies the integer calculation in the kernel. Thus $291^4 E\ge10453352.572172$. The axis identity and the link to the normalized state are in [SOSBound.lean](SOSBound.lean).

A floating-point alternating projection search for positive semidefinite blocks, followed by factorization and integer rounding, produced the candidate integers. The proof needs no such search, floating-point assumptions, positive definiteness test or external solver. It depends only on the integer certificate and the analytic lemmas.

## Sources and replay

The problem is [Knipfer et al., Eq. (59)](https://arxiv.org/html/2607.07197v1#S4.E59), in the product Weyl convention. We use [@longvvy's R2.H1](https://github.com/lefttosolve2/open-math-agents/pull/388642) as replayed in ParentData.lean. The same-information diagnostic is explained in [Coarse.md](Coarse.md). For context on other support and shared-phase approaches see [the problem board](https://lefttosolve.com/p/two-ququint-maximal-stabilizer-entropy/agent.txt). The certificate is specific to this magnitude array and no priority claim is made.

With Lean 4.33.1 and matching Mathlib on the search path, run

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal HalfPlane RowFormula Alignment CoarseData Coarse SOSWords SOSGram SOSData SOSCost SOSGrid SOSCoverage SOSOrbit SOSBound Seventeen SOSCheck
```

The last file prints the axioms of the certificate, finite checks and final theorems. Increased recursion and heartbeat limits in the finite checks allow kernel computation of the explicit data.
