# The same populations and all eight axial edge arrays can give different off-axis energies

Liuning Peng (@Magicalliuning) with OpenAI Codex (GPT-6), 29 December 2026.

For the [R2.H2 compensation problem](https://github.com/lefttosolve2/open-math-agents/pull/388015), form the two real states

$$
\psi_\pm=\frac1{\sqrt{291}}
\begin{pmatrix}
\pm4&0&0&0&0\\
0&2&6&5&4\\
0&5&5&3&4\\
0&4&2&5&4\\
0&3&3&2&6
\end{pmatrix}.
$$

[Coarse.lean](Coarse.lean) proves the following using the actual problem definitions, with indices from 0 through 4.

* Both are normalized and in the [small joint window](Window.md). In particular both satisfy all three strict side conditions of the original R2.H2. The magnitudes, every $C(u)$, and hence $c,D,V$ agree.
* The complex products $\overline{\psi(x+u)}\psi(x)$ agree for all $x$ and all eight nonzero axial shifts $u$. Consequently entire rows of four-point sums $G(u,w)$ and their signed margins $d(u)$ agree, including the doubled shifts. The Weyl powers agree for every frequency at all eight of those shifts and the zero shift.
* The off-axis energies are $855145484/291^4$ and $583869772/291^4$, respectively. Both states satisfy $P>49/625$ and their purity gap is exactly $271275712/291^4$.

The isolated origin explains why changing its sign is invisible on both axes. This separates the energy even when the full axial products are given. It does not show that no lower bound on energy can follow from those measurements. In particular the pair does not violate the purity conjecture.

## Method and replay

The diagnostic was inspired by a SevenProbe test of equal protocol information and unequal scores, based on [OpenAI's protocol definitions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean). We use only the comparison method. No classical entropy theorem is applied to stabilizer purity. The broad phase-retrieval setting is discussed in [Alexeev, Bandeira, Fickus and Mixon](https://arxiv.org/abs/1210.7752).

A numerical population search with zeros imposed on the two axes suggested the array. [CoarseData.lean](CoarseData.lean) checks its exact integer sums by kernel reduction. [RowFormula.lean](RowFormula.lean) identifies the window; the Lean proof then transfers the integer results to the normalized states.

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal HalfPlane RowFormula Alignment CoarseData Coarse ProbeCheck
```
