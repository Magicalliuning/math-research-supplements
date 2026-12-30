# A restriction on common quartic certificates

Liuning Peng · 29 December 2026

In the [fourth-degree test](quartic.md), a common parameter valid on every instance must satisfy
$$
  1/(s+2)\le r<0.29803
$$
after the reduction to the clipped parameter interval. The upper end was $1/(s-2)=0.312789\ldots$ before this test. Here $s$ is the root above five of $s^3-2s^2-17s+2=0$. The following single instance excludes the entire discarded interval. **It does not beat the cubic game score.** On this particular endpoint direction the parameter $1/4$ gives a strictly negative comparison.

## Exact instance

Use the [endpoint and mixed insertion convention](https://github.com/nazeeh111/open-physics/blob/600eae0d05c7b6140492302c97634614fe476847/problems/two-copy-cloning/paper/trines.tex#L1073-L1106) with one private qubit per player. Write $G$ for the integer table `gate` in [GateWitness.lean](GateWitness.lean) and $D_0=2500848214$. The first two local bits are physical and the last is private. Let $S$ exchange the physical bits. The two inverse gates in tested-bit-first order are $(G,SG)/D_0$ at 01 and $(SG,G)/D_0$ at 10, with identity endpoint responses. The integer identity $G^\top G=D_0^2 I$ is checked in Lean.

At both endpoints use the same free vector $y$, ordered by the free physical word and then the private bits of Alice and Bob. In zero-based indexing $y_0=y_{15}=50000$, $y_5=y_6=y_9=y_{10}=-1648$, with all other entries zero. Normalize the pair by $\sqrt N$ where $N=2\|y\|^2$. Thus the endpoint expectation is $e_0=1$.

## Reconstructing the moments

Group the columns of $G$ by the inserted bit. The table $G^\top SG$ is block diagonal with two four-by-four integer blocks $W_i$. For a referee word $r=2i+j$ and local indices $a,b$, let $H(r,a,b)$ be the integer sum of the two endpoint insertions, omitting the Bell factor $1/2$. In the first mixed space the numerator of the endpoint image is
$$
 X_0(l,k)=\sum_{r,a,b}G_{a,4i+l}\,G_{Sb,4j+k}\,H(r,a,b).
$$
The other mixed space has $X_0^\top$ by exchanging players, using the private-bit symmetry of $y$. The two Bell factors $1/2$ cancel the Gram scaling by four. The mixed off-diagonal block before division by $D_0^4$ has entries $\sum_i W_i(l,l')W_i(k,k')$ because unequal inserted bits have zero overlap. This block commutes with exchange of the two remaining indices. Thus the next two numerators are
$$
 X_{j+1}=\sum_i W_i X_j^\top W_i^\top,\qquad j=0,1 .
$$
For $k=0,\ldots,4$ the moment is
$$
 m_k=\frac{2\langle X_{\lfloor k/2\rfloor},X_{\lceil k/2\rceil}\rangle_F}
 {N D_0^{4(k+1)}} .
$$
The integer contractions start at the gate table and the endpoint vector. Lean checks the blocks, endpoint norm and symmetry, all entries of the three numerators, and the five numerator-denominator identities by kernel reduction. The identification with the physical insertion model is the coordinate argument above.

[GateThreshold.lean](GateThreshold.lean) proves that the resulting scaled excess $C(r)$ exceeds $10^{-7}$ for every $r\ge29803/100000$ and is below $-3/100$ at $1/4$. The endpoint in the first inequality is deliberately rounded up. The latter inequality implies a strict upper comparison for this endpoint vector only. The gate search used numerical derivatives near the three-cycle with the unused columns completed; no optimization result is trusted by the arithmetic checks.

See [replay instructions](README.md#verification). OpenAI Codex assisted with the search, proof, checks and writing.
