# Square purifications for the two-copy cloning game

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782) · 29 December 2026

Fix the left space $H$ and all three measurements in Section 6 of Nazeeh Abdul-Hadi's [Fixing one player in the two-copy quantum cloning game](https://github.com/nazeeh111/open-physics/blob/600eae0d05c7b6140492302c97634614fe476847/problems/two-copy-cloning/paper/fixed.tex#L490-L634). In that array, **the auxiliary space can be taken to be $H$**. The bound there was $16\dim H$. Each cell can be replaced by its canonical positive square factor while preserving its left marginal and weakly increasing the score after changing the right rotations. This holds even for singular marginals and zero cells.

The Lean proof starts at the array formula. The equivalence of that formula with the [unrestricted finite game](https://arxiv.org/abs/2608.00930) in both directions is used from the cited paper. No restriction is put on either player's dependence on the full question. The dimension of $H$ remains unbounded. This result gives no new numerical endpoint.

## A test without right unitaries

Index the cells by $i,j\in\{0,1,2,3\}$. Write $J_{ij}, M_i,N_j$ for the joint, row and column projective measurements. Use sixteen positive semidefinite operators $R_{ij}$ with total trace one on $H$, and nine more positive semidefinite operators $B,C_i,D_j$ on $H$. Define
$$
L(P,A;(R_k))=2\sum_k\operatorname{Tr}\sqrt{A^* P R_k P^* A}-\operatorname{Tr}(AA^*).
$$
By `Clone2.criterion` the desired upper bound $\omega_2\le w$ holds exactly when the following inequality holds for every finite $H$, every such triple of measurements and all these positive operators.
$$
\sum_{ij}\operatorname{Tr}(J_{ij}R_{ij}J_{ij}^*)
+\frac{L(I,B;(R_{ij})_{ij})}{16}
+\frac14\sum_i L(M_i,C_i;(R_{ij})_j)
+\frac14\sum_j L(N_j,D_j;(R_{ij})_i)
\le 4w.
$$
Thus for the three-cycle conjecture the right side is $\tau/4$, where $\tau$ is the largest root of $t^3-14t^2+47t-26$. A strict violation works in the reverse direction too. The Lean parameter `t` is the bound on the sum of the four conditional scores, before averaging.

## Why the nine choices fit together

Write $X_k$ for the rectangular amplitudes of one list after its right rotations. Put $S=\sum_k P X_k$, $A=\sqrt{SS^*}$ and $R_k=X_kX_k^*$. The overlap $\operatorname{Re}\operatorname{Tr}(S^*P X_k)$ is at most $\operatorname{Tr}\sqrt{A^* P R_k P^* A}$. Summing shows $\|S\|_F^2\le L$. For the converse use $X'_k=\sqrt{R_k}U_k$, choosing a right unitary so $A^*P\sqrt{R_k}U_k$ is positive semidefinite. Expanding $\|\sum_k P X'_k-A\|_F^2\ge0$ gives $L\le\|\sum_k P X'_k\|_F^2$ for any prescribed $A$. All lists use the same $\sqrt{R_{ij}}$. Only the rotations vary, exactly as allowed in the array. The joint term depends solely on the marginals.

## Verification

Use Lean 4.33.1 and Mathlib [v4.33.1](https://github.com/leanprover-community/mathlib4/tree/v4.33.1). From a built Mathlib workspace run `lake env bash /absolute/path/to/reproduce.sh`. The script builds the modules in order with fresh output and prints the axiom dependencies. The checked results use only `propext`, `Classical.choice`, and `Quot.sound`.

- [Gram.lean](Gram.lean) extends an isometry to obtain the right unitary.
- [Fidelity.lean](Fidelity.lean) proves both comparisons for an arbitrary finite list.
- [Array.lean](Array.lean) proves the dimension reduction and the positive matrix criterion. The left operators are arbitrary in these comparisons, so projective measurements are included.
- [Audit.lean](Audit.lean) lists the axiom queries.

The game and the array reduction are prior work. The argument here uses the standard purification and polar decomposition principles. OpenAI Codex assisted with the derivation, Lean proofs, verification and exposition.
