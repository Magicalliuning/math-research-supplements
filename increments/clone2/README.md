# Matrix and endpoint criteria for the two-copy cloning game

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782) · 29 December 2026

**[The improved strict upper bound is 0.57488965756](gram)** for arbitrary finite strategies and the commuting relaxation. The additional Gram squares and 3,641 identities are checked by exact arithmetic. Lean verifies the comparison under the stated inputs.

**[Sharpened end-to-end unconditional Lean 4.33.1 Level-1×1 SOS upper bound `ω₂ ≤ 179978251476379 / 312500000000000 ≈ 0.5759304 < 0.57594 < 0.57734 < 0.595695`](sos_l1x1)** cuts our prior formally proven upper-bound gap above $(4+s)/16$ by more than $2.2\times$ (`+2.524e-3 → +1.115e-3`) directly on the literal physical density-matrix / unitary game `Clone2.Physical.omega2` across all positive finite private dimensions `dA, dB > 0`, with zero rotation derivatives, zero stationarity assumptions, zero `native_decide`, and pure-kernel checking via the tree-based `sos/FastBridge.lean` engine (147 certificate modules covering 5,818 1-step orbit witnesses, 1,454 canonical moments, 6 $S_3 \times S_3$ irrep Gram blocks totaling 350 columns, and 173,672 Pauli-word orbit updates across 116 chunks; 27 audited Lean 4.33.1 theorems, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only, clean 168-module scratch replay in `877.23s` with `JOBS=3`).

**[End-to-end unconditional Lean 4.33.1 SOS upper bound `ω₂ ≤ 90209264925257 / 156250000000000 ≈ 0.5773393 < 0.57734 < 0.595695`](sos)** proves a formal unconditional upper bound and two-sided bracket `(4+s)/16 ≤ ω₂ ≤ 90209264925257/156250000000000` directly on the literal physical density-matrix / unitary game `Clone2.Physical.omega2` across all positive finite private dimensions `dA, dB > 0`, with zero rotation derivatives, zero stationarity assumptions, zero `native_decide`, and pure kernel `decide +kernel` checking (`PauliAlgebra.lean`, `Symmetry.lean`, `CertBridge.lean`, `CertL1.lean`; 34 audited Lean 4.33.1 theorems, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only, clean 20-module scratch replay in 345.12s).

[Concrete Gaussian-rational no-go witnesses for degrees $k = 2$ and $k = 3$](witness_k3) construct two explicit $d = (1, 1)$ unitary strategies via exact Cayley transforms over $\mathbb{Z}[i]$ directly on `Clone2.Physical.omega2` / `PhysPairs s`, certify negative control $\lambda_{\max}(\mathcal{G}-4I) \le 5.197 < s$ by exact integer Cholesky / $\ell_1$-diagonal dominance, and prove unconditionally that no degree-2 or degree-3 polynomial interval majorant of $1/(s-x)$ on $[-2, 2]$ can hold on `PhysPairs s` (`no_degree2_interval_majorant`, `no_degree3_interval_majorant`; 24 audited Lean 4.33.1 theorems, zero `sorry`, standard axioms only, clean scratch replay in 182.77s).

[End-to-end physical formalization of the unrestricted two-copy cloning game](physical) defines the literal finite-dimensional unitary game `omega2` over arbitrary local private dimensions $d_A, d_B > 0$, proves the pure-state reduction, Schur-complement equivalence to `PhysPairs s`, direct-sum convexity, phase-flag realizability, the unconditional three-cycle lower bound $(4+s)/16 \le \omega_2$, and instantiates the all-degree unification and $\lfloor n/2\rfloor+1$ Helly-Sion reduction directly on `omega2` (24 audited Lean 4.33.1 theorems, zero `sorry`, standard axioms only).

[All-degree normal forms, Vieta-Helly-Sion minimax, and finite-mixture obstructions](normal) characterize every cycle-tight polynomial majorant of degree $k=n+2$, prove that a single common majorant exists exactly when every $\lfloor n/2\rfloor+1$ instances admit one (with an explicit mixture of at most $\lfloor n/2\rfloor+2$ instances otherwise), and unify this with occupied-point duality and matching quadrature.

[A common polynomial in every fixed degree](duality) exists exactly when adaptive majorants on occupied spectral points suffice. Matching quadrature gives an equivalent test.

[A single pair of parameters](minimax) suffices whenever the two-parameter sixth-degree test works separately on all instances. The proof combines a compact parameter bound, Helly and minimax.

[The optimized sixth-degree test](sextic) has an exact three-point remainder and two polynomial comparisons through moment seven. It is exact on all spectral lists with at most two active points besides the contacts.

[The earlier upper bound of 0.574889663993](sharpen) follows from joint estimates on thirteen signed moments in Abdul-Hadi's certificate. This is a written result with exact coefficient checks and Lean proofs of the new estimates. The unrestricted exact value remains open.

[An all-degree polynomial comparison](ladder.md) pairs upper tests with feasible lower trials. Degree six suffices for an interval of initial parameters on the cycle, the singlet partial-swap moment curve, the rational gate direction and their finite mixtures.

[A finite-moment counterexample in every degree](finite-moments.md) holds even for the same pure input and unitarily equivalent mixed blocks. The true Bell payoff and the endpoint resolvent differ in opposite directions.

[An input-level counterexample](bell-probe.md) has identical two-party marginals and identical endpoint tests of every degree, yet the joint Bell scores differ by 1/8.

[A rational gate witness](gate-witness.md) excludes every common parameter at or above 0.29803 in the fourth-degree test. The parameter 1/4 still passes on that endpoint direction.

[One parameter for the fourth-degree test](quartic.md) reduces a sufficient condition for the cubic upper bound to a moment inequality. We establish the degree threshold on the cycle and singlet partial-swap moment family.

[Eight mixed directions](krylov.md) approximate the unrestricted supremum to within $10^{-11}$ while leaving both endpoint vectors, all responses and their dimensions free. The smaller optimization remains open.

[Endpoint trials with a certified error bound](endpoint-note.md) give a second reduction from the two endpoint vectors. A gain greater than $39/10^6$ over the cubic score forces a positive trial by depth three. Whether such trials exist is open here.

## Square purifications

Fix the left space $H$ and all three measurements in Section 6 of Nazeeh Abdul-Hadi's [Fixing one player in the two-copy quantum cloning game](https://github.com/nazeeh111/open-physics/blob/600eae0d05c7b6140492302c97634614fe476847/problems/two-copy-cloning/paper/fixed.tex#L490-L634). In that array, **the auxiliary space can be taken to be $H$**. The bound there was $16\dim H$. Each cell can be replaced by its canonical positive square factor while preserving its left marginal and weakly increasing the score after changing the right rotations. This holds even for singular marginals and zero cells.

The array results start at the array formula. A [separate theorem](#a-separate-rank-theorem-at-the-physical-endpoints) below starts from the physical Bell contraction. The equivalence of that formula with the [unrestricted finite game](https://arxiv.org/abs/2608.00930) in both directions is used from the cited paper. No restriction is put on either player's dependence on the full question. The dimension of $H$ remains unbounded. The dimension reduction alone gives no numerical endpoint.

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

## Removing all three measurements

[Hubs.lean](Hubs.lean) proves `Clone2.hub_criterion`. At each fixed dimension, replace all three projective measurements by **zero products inside three lists**. The resulting test uses 41 positive semidefinite matrices on a single space.

Keep $R_{ij}, B,C_i,D_j$ as above and add sixteen positive semidefinite $E_{ij}$. Require $E_x E_y=0$ for different cells, $C_i C_k=0$ for different rows and $D_j D_l=0$ for different columns. No relation is imposed between lists. Use the same total trace normalization on $R$. The exact test becomes
$$
\sum_{ij} L(I,E_{ij};(R_{ij}))
+\frac{L(I,B;(R_{ij})_{ij})}{16}
+\frac14\sum_i L(I,C_i;(R_{ij})_j)
+\frac14\sum_j L(I,D_j;(R_{ij})_i)
\le 4w .
$$
The first occurrence of $L$ uses one cell at a time. All 64 square-root terms have the same form.

For the forward direction, the canonical positive factor of a projected sum has range inside that projection. The same construction applies to a single cell. This supplies the three orthogonal lists. In the reverse direction, [Support.lean](Support.lean) projects onto their ranges and assigns the unused orthogonal complement to one label in each list. A right rotation in a one-cell term preserves its projected norm. The other nine sums use the simultaneous realization above. This proves both implications even when some labels have zero mass. It leaves the displayed inequality open at $4w=\tau/4$.

## Restriction to 25 simultaneous matrix equations

[Critical.lean](Critical.lean) proves `Clone2.critical_criterion`. For each of the 25 operators $A$ from the four lists $E,B,C,D$ write $I(A)$ for the corresponding singleton, whole array, row or column, respectively. The labels index these sets even when two matrices happen to coincide. In the preceding test one may impose all the equations
$$
\sum_{x\in I(A)}\sqrt{A R_x A}=A^2 .
$$
On this smaller set the whole left side reduces to
$$
Q=\sum_x\operatorname{Tr}E_x^2+\tfrac1{16}\operatorname{Tr} B^2
  +\tfrac14\sum_i\operatorname{Tr} C_i^2+\tfrac14\sum_j\operatorname{Tr} D_j^2.
$$
In particular an improvement exists if and only if the equations, the original normalization and zero products allow $Q>\tau/4$ in some finite dimension.

The equations are the familiar fixed point form of the Bures–Wasserstein barycenter equation with a rescaling. The implication needed here includes singular matrices. [Balance.lean](Balance.lean) proves it directly. For one projected list $X_i$, maximize the squared norm of $S=\sum_i X_i U_i$ over independent right unitaries. This compact optimization takes place at fixed dimension. Take $A=\sqrt{SS^*}$ and realign each $X_i$ by a unitary $V_i$ so $A^*X_iV_i$ is positive. For $Y=\sum_i X_iV_i$, the overlap estimate gives $\operatorname{Re}\operatorname{Tr}(A^*Y)\ge\|A\|_F^2$ while maximality gives $\|Y\|_F\le\|A\|_F$. Hence $Y=A$, giving the matrix equation after multiplication by $A^*$. The support stays in the prescribed range, so the 25 choices respect all three orthogonality constraints. Taking traces gives the reverse comparison through the previous criterion. No attainment across dimensions is assumed.

## The coupled criterion

[Coupled.lean](Coupled.lean) proves `Clone2.coupled_criterion`. **The same witness may be required to satisfy sixteen further equations.** Write $D_x^{\rm in}=\sqrt{R_x}$, and for this paragraph write $F_x(A)=\sqrt{D_x^{\rm in} A^2 D_x^{\rm in}}$. For $x=(i,j)$ impose
$$
Q R_x= F_x(E_x)+\tfrac1{16}F_x(B)+\tfrac14 F_x(C_i)+\tfrac14 F_x(D_j).
$$
Here $Q$ is the quadratic score above, with no averaging over the four questions. For every nonnegative $t$ and each fixed $H$, an array with score greater than $t$ exists exactly when all 41 equations allow $Q>t$ with the stated positivity, normalization and orthogonality constraints. In particular, to establish the conjecture it would suffice to exclude such solutions at $t=\tau/4$ uniformly in $H$.

**Proof of the extra conditions.** Fix the three left measurements from a violating array. [Attain.lean](Attain.lean) gives a maximizing square array for those measurements using compactness at fixed dimension. Let its value be $q$. The 25 balanced factors can be chosen inside the original measurement ranges. Consequently, for these fixed factors, every positive list $S$ has payoff at most $q\sum_x\operatorname{Tr} S_x$ by homogeneity and simultaneous realization. At the original list $R$ there is equality, and $q=Q$.

Now change a single marginal to $WW^*$. Use the four polar rotations in [Algebra.lean](Algebra.lean) at $D=D_x^{\rm in}$ to form a weighted sum $Y$ of the four adjacent factors times their right rotations. The real trace pairing with $W$ bounds the weighted sum of root fidelities from below, with equality at $W=D$. Therefore $D$ maximizes $2\operatorname{Re}\operatorname{Tr}(W^*Y)-q\|W\|_F^2$. Since $q>0$, [CellLaw.lean](CellLaw.lean) gives $Y=qD$. Multiplication by $D$ yields the displayed equation. The argument applies also at a zero cell and uses no matrix inverse.

## Equal ranks and a common range of scales

[Rank.lean](Rank.lean) gives a further necessary condition for a strict improvement. In the coupled test one may require
$$
\operatorname{rank} R_x=\operatorname{rank} B,\qquad
(16Q)^2\operatorname{Tr} R_x\ge1
$$
for **every** cell $x$. More strongly, the selected witness has square factors $X_x X_x^*=R_x$, all in the same right coordinates, such that $\sum X_x=B$, $B^* X_x=\sqrt{B^*R_x B}$ and for every orthogonal projection $P$,
$$
\|X_xP\|_F^2 \le \operatorname{Re}\operatorname{Tr}((BP)^*X_xP),\qquad
\|BP\|_F^2 \le 16Q\operatorname{Re}\operatorname{Tr}((BP)^*X_xP).
$$
In particular $\|X_xP\|_F\le\|BP\|_F\le 16Q\|X_xP\|_F$. Thus the right kernels coincide. The statements concern a witness selected from a violating array at fixed left measurements. They do not assert equality of the ranks of arbitrary game inputs or bound the common rank.

[Derivation](Rigid.lean). At a fixed-measurement optimum the global factor maximizes the full-list squared norm. Align the cells with it by a polar rotation. The sum equals $B$ by equality of the trace pairing and maximality. The [first reflection](Reflect.lean) replaces $X_x$ by $X_x(I-2P)$ in the full sum. Its squared norm cannot increase. For the second reflection, in the local argument at cell $x$ retain the other three polar choices and change $B$ to $B(I-2P)$. The resulting linear coefficient $QX_x-BP/8$ cannot have greater Frobenius norm than $QX_x$, by testing the changed coefficient divided by $Q$ in the local variational inequality. Expansion proves the two estimates. Summing the first with $P=I$ gives $\|B\|_F^2\ge1$, hence the cell mass bound.

The comparison is formalized in `Clone2.comparable`. The necessary restrictions are included in the exact equivalence `Clone2.rank_criterion`. The right kernel assertion is `Clone2.same_kernel`.

## A separate rank theorem at the physical endpoints

[PhysicalRank.lean](PhysicalRank.lean) works directly with the Bell contraction. It does not use the array equivalence. For **any pure strategy maximizing the score at fixed local dimensions**, each player's Schmidt rank across that player versus the remaining systems is divisible by four. More precisely, in that player's endpoint output coordinates the right kernel of the input amplitude matrix equals that of the accepted component. The kernel is a tensor product of the full two-qubit output space with a private subspace.

### Hypotheses and application

At question 11 absorb Bob's endpoint unitary into the state. Write $X$ for its coefficients as a matrix with row $(i,a)$ and column $(j,b)$. Here $i$ is the referee's two-bit word, $a$ indexes all of Alice, $j$ is Bob's two-qubit word and $b$ his private index. Define
$$
Z_{ab}=\sum_{i=0}^3 X_{ia,ib},\qquad Y=I_4\otimes Z.
$$
The normalized Bell vector on the two words is $\sum_i |ii\rangle/2$. Projection gives the matrix $Y/4$ and squared norm $\|Z\|_F^2/4$. The endpoint response on the untested player does not affect this norm. The other three accepted outputs, with all their gates fixed in these coordinates, are three linear functions $L_k$ of the input.

[Endpoint.lean](Endpoint.lean) assumes $q>0$ and
$$
\frac{\|\operatorname{read}(WU)\|_F^2}{4}+\sum_k\|L_k W\|_F^2
\le q\|W\|_F^2
$$
for all $W$ and all right unitaries $U$, with equality at $X,I$. Here $\operatorname{read}$ is the unnormalized contraction defining $Z$. These conditions follow at a fixed-dimension optimum with $q$ the sum of the four conditional success probabilities. A change of Bob's endpoint unitary gives the transpose on the right of $W$, again ranging over all unitaries. Normalizing any nonzero $W$ proves the homogeneous inequality. The same argument at 00 exchanges the players. Finite-dimensional compactness and linearity in the state permit a pure maximizer at fixed dimensions. Lean starts with the stated homogeneous optimization condition. The identification of the registers, compactness argument for the physical game and passage from the original density-matrix score to this hypothesis are written arguments.

### Proof

If $XP=0$ for a right orthogonal projection $P$, compare $X+D$ with unchanged response and $X-D$ with reflection $I-2P$, where $D=YP/(4q)$. Both endpoint inputs become $X+D$. The other three terms satisfy the midpoint convexity inequality. Expanding gives $YP=0$.

Conversely, $YP=0$ makes the linear term of the endpoint reflection vanish. Optimality forces $\operatorname{read}(XP)=0$. Apply this to the line through every nonzero vector in $\ker Y$. [Complex polarization](Polarize.lean) gives $\operatorname{read}(Xvw^*)=0$ for $v,w\in\ker Y$. For nonzero $v$ choose a nonzero private slice $v_k$, and place it in any one output slot $i$ of $w$. Such $w$ belongs to $\ker Y$. The resulting matrix is the outer product of slice $i$ of $Xv$ with $v_k$. Therefore every slice of $Xv$ vanishes.

The Lean theorems `Clone2.Bell.same_ker` and `Clone2.Bell.rank_multiple` give $\ker X=\ker Y$ and $\operatorname{rank} X=4\operatorname{rank} Z$. This permits an unbounded private rank and does not assert attainment of the unrestricted supremum.

## Quantitative endpoint control, including maximizing sequences

The same endpoint model admits an estimate without any assumption that the input is optimal. Take $q>0$ bounding the unaveraged score for all input amplitudes and endpoint responses with the other three maps fixed. Set
$$
\Delta=q\|X\|_F^2-\tfrac14\|Z\|_F^2-\sum_k\|L_k X\|_F^2,
\qquad E=\tfrac14 I_4\otimes Z.
$$
For any orthogonal projection $P$ on the tested player's whole register and any $e>0$, [Quantitative.lean](Quantitative.lean) proves
$$
\|EP\|_F^2\le (1+e)^2\left(q^2\|XP\|_F^2+\frac{q\Delta}{2e}\right).
$$
Here `robust_mass` uses the unnormalized matrix $Y=4E$ and clears the denominator. The theorem `optimal_mass` proves $\|EP\|_F^2\le q^2\|XP\|_F^2$ at zero deficit. For normalized inputs and $q=4\omega_2$ the deficit is four times the gap in winning probability. The bound applies along a maximizing sequence even if no finite dimension realizes the supremum.

For the proof put $D=YP$, $b=\operatorname{Re}\operatorname{Tr}(D^*XP)$ and $m=\|D\|_F^2$. [Defect.lean](Defect.lean) compares $X+uD$ with response $I$ and $X-rD$ with response $I-2P$ for arbitrary $r,u\ge0$. Multiplying the two tangent inequalities by $r,u$ cancels the derivative contributed by the remaining terms and yields
$$
ru(1-q(r+u))m\le u b+(r+u)\Delta .
$$
Set $r=1/(2q(1+e))$ and $u=er$. Expanding $\|D-4q(1+e)XP\|_F^2\ge0$ gives the claimed estimate. No rank, invertibility or spectral separation hypothesis enters the comparison.

## Reverse control for the unrestricted game

The reverse comparison uses one extra finite private summand. Keep the notation $Y=4E$, $P$ and $\Delta$ from the previous section. The additional hypothesis, `Clone2.Bell.Padded`, requires the same ceiling when the old endpoint is embedded into a register with private dimension multiplied by five and the endpoint unitary is arbitrary. A bound on the unrestricted game has this property. For the other questions the old state is embedded by zero extension, and each old response extends by a unitary on the unused complement. The other three scores are unchanged. A bound restricted to the old dimensions alone need not control these comparisons.

[Reverse.lean](Reverse.lean) proves for $0<r\le2$
$$
r(2-r)^2\|XP\|_F^2\le 64r\|YP\|_F^2+32(2-r)\Delta.
$$
For $\Delta=0$, taking $r$ down to zero gives $\|XP\|_F^2\le16\|YP\|_F^2=256\|EP\|_F^2$. At positive deficit, taking $r=1$ shows that along any maximizing sequence the mass on any sequence of right projections tends to zero for the input precisely when it does so for the accepted component. This uses the forward estimate with $e=1$ and the unrestricted ceiling. The projections and dimensions may vary along the sequence.

[Split.lean](Split.lean) gives the construction. For the old output space $K=\mathbb C^4\otimes B$ take the new private space $B\oplus K$. Keep $I-rP$ on the original branch. Route $uP$ into the second summand with a fixed output word $i$, where $u^2=2r-r^2$. The two branches have orthogonal flags. Their combined right matrix has orthonormal rows, so a unitary on the padded space implements it. Comparing the four choices of $i$ and adding gives
$$
(2r-r^2)\|XP\|_F^2+4r^2\|\operatorname{read}(XP)\|_F^2
\le 8r\operatorname{Re}\operatorname{Tr}((YP)^*XP)+16\Delta.
$$
Expand $\|8YP-(2-r)XP\|_F^2\ge0$ to finish. This argument neither assumes an optimal finite strategy nor changes the original quantifiers.

## Verification

Use Lean 4.33.1 and Mathlib [v4.33.1](https://github.com/leanprover-community/mathlib4/tree/v4.33.1). From a built Mathlib workspace run `lake env bash /absolute/path/to/reproduce.sh`. The script builds the modules in order with fresh output and prints the axiom dependencies. The checked results use only `propext`, `Classical.choice`, and `Quot.sound`.

- [Gram.lean](Gram.lean) extends an isometry to obtain the right unitary.
- [Fidelity.lean](Fidelity.lean) proves both comparisons for an arbitrary finite list.
- [Array.lean](Array.lean) proves the dimension reduction and the positive matrix criterion. The left operators are arbitrary in these comparisons, so projective measurements are included.
- [Audit.lean](Audit.lean) lists the axiom queries.

The game and the array reduction are prior work. The argument here uses the standard purification and polar decomposition principles. OpenAI Codex assisted with the derivation, Lean proofs, verification and exposition.
