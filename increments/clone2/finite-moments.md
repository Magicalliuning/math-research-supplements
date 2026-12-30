# Identical finite moment data can hide two different Bell payoffs

Liuning Peng · 29 December 2026

For every $n\ge0$ there are two response families on the **same pure input** in the two-copy cloning game with the following properties.

* The two endpoint responses and their accepted vectors agree. The full shifted insertion Gram matrices are unitarily equivalent, as are the mixed blocks $M$.
* For the common normalized endpoint direction $v$, the trial data $e_0,m_0,\ldots,m_{2n}$ in the [inverse test](quartic.md) agree. Here $h=Vv$ and $m_k=\langle h,M^kh\rangle$.
* The actual simultaneous Bell scores on the fixed input differ. The scalar resolvent comparisons $\langle h,(sI-M)^{-1}h\rangle$ also differ, in the opposite order, at **every** $s>2$.

At $n=2$ every fourth-degree test on the given direction agrees, including every choice of the common parameter in the linked note. The actual score difference is $1701/(512\cdot17\cdot257)$.

The full games at fixed responses have the same optimized score by unitary equivalence. The construction changes the response of a specified input and the inverse test on a specified endpoint direction. It does not rule out a polynomial upper bound, or determine the unrestricted score.

## A common physical block

We use the singlet coordinates and endpoint lines of [Abdul-Hadi, Endpoint agreement, Section 8](https://github.com/nazeeh111/open-physics/blob/600eae0d05c7b6140492302c97634614fe476847/problems/two-copy-cloning/paper/trines.tex#L1124-L1195). A basis change on each referee qubit turns the ordinary Bell vector into the singlet $[uv]=(|01\rangle-|10\rangle)/\sqrt2$. The input in these coordinates is
$$
 g=[R_1 A_1][R_2 B_2][B_1 A_2].
$$
Both endpoint responses are identities. Let $S$ swap a player's two output bits. For $z=x+iy$ on the unit circle take the inverse gate $T(z)=(I-S)/2+z(I+S)/2$ on each player at 01 and $T(\overline z)$ at 10, in physical wire order. These gates are unitary on the symmetric and antisymmetric subspaces.

The two endpoint contractions give half the free singlet on each side, so the normalized endpoint direction is $(1,1)/\sqrt2$ in the indicated lines. The mixed contractions on $g$ give the respective singlet amplitudes
$$
 (1+6\overline z+9\overline z^2)/16,\qquad
 (1+6z-3z^2)/16 .
$$
[Singlet.lean](Singlet.lean) checks all coefficients by summing the six-bit coordinates, then computes the average of the four squared amplitudes,
$$
 W(x)=(35+12x+3x^2)/128 .
$$
The polynomial terms are the coefficients of four times the two forward gates tensored together. The integer input has squared norm eight before normalization. The Bell contractions supply a further factor of $1/2$ and the remaining unnormalized singlet has norm $\sqrt2$. This gives the denominator 16 in the displayed amplitudes.

For $c=4-3x^4$, the mixed block satisfies $M^2h=ch$ with $m_0=10+6x$ and $m_1=16+24x-18x^3-6x^4$, by the cited Gram computation. The fixed input is the same at every phase. Equal-weight flags for $x$ and $-x$ therefore give
$$
 \bar m_{2k}=10c^k,\quad \bar m_{2k+1}=(8+2c)c^k,\quad
 \bar W=(35+3x^2)/128,\quad
 \bar F_s=\frac{2s^2+10s+8}{s^2-4+3x^4}-2 .
$$
Here $\bar F_s$ averages the resolvent term, using $(sI-M)^{-1}h=(sI+M)h/(s^2-c)$.

## Two finite laws with the same weights

Let $q=1/16$ and let $Tf(x)=f(x/2)$. For a test function $f$ define
$$
 \Delta_m f=\prod_{i=0}^{m-1}(T-q^i I)f .
$$
Start the two laws at level zero by evaluating $f$ at $x/2$ and $x$, respectively. To advance from level $j$ to $j+1$, keep the same law at half the argument with probability $1/(1+q^{j+1})$, and take the opposite law at the unchanged argument otherwise. The two averages differ by $\Delta_{n+1}f(x)/\prod_{i=1}^n(1+q^i)$. Set $x=1$.

Every moment through order $2n$ is a polynomial of degree at most $n$ in $x^4$. Each such monomial is killed by its corresponding factor. But $Tx^2=x^2/4$, so the multiplier on the nonconstant term of $\bar W$ is strictly negative. For $a=s^2-4>0$ let $f(x)=1/(a+3x^4)$. Induction gives
$$
 (a+3x^4 q^{m+1})\Delta_m f(x/2)
  = q^m(a+3x^4)\Delta_m f(x).
$$
It follows that each next difference is strictly positive for $x>0$. This proves the opposite ordering of the resolvents. At a common threshold in $(3,5)$ one comparison $1+\bar F_s-s$, averaged under its law, is zero while the other is positive. This threshold is below the cubic benchmark.

## Realization and verification boundary

The two laws have the same $2^n$ branch weights $w_i$, with possibly different cosines $a_{+,i}$ and $a_{-,i}$. On each player use labels $(i,\sigma,\eta)$ with $\sigma\in\{+1,-1\}$ and $\eta\in\{0,1\}$. Tensor $g$ with the pure flag vector
$$
 \sum_{i,\sigma}\sqrt{w_i/2}\,|i,\sigma,0\rangle_A |i,\sigma,0\rangle_B.
$$
In the first strategy the local mixed gates on the two values of $\eta$ use cosines $\sigma a_{+,i}$ and $\sigma a_{-,i}$ in order, with nonnegative imaginary part of the unit phase. The second strategy interchanges these assignments. Each player controls only on their own label. The complete insertion Gram matrix, including unoccupied flag pairs, changes by conjugation with the common label permutation. The mixed block changes by the corresponding restriction. The input stays on label 0. Since endpoint operations are unchanged, the endpoint direction stays fixed. Every product of insertion blocks preserves the pair of flags. Hence the scalar expressions are weighted averages of genuinely simultaneous realizations. No independent pairwise choice of purification is needed.

[GeometricProbe.lean](GeometricProbe.lean) and [MomentCollision.lean](MomentCollision.lean) prove the finite differences. [FlagProbe.lean](FlagProbe.lean) constructs the common finite weights and proves simultaneous separation. [SplitRoot.lean](SplitRoot.lean) and [ProbeConsequences.lean](ProbeConsequences.lean) verify the threshold and the explicit fourth-degree example. The translation of the coefficient tables to Hilbert-space operators, the cited mixed-block formula and the direct-sum implementation are written arguments. From a built Lean/Mathlib 4.33.1 workspace run `lake env bash /absolute/path/to/moment-check.sh`.

[Earlier work on a missing power sum](https://github.com/nazeeh111/open-physics/blob/600eae0d05c7b6140492302c97634614fe476847/problems/two-copy-cloning/paper/moments.tex) concerns separate traces of words in a different one-sided comparison. The present test compares endpoint moments, a fixed physical input and its true Bell payoff. It follows the same diagnostic principle as the [phase example](bell-probe.md). OpenAI Codex assisted with the construction, proof development, calculations, Lean and exposition.
