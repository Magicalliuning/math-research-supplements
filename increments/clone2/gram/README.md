# A strict bound of 0.57488965756 for the two-copy cloning game

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782) · 29 December 2026

For the [unrestricted game of Naig and Fenner](https://arxiv.org/abs/2608.00930) and its commuting relaxation,
$$
 \tau/16 \le \omega_2 \le \omega_{\rm c} < 0.57488965756,
 \qquad \tau^3-14\tau^2+47\tau-26=0,\quad 9<\tau<10.
$$
The improvement is in the upper bound. The three-cycle lower bound, attributed to skippyssk with its cubic value obtained by Xiang and Patel, could still be optimal. See [the history and prior results](https://github.com/nazeeh111/open-physics/blob/5ca42f2d9578ba5b8953d94e6acaee3e95f69c1e/problems/two-copy-cloning/PRIOR.md).

This note adds Gram squares on short words to the signed certificate of [Nazeeh Abdul-Hadi](https://github.com/nazeeh111/open-physics/blob/5ca42f2d9578ba5b8953d94e6acaee3e95f69c1e/problems/two-copy-cloning/paper/retained.tex). It is independent of our [thirteen-term estimate](../sharpen). Both use the same prior analysis. The new estimate improves the bound in that prior analysis by $0.00000000673732551$. The new result is a written comparison with exact integer and rational checks. Lean verifies the new positive-square argument, interpolation and closing inequalities under explicit hypotheses. The physical and variational inputs and coefficient extraction are outside Lean.

## 1. Inputs to the comparison

Put $z=4\omega_{\rm c}$, $L=0.57488965756$ and $U=0.57488966429732551$. The cited theorem gives $z<4U$. Suppose $4L\le z$. Then $2.299558<z<2.2995589464$. Hence the earlier inequalities on limiting masses and the variation estimates apply. The lower restriction $4U\le z$ in the earlier final rectangle is unnecessary for the signed inequality. That restriction only entered in choosing the endpoints for the last check.

Use the same averaged real moments $m_\nu$ of accepted vectors $g_0,g_1,g_2,g_3$. Both players see the whole question. The only inter-player commutation required is that of their represented output algebras. The averaging includes the two question symmetries and independent axis rotations. The masses are $a,b,b,a$ with $a,b\ge0$ and $a+b=1/2$. No maximizing state or finite upper bound on dimensions is assumed.

Our starting point is the signed comparison preceding the absolute value step in [Sections 4–6](https://github.com/nazeeh111/open-physics/blob/5ca42f2d9578ba5b8953d94e6acaee3e95f69c1e/problems/two-copy-cloning/paper/retained.tex#L582-L794). At the true $z$ we have
$$
 z\le G(z)=\sum_\nu f_\nu(z)m_\nu.
$$
Here $f$ includes the scale division in the cited paper. The long-word coefficients stay unchanged through the following construction. All functions of the trial variable are affine when the moments are fixed. We need the inequality only at the unknown true value.

## 2. Additional positive squares

A row $r=(x,c,d)$ is a boundary and two ordered words, one for each player, with combined length at most two. Write $V_r=D(c,d)g_x$ using the [Pauli convention of Section 3](https://github.com/nazeeh111/open-physics/blob/5ca42f2d9578ba5b8953d94e6acaee3e95f69c1e/problems/two-copy-cloning/paper/retained.tex#L363-L413). Letters include the corresponding conjugated referee Pauli. Let $p,q$ separately permute axes $1,2,3$ on the two wires, fixing 0. For an axis permutation $p$ use
$$
 w_0(p)=1,\quad w_1(p)=3[p(1)=1]-1,\quad
 w_2(p)=[p(2)=1]-[p(3)=1],\quad w_3(p)=\mathrm{sgn}(p).
$$
For a descriptor $(r,f,g)$ take the vector
$$
 X_{rfg}=\sum_{p,q}w_f(p)w_g(q) V_{(p,q)r}.
$$
For each factor block with integer matrix $F$ and these row descriptors, **add** to $G$ the nonnegative quantity
$$
 10^{-31}\sum_j\left\|\sum_i F_{ij}X_i\right\|^2 .
$$
The step is useful because off-diagonal coefficients can cancel signed terms already in $G$. The block dimensions, in order, are $256\times165$, $244\times153$, $198\times107$, $44\times26$, $26\times11$. These are actual factors so no numerical positive-eigenvalue check is required. The verifier expands all term pairs. In the earlier routine `squares` the numerator is four times the displayed sum before division, hence the compensating divisor $4\cdot10^{31}$. A separate expansion enumerates both permutations in each pairing and uses the relative transformation $p^{-1}r$ to undo the one on the left. The two expansions use the same Pauli word arithmetic and agree coefficient by coefficient.

## 3. Affine equations

The second part adds 3,641 equations (735 trials, 2,778 rotations and 128 skew variations) that vanish in the averaged limit at $z$. They use the [earlier insertion, rotation and stationarity identities](https://github.com/nazeeh111/open-physics/blob/5ca42f2d9578ba5b8953d94e6acaee3e95f69c1e/problems/two-copy-cloning/paper/retained.tex#L724-L767). For each record let $y$ denote its signed integer and use a common multiplier $y/10^{21}$.

* A trial record uses the insertion of $16P$ on its indicated side against the sum of accepted vectors, minus $16z$ times its original moment. This is zero at the limit since $P_x\sum_j g_j-zg_x\to0$.
* A rotation record selects the indicated nonzero derivative row, numbered from zero, including the referee factor. The rotation average annihilates this derivative.
* A skew record uses $\operatorname{Re}\langle g_x,(W-W^*)\sum_j g_j\rangle$, with one local word and zero total mask. The limiting first variation vanishes. The zero mask ensures the referee factor is scalar.

The input weights are converted to the normalization of `short/second.py` by multiplying the trial integers by 64, the rotation integers by 4 and the skew integers by 1. Divide the resulting list by $64\cdot10^{21}$. A second computation uses the reversed-word rule in `increments/check.py`. Both are performed with rational trial arguments.

## 4. Two rational profiles

Call the modified affine expression $G'(s)$. At the actual argument $G'(z)\ge G(z)\ge z$. For any trial argument the two bare coefficients and five sums of absolute values give the following upward-rounded entries in units of $10^{-14}$. Long terms are included. Their absolute charges are the unchanged tail of the earlier signed comparison.

| Trial | $d_0$ | $d_1$ | $r_{00}$ | $r_{01}$ | $r_{03}$ | $r_{11}$ | $r_{12}$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $4L$ | 459911725994675 | 459911725976278 | 19538 | 104163 | 21598 | 30983 | 33015 |
| $4U$ | 459911725927320 | 459911725993570 | 199346 | 864867 | 401162 | 79543 | 203546 |

Take $\eta=27/25$. At either endpoint $z_i$, divide the row by $10^{14}$. Both
$$
 d_0+r_{00}+(\eta r_{01}+r_{03})/4,\qquad
 d_1+r_{11}+r_{01}/(4\eta)+r_{12}/2
$$
are less than $2z_i$. The earlier absolute caps on the five classes are $a,\sqrt{ab}/2,a/4,b,b/2$, and $(\eta a+b/\eta)/4\ge\sqrt{ab}/2$. It follows from $a+b=1/2$ that $G'(z_i)<z_i$ at both endpoints, with the same limiting moments. As $G'$ is affine this contradicts $G'(z)\ge z$.

[Squares.lean](Squares.lean) proves the factor identity, positivity, tangent inequality, absolute caps transfer and interpolation. [Header.lean](Header.lean) states the finite comparison assumptions and [Bound.lean](Bound.lean) checks both profiles and derives the claimed threshold from them. When assembling the blocks one may concatenate the descriptor lists and use a block diagonal factor, putting the common positive scale into the entries. The positive bare coefficients in the table can be treated by absolute values as well.

## Checks

Use Lean 4.33.1 with Mathlib v4.33.1. From a built Mathlib workspace run

```sh
lake env bash /path/to/gram/replay.sh
python3 -IB /path/to/gram/verify.py /path/to/open-physics/problems/two-copy-cloning
```

Supply a trusted checkout of [open-physics at 5ca42f2](https://github.com/nazeeh111/open-physics/tree/5ca42f2d9578ba5b8953d94e6acaee3e95f69c1e/problems/two-copy-cloning). The [verifier](verify.py) executes the cited Python modules. It checks the signed digests, reconstructs both trial levels, checks the new equations in two conventions and the [new factors](factor.json.gz) by two expansions, including [direct.py](direct.py). All final arithmetic is rational. For the separate prerequisites of the prior result, including the large multiplication and positivity checks, see its [verification instructions](https://github.com/nazeeh111/open-physics/tree/5ca42f2d9578ba5b8953d94e6acaee3e95f69c1e/problems/two-copy-cloning/certificate/short).

At the new lower trial, the two positive margins after rounding are $26349/10^{16}$ and $4309/(36\cdot10^{14})$. At the old upper trial they are $2488694909/(5\cdot10^{16})$ and $22782481711/(45\cdot10^{16})$. The strict comparison uses these four numbers, without extrapolation beyond the checked segment.

The physical reduction, limit identities, prior certificate and conversion of the signed expansion to the profiles are external to Lean. The numerical search used SciPy and SCS and reached an iteration limit. Its numerical objective and feasibility status play no part in the proof. The verifier uses the exported integers as proposed factors and multipliers and computes the margins afresh. OpenAI Codex assisted with proof development, numerical exploration, code, verification and writing.
