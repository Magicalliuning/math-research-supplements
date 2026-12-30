# A strict upper bound of 0.574889663993 for two-copy quantum cloning

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782) · 29 December 2026

For the [unrestricted two-copy game](https://arxiv.org/abs/2608.00930), including the commuting model, the winning probability satisfies
$$
 \tau/16\le\omega_2\le\omega_{\rm c}<0.574889663993,
 \qquad \tau^3-14\tau^2+47\tau-26=0,\quad 9<\tau<10.
$$
This lowers the previous strict upper endpoint by $0.00000000030432551$. The exact value remains open. The contribution here is a refinement of the final estimate of Nazeeh Abdul-Hadi's [A tighter upper bound for two-copy quantum cloning](https://github.com/nazeeh111/open-physics/blob/5ca42f2d9578ba5b8953d94e6acaee3e95f69c1e/problems/two-copy-cloning/paper/retained.tex). We use his signed comparison and coefficient data without altering the large Gram matrices. The lower endpoint comes from the known three-cycle construction credited to skippyssk, with the cubic value obtained by Xiang and Patel. See [sources and credit](https://github.com/nazeeh111/open-physics/blob/5ca42f2d9578ba5b8953d94e6acaee3e95f69c1e/problems/two-copy-cloning/PRIOR.md).

**Verification scope.** This is a written bound using earlier results, exact integer and rational coefficient checks, and Lean 4 proofs of the two new word estimates, grouping and arithmetic. The passage from physical strategies to the earlier signed comparison, its large certificate, word identification, and extraction of the numeric inputs remain outside the Lean theorem.

## 1. What is taken from the earlier comparison

Write $z=4\omega_{\rm c}$. Let $l=0.574889663993$ and $u=0.57488966429732551$. The cited work gives $z<4u$. Suppose $4l\le z$. In particular $2.299558<z<2.2995589464$. Use the limiting, rotation-averaged real moments of that paper, with accepted vectors $g_0,g_1,g_2,g_3$ ordered by questions 00, 01, 10, 11. The masses are $a,b,b,a$ with $a+b=1/2$. Letter numbers and boundary classes follow [Section 3](https://github.com/nazeeh111/open-physics/blob/5ca42f2d9578ba5b8953d94e6acaee3e95f69c1e/problems/two-copy-cloning/paper/retained.tex#L363-L413). A letter includes the conjugated referee Pauli, making it a self-adjoint involution.

We use the signed inequality before absolute values in [Sections 4–6](https://github.com/nazeeh111/open-physics/blob/5ca42f2d9578ba5b8953d94e6acaee3e95f69c1e/problems/two-copy-cloning/paper/retained.tex#L582-L796). The upper expression for $z$ is affine in the trial variable with fixed moments. Its validity at the limiting $z$ follows from the same nonnegative squares and identities. The earlier assumption $4u\le z$ was for the final exclusion rectangle. The signed inequality itself needs only the preceding upper bounds and the mass and overlap estimates, which apply here. In particular the earlier mass argument uses $z>2.299558$. No stationarity equality at a trial endpoint is assumed.

For the five classes $00,01,03,11,12$ the absolute caps are respectively
$$
 a,\quad (\eta a+b/\eta)/4,\quad a/4,\quad b,\quad b/2,
 \qquad \eta=10229/10000.
$$
The second cap follows from $\sqrt{ab}/2$ and the arithmetic-geometric mean inequality. We use the same tangent at both ends. Two bare diagonal terms keep their signs.

## 2. Saving on five words at boundary 00

Let $g=g_0$. Use $X,Y,Z$ for Bob letters $17,18,19$ and $A,B,C$ for Bob letters $49,50,51$. Thus the two triples act on the same wire at questions 01 and 11. Write $[W]=\operatorname{Re}\langle g,Wg\rangle$. All pairings here include the common averaging. This can be implemented by taking a direct sum with the averaging weights, or by averaging linear inequalities on the Gram entries. Rotational symmetry gives $[YB]=[ZC]=r$.

Reserve the following signed coefficients in units of $10^{-12}$. The right column gives the representative encoded by the earlier verifier. Axis permutations in the first row merely rename the axes. No reversal or change of player is needed in this table.

| Product | Reserved | Representative on Bob |
|---|---:|---|
| $ZBX$ | 8470 | 17 50 19 |
| $AYC$ | 3360 | 49 18 51 |
| $XBYA$ | 1137 | 17 50 18 49 |
| $ZCYB$ | −1720 | 17 49 18 50 |
| $ZCZC$ | −960 | 17 49 17 49 |

For each reserved coefficient $c$ call $|c|a-c[W]$ its saving. Apply weighted Cauchy–Schwarz on the path
$$
 Zg,\quad BXg,\quad YAg,\quad Cg .
$$
Half the weighted sum of the squared edge lengths, with weights $8470,1137,3360$, is the saving on the three positive coefficients. The reciprocal of the sum of the three reciprocal weights exceeds $771.84$. Thus the first three terms save at least $771.84(a-r)$.

For the two negative terms put $h=CZg$, $k=YBg$, $j=ZCg$. Each has inner product $r$ with $g$ and squared norm $a$. Expand $\|h+k-(18/125)g\|^2\ge0$ and the identical estimate for $j$ in place of $k$. Each of $a+\langle h,k\rangle$ and $a+\langle h,j\rangle$ is at least $4(9/125)r-2(9/125)^2 a$. Their weights sum to 2680. The $r$ terms cancel, leaving a total saving of at least $741a$. See [Words.lean](Words.lean).

## 3. Saving on eight words at boundary 11

Now $g=g_1$ with squared norm $b$. Write $A,C$ for Alice letters $1,4$, and $B,V$ for Bob letters $36,49$. Define $K=C\,D_B(53)$ and $W=BVB$, where $D_B(53)$ denotes the Bob letter encoded by 53. The letter $C$ commutes with 53. Hence $K$ and $W$ are self-adjoint involutions. $A$ commutes with $V,K,W$, and $C$ commutes with $B,V$. Each commutation follows from the distinct wire or matching axis on the referee and the cross-player commutations. The moments $[A]=[B]=0$ follow by conjugating with an anticommuting fixing letter at 01, respectively Bob 18 and Alice 24.

| Product | Reserved | Alice | Bob |
|---|---:|---|---|
| $V$ | 3623 | empty | 49 |
| $AV$ | −3291 | 1 | 49 |
| $K$ | −515 | 4 | 53 |
| $AK$ | 515 | 5 | 53 |
| $W$ | 134 | empty | 36 49 36 |
| $AW$ | −134 | 1 | 36 49 36 |
| $CV$ | 332 | 4 | 49 |
| $CB$ | −332 | 4 | 36 |

For commuting involutions $F,G$, positivity of $(I-F)(I-G)$ gives $[F]+[G]-[FG]\le b$. Changing the sign of $F$ also gives $[G]+[FG]\le b+[F]$. Apply these to get
$$
 [V]-[AV]\le b,\quad [AK]-[K]\le b,\quad [W]-[AW]\le b,
 \quad [V]+[CV]-[CB]\le2b .
$$
For the last inequality add $[V]+[CV]\le b+[C]$ and $[C]-[CB]\le b$. Use weights $3291,515,134,332$ in order. Relative to separate absolute caps this saves $4272b$. See [Joint.lean](Joint.lean).

## 4. Closing the interval

At each endpoint the reserved portion $c$ has the same sign as its available coefficient $f$ and $|c|\le |f|$. Therefore $|f-c|=|f|-|c|$. Subtract the same signed portions at both endpoints, interpolate the remaining affine form, and use the absolute caps only on the remainder. This gives savings of at least $(741a+4272b)/10^{12}$ at the actual value.

Here are the full diagonal entries and absolute class totals **before** the savings, rounded up in units of $10^{-14}$. The rows are evaluated at $4l$ and $4u$.

| Trial | $d_0$ | $d_1$ | $r_{00}$ | $r_{01}$ | $r_{03}$ | $r_{11}$ | $r_{12}$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lower | 459911723165781 | 459911721930097 | 4097379 | 13173078 | 2540384 | 3920491 | 5099827 |
| Upper | 459911723162738 | 459911721930878 | 4089626 | 13145469 | 2524786 | 3920595 | 5095513 |

Divide each entry by $10^{14}$. For either trial $z_i$, after subtracting the savings the coefficients of $a,b$ are
$$
 d_0+r_{00}+(\eta r_{01}+r_{03})/4-741/10^{12},\qquad
 d_1+r_{11}+r_{01}/(4\eta)+r_{12}/2-4272/10^{12}.
$$
Both are strictly below $2z_i$. Since $a+b=1/2$, interpolation gives a strict upper estimate below $z$ at $z$, a contradiction. [Cut.lean](Cut.lean) and [Comparison.lean](Comparison.lean) verify the arithmetic and the transfer from an affine signed comparison. One can represent the limiting Gram pairings by the real vector space of formal words modulo zero norm with the limiting inner product. Left multiplication by any of the indicated involutions is an isometry preserving the null space. Equivalently the saving inequalities hold before taking limits and pass to the limit by linearity.

## Reproduction and limits

Run the following commands with Lean 4.33.1 and Mathlib v4.33.1 from a built Mathlib workspace. Use a trusted checkout of [open-physics at 5ca42f2](https://github.com/nazeeh111/open-physics/tree/5ca42f2d9578ba5b8953d94e6acaee3e95f69c1e/problems/two-copy-cloning).

```sh
lake env bash /path/to/sharpen/replay.sh
python3 -IB /path/to/sharpen/verify.py /path/to/open-physics/problems/two-copy-cloning
```

The [coefficient verifier](verify.py) invokes the upstream short-word check, checks its signed hashes, regenerates both profiles with the two upstream expansions, verifies the 13 signed portions exactly and checks the rounding and margins. It reads trusted Python files from that checkout. It takes the prior large expansion and positivity checks as inputs. For their separate reproduction follow the [upstream instructions](https://github.com/nazeeh111/open-physics/tree/5ca42f2d9578ba5b8953d94e6acaee3e95f69c1e/problems/two-copy-cloning/certificate/short). Lean checks the new part under explicit finite-list assumptions. No floating-point output enters the comparison. OpenAI Codex assisted with proof development, scripts, verification and exposition.
