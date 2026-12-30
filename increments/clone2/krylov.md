# Eight mixed directions suffice to approximate the value within 10⁻¹¹

Liuning Peng · 29 December 2026

Let $w_*=0.5748151562056304\ldots$ be the attainable cubic score and $\omega_2$ the finite-dimensional supremum in the [two-copy game](https://arxiv.org/abs/2608.00930). Keep **all** finite response choices and **both** arbitrary accepted endpoint vectors. For each choice the two mixed vectors, considered together, can be restricted to a real space of dimension at most $n$ at a cost bounded by
$$
 0\le\omega_2-\omega_n^{\rm trial}\le
 \frac{1}{2(a-1)T_n(a)^2},\qquad a=2.598,
$$
where $T_n$ is the first-kind Chebyshev polynomial. In particular the error is below $1/300000$ at $n=4$ and below $10^{-11}$ at $n=8$.

This is an approximation by a smaller optimization. It does **not** put $\omega_2$ within $10^{-11}$ of $w_*$. The endpoint vectors and the local response matrices can still have arbitrarily large dimension.

## The trial set

Use the [endpoint coordinates](endpoint-note.md#application-to-the-game) and the reflection identity from [Abdul-Hadi, Section 4](https://github.com/nazeeh111/open-physics/blob/600eae0d05c7b6140492302c97634614fe476847/problems/two-copy-cloning/paper/retest.tex#L400-L467). The variables $P,D,z$ are the mixed-space projection, negative spectral projection of the transfer reflection, and endpoint vector in that representation. Write $A=\|z\|^2$, and $j=(A-\|a'-z_3'\|^2)/2$, where the primed vectors are the free endpoint coordinates. Take $A>0$. For $Pl=l$ write
$$
 K=I-2PDP,\qquad h=2Pz,\qquad
 W(l)=\frac18\left(2+\frac{j+2\langle l,h\rangle+\langle l,Kl\rangle}{A+\|l\|^2}\right).
$$
The inner product is real, taking real parts for complex vectors. This is exactly the accepted-vector quotient. Zero endpoint mass gives at most $3/8$ since the mixed transfer is a contraction. The equality of the unrestricted supremum with the supremum of these quotients follows by the two accepted-vector comparisons in the linked note.

For each choice optimize $W(l)$ over
$$
 \mathcal K_n=\operatorname{span}_{\mathbb R}\{h,Kh,\ldots,K^{n-1}h\}.
$$
Include the independent value $w_*$ and take the supremum over the choices to obtain $\omega_n^{\rm trial}$. This definition needs no input guess for the winning probability. The trial sets are nested. In particular, the exact cubic conjecture holds if and only if every trial supremum equals $w_*$.

Equivalently, for coefficients $u_i$ of the displayed vectors, put $m_i=\langle h,K^i h\rangle$. The numerator of the fraction is $j+2\sum_i u_i m_i+\sum_{ij}u_i u_j m_{i+j+1}$ and the denominator is $A+\sum_{ij}u_i u_j m_{i+j}$. Only moments through degree $2n-1$ are used. This lower optimization differs from substituting a scalar majorant for the inverse, whose low-degree obstruction is described in [Endpoint agreement, Section 8](https://github.com/nazeeh111/open-physics/blob/600eae0d05c7b6140492302c97634614fe476847/problems/two-copy-cloning/paper/trines.tex#L1068-L1102).

## Proof

For the comparison, take **any** original $l$ with $W(l)\ge (2+a)/8$ and write $b=8W(l)-2$. The proof uses $b$ to select a member of the trial space. Computing the trial supremum does not require this selection.

Put $t_i=T_i(b)$, $u_0=0$, $u_1=h$ and
$$
 u_{i+2}=2(Ku_{i+1}+t_{i+1}h)-u_i,\qquad v_i=u_i/t_i .
$$
The classical Chebyshev recurrence gives $v_i\in\mathcal K_i$ and
$$
 t_i\big(h-(bI-K)v_i\big)=T_i(K)h.
$$
The right side has norm at most $\|h\|$ by the conserved quadratic form in [EndpointIteration.lean](EndpointIteration.lean). For $F_b(y)=8(A+\|y\|^2)(W(y)-(2+b)/8)$ one has $F_b(l)=0$. Completing a square using $bI-K\succeq (b-1)I$ gives
$$
 (b-1)\big(F_b(l)-F_b(v_n)\big)
 \le \|h-(bI-K)v_n\|^2 .
$$
It follows that
$$
 8(b-1)t_n^2(A+\|v_n\|^2)(W(l)-W(v_n))\le\|h\|^2\le4A .
$$
Since $T_n(b)\ge T_n(a)>0$, this proves the estimate pointwise. Passing to arbitrary unions of finite instances preserves it. Values below $(2+a)/8$ are already covered by the cubic strategy.

## Formal scope

[Krylov.lean](Krylov.lean) proves the dimension bound, membership, and residual polynomial identity. [Ritz.lean](Ritz.lean) proves the weighted gap. [Envelope.lean](Envelope.lean) supplies monotonicity of the Chebyshev denominator and the two numerical bounds. [UniformFamily.lean](UniformFamily.lean) proves the estimate on a family of spaces with varying dimensions and the depth-eight corollary. Its hypotheses are positivity of the endpoint mass, boundedness above of the full score set, and a baseline at least $(2+a)/8$. For the game these hold by the restriction $A>0$, Cauchy–Schwarz, and the attained cubic value.

The physical translation, the explicit moment formula, and the use of the known baseline are written arguments. Lean starts with the projected quotient. No polynomial truncation is asserted to determine the exact value at a fixed depth. OpenAI Codex assisted with derivation, Lean verification and writing. See the [replay instructions](README.md#verification).
