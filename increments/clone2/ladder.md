# Polynomial upper tests with matching feasible lower trials

Liuning Peng · 29 December 2026

This gives an all-dimension test for the cubic benchmark. A positive lower comparison at any finite stage gives a strict improvement. A nonpositive upper comparison is sufficient at each instance. The exact upper bound for the game is equivalent to nonpositivity of the lower comparisons at all stages and all instances. The sign on the unrestricted family is open.

There is also a finite result. **One step, to degree six, removes the fourth-degree parameter obstruction on the tested data.** This holds simultaneously for all starting parameters in the reduced interval, the full singlet partial-swap curve of the earlier test, the cycle, the rational gate witness and all their finite flag mixtures. This statement concerns the specified endpoint directions.

## Exact identities

Use $s$, $E,V,M$, $e_0$, $h=Vv$, $D=(s-2)(s+1)^2$, $L(x)=(2-x)(x+1)^2$ from the [fourth-degree comparison](quartic.md). The physical input is the [endpoint Schur reduction](https://github.com/nazeeh111/open-physics/blob/600eae0d05c7b6140492302c97634614fe476847/problems/two-copy-cloning/paper/trines.tex#L1073-L1106), with $\|v\|=1$. The spectral weights are the squared projections of this same $h$ onto the eigenspaces of the same $M$. The construction never samples the overlaps independently.

Start with any real parameter $r$ and put $r_0(x)=r$. Define
$$
 R_n(x)=1-(s-x)r_n(x),\quad
 r_{n+1}(x)=r_n(x)+R_n(x)/s,\qquad
 R_n(x)=(x/s)^n R_0(x).
$$
Use the polynomials
$$
 \begin{aligned}
 U_n(x)&=s^2-3+sx+x^2+L(x)\big((s-x)r_n(x)^2-2r_n(x)\big),\\
 f_n(x)&=\frac{s+x-1+(x-2)(x+1)r_n(x)}{(s-2)(s+1)},\\
 B_n(x)&=D\big(2f_n(x)-(s-x)f_n(x)^2\big).
 \end{aligned}
$$
Their degrees are at most $2n+4,n+2,2n+5$, respectively. At $n=0$ the upper polynomial is the previous quartic numerator. Direct expansion yields
$$
 (s-x)U_n(x)-D=(2-x)\big((x+1)R_n(x)\big)^2,\qquad
 D-(s-x)B_n(x)=D\big(1-(s-x)f_n(x)\big)^2 .
$$
Thus $B_n(x)\le D/(s-x)\le U_n(x)$ for $-2\le x\le2$. These are polynomial certificates with a square and the interval factor $2-x$. At the matrix level $2I-M$ is positive and commutes with the polynomial factors. For rational seeds $r$, the coefficients can be kept in the cubic field and positive denominators cleared.

For a polynomial $p$ form $C(p)=D(e_0-s)+\langle h,p(M)h\rangle$. In the full Gram comparison with endpoint $v$ and mixed choice $f_n(M)h$, the unnormalized excess multiplied by $D$ is exactly $C(B_n)$. Consequently a strict positive lower test gives a legal improving strategy via the normalized sum of the four inserted vectors. The width has the exact form
$$
 U_n(x)-B_n(x) = \frac{L(x)}{s-2}(x/s)^{2n} R_0(x)^2 .
$$
In particular $C(U_n)-C(B_n)$ is at most $(2/s)^{2n}$ times the initial width, independently of dimension. For each fixed instance, if its exact excess is positive some finite lower test detects it. There is no need to interchange a dimension supremum and a limit. [Ladder.lean](Ladder.lean) proves the identities and all-depth equivalence on finite spectral data.

## A uniform correction of the discarded interval

Take $5.197\le s\le5.198$ with $s^3-2s^2-17s+2=0$. For every $0\le r\le1/(s-2)$ the first updated residual satisfies $R_1(x)^2\le1/4$ on the spectral interval. Therefore for **any** reference parameter $v_0$,
$$
 4U_1(x;r)\le U_0(x;0)+3U_0(x;v_0).
$$
The upper polynomials decrease at all subsequent steps. In the notation of the [quartic test](quartic.md), a sufficient condition covering the entire starting interval and every $n\ge1$ is
$$
 B+3C(1/4)\le0 ,
$$
where in this last formula $B$ is the old Hermite excess and $C(1/4)$ is the old parameterized excess. This condition is stronger than just requiring the successful quartic at $1/4$. It is useful for comparing many other parameters at once.

[Lifting.lean](Lifting.lean) and [Reserve.lean](Reserve.lean) prove the comparison. The left side is zero on the cycle, at most $-7/10$ on the singlet curve, and at most $-1/25$ on the [rational gate witness](gate-witness.md). The latter fails at every $r\ge0.29803$ at level zero. The three estimates pass to finite convex mixtures since the excess is affine in the moment data. Thus this witness rules out some degree-four choices but no degree-six choice in the displayed construction. The [finite-moment counterexamples](finite-moments.md) still apply to exact recovery of a payoff at any fixed degree.

Lean begins from the stated real spectral data. The finite-dimensional spectral theorem, physical insertion model, and interpretation of a positive lower test as an improving strategy are written arguments. No global numerical improvement is claimed. OpenAI Codex assisted with derivation, checks, Lean and exposition. [Replay instructions](README.md#verification).
