# Detecting a strict improvement from the two endpoint vectors

Liuning Peng · 29 December 2026

For every fixed finite set of responses and every two endpoint vectors, one can remove the two free mixed vectors from the upper-bound problem by testing an explicit sequence. The unaveraged comparison comes with both an upper bound and a feasible trial. Its gap after $n$ steps is at most the initial gap divided by $T_n(\beta)^2$, where $T_n$ is the Chebyshev polynomial of the first kind. Zero initial gap stays zero.

**Consequence for qubits.** Any score above $w_*+39/10^6$ forces the depth-three trial to have positive excess for the same responses and endpoints. The trial need only beat $w_*$. Ruling out positive depth-three trials in all dimensions would imply $\omega_2\le w_*+39/10^6$. This work does not establish their nonpositivity. Excluding strict improvements of arbitrary size is equivalent to nonpositivity at all integer depths.

## Application to the game

Use the notation and transfer identity in Sections 1, 2 and 4 of Nazeeh Abdul-Hadi's [Rechecking the endpoints in two-copy quantum cloning](https://github.com/nazeeh111/open-physics/blob/600eae0d05c7b6140492302c97634614fe476847/problems/two-copy-cloning/paper/retest.tex#L400-L467). That identity and the reduction from the [game](https://arxiv.org/abs/2608.00930) to accepted vectors are written inputs here. The Lean argument begins with the projection and reflection on their Hilbert space. The iteration uses classical [Chebyshev semi-iteration](https://www.sciencedirect.com/science/article/pii/0377042786901731).

Let $s$ be the largest root of $s^3-2s^2-17s+2=0$, $\beta=s/2$ and $w_*=(4+s)/16$. Thus $2.598<\beta<2.6$. For the endpoint vectors $a,z_3$ at 00 and 11 put $A=\|a\|^2+\|z_3\|^2$. Let $a',z_3'$ be their free coordinates in the standard endpoint insertions. Set
$$
 c=(\beta-1/2)A+\tfrac12\|a'-z_3'\|^2 .
$$
Use $P_1,T$ for the commuting tests at 01, and $U,M$ for those at 10, in wire order. Work on the external sum of the ranges of $T,M,P_1,U$. In this space use
$$
 z=\sqrt{2}(T a,M z_3,P_1 z_3,U a),\qquad
 R(e,f,g,h)=2(T f,M e,P_1 h,U g).
$$
The transfer identities give $\|z\|^2=A$ and make $R$ a self-adjoint reflection. Let $P$ project onto the image of $L(x,y)=(x,y,x,y)/\sqrt2$, with $x,y$ in the two joint mixed acceptance spaces. In particular $P=LL^*$. Put $D=(I-R)/2$. Use real parts of inner products on complex spaces.

Write $N=A+\|x\|^2+\|y\|^2$ and $W=\|a+x+y+z_3\|^2/(4N)$ for $N>0$. The cited identity, extended by homogeneity, is
$$
 8N(W-w_*)=F(L(x,y)),\qquad
 F(l)=4\langle l,z\rangle-(\beta-1)\|l\|^2-2\|Dl\|^2-c.
$$
The same identity is immediate at $A=0$. For any pure input, taking its four accepted components gives $W$ at least the winning probability by Cauchy–Schwarz. In the other direction positive excess gives a better strategy by normalizing the sum of the accepted vectors. Mixed states may be purified. Neither implication requires a finite-dimensional maximizer of the unrestricted value.

## The two bounds

Set $d=\beta-1$. For $Dv=v$ put
$$
 X(v)=\tfrac2d P(z-v),\qquad r(v)=D X(v)-v,\qquad H(v)=d\|X(v)\|^2+2\|v\|^2-c .
$$
For every $Pl=l$ the exact identity is
$$
 H(v)-F(l)=d\|l-X(v)\|^2+2\|Dl-v\|^2.
$$
Consequently
$$
 F(X(v))=H(v)-2\|r(v)\|^2\le\sup_{Pl=l} F(l)
 \le H(v)-\frac{2d}{d+2}\|r(v)\|^2 .
$$
The last term retains a forced part of the loss. [EndpointBounds.lean](EndpointBounds.lean) proves both comparisons directly. The initial choice $v_0=2Dz/(\beta+1/2)$ gives the two squares of the cited endpoint argument. The correction and the subsequent trials use only the endpoints and the projections.

## Explicit recurrence

Use $t_0=1,t_1=\beta,t_{n+2}=2\beta t_{n+1}-t_n$. Define
$$
 S(t,u)=\beta u+d\left(\tfrac2d DP(tz-u)-u\right),
 \qquad u_0=v_0,\quad u_1=S(1,u_0),\quad
 u_{n+2}=2S(t_{n+1},u_{n+1})-u_n .
$$
At depth $n$ take $v_n=u_n/t_n$. The mixed trial is $L^*X(v_n)$. The denominators satisfy $t_n=T_n(\beta)\ge\beta^n$.
For $K=I-2DPD$ one has
$$
 t_n r(v_n)=T_n(K)r(v_0),\qquad
 t_n^2\big(H(v_n)-F(X(v_n))\big)\le 2\|r(v_0)\|^2.
$$
[EndpointIteration.lean](EndpointIteration.lean) and [EndpointWindow.lean](EndpointWindow.lean) verify this using a conserved quadratic form for the recurrence and contractivity of $K$. No inverse operator or spectral discretization is used. [EndpointCriterion.lean](EndpointCriterion.lean) proves that a strict gain is detected at finite depth. This estimates the difference from a feasible trial directly. The upper and lower comparisons need not form nested intervals.

[EndpointRate.lean](EndpointRate.lean) proves $\|r(v_0)\|^2\le 3\|z\|^2/5$ throughout $2.598\le\beta\le2.6$. If $F(X(v_n))\le0$, the excess $W-w_*$ of any original tuple is therefore at most $3/(20t_n^2)$, using $A\le N$. [EndpointGame.lean](EndpointGame.lean) proves the all-depth equivalence and the depth-three implication. The bound on $\beta$ and the physical identifications are external to these Lean statements.

See the [replay instructions](README.md#verification) and [axiom queries](Audit.lean). OpenAI Codex assisted with the mathematics, implementation, verification and exposition.
