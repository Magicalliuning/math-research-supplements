# An optimized sixth-degree test and its exact error

Liuning Peng · 29 December 2026

For any finite set of responses and endpoint direction in the [two-copy cloning game](https://arxiv.org/abs/2608.00930), the sixth-degree family below can be optimized by one scalar inequality with singular cases. We compute exactly what the test loses. If it rejects an endpoint that in fact satisfies the desired bound, at least three distinct active spectral points besides the two contacts must occur. The first seven moments after the mass give an additional pair of one-sided tests. We do not establish the unrestricted sign.

## Data

Use the [signed mixed block and endpoint reduction](https://github.com/nazeeh111/open-physics/blob/5ca42f2d9578ba5b8953d94e6acaee3e95f69c1e/problems/two-copy-cloning/paper/trines.tex#L1073-L1106) of Nazeeh Abdul-Hadi. Let $s>2$, in particular the root of $s^3-2s^2-17s+2=0$ above five. Put $D=(s-2)(s+1)^2$. For each unit endpoint vector $v$ put $e=\langle v,Ev\rangle$. Let $x_i\in[-2,2]$ be the eigenvalues of $M$ and $w_i$ the squared projection masses of $Vv$. All these quantities must come from the same instance.

Write $t_i=s-x_i$, $u_i=w_i(2-x_i)(1+x_i)^2$, $d_k=\sum_i u_i t_i^k$ and
$$
 B=D(e-s)+\sum_i w_i(s^2-3+sx_i+x_i^2).
$$
The true scaled excess is
$$
 T=D\left(e+\sum_i\frac{w_i}{s-x_i}-s\right)=B-d_{-1}.
$$
It is positive precisely when that endpoint direction gives a strict excess after optimizing the two mixed components.

## Two free parameters

Replace the scalar parameter of the [quartic comparison](../quartic.md) by $a+b(s-x)$. This gives an interval majorant of degree at most six, retaining the contacts $2,-1$. Its scaled excess and error are
$$
 C(a,b)=B-2(ad_0+bd_1)+a^2 d_1+2ab d_2+b^2 d_3,\qquad
 C(a,b)-T=\sum_i \frac{u_i}{t_i}(1-t_i(a+b t_i))^2.
$$
The family includes all constant choices and all first updates in the [polynomial recurrence](../ladder.md). It is enough to know the spectral moments of $Vv$ through degree six to minimize $C$.

Set $H=d_1d_3-d_2^2$, $S=d_0d_2-d_1^2$ and
$$
 N=H B-(d_0^2 d_3-2d_0d_1d_2+d_1^3).
$$
The minimum is as follows.

| Case | Minimum | Condition for passing |
|---|---|---|
| $d_1=0$ | $B=T$ | $B\le0$ |
| $d_1>0$, $H=0$ | $B-d_0^2/d_1=T$ | $d_1B\le d_0^2$ |
| $H>0$ | $N/H$ | $N\le0$ |

For $H>0$ take $a=(d_0d_3-d_1d_2)/H$, $b=-S/H$. The reduction relative to the best constant is $S^2/(d_1H)$. The proof uses
$$
 d_1(H C(a,b)-N)=H(d_1a+d_2 b-d_0)^2+(Hb+S)^2 .
$$
[Optimize.lean](Optimize.lean) verifies the minimization. [Spectral.lean](Spectral.lean) proves regularity, including the zero-determinant implication, by summing nonnegative pair differences.

## A three-point remainder

For a nonnegative weight vector $z$ write
$$
 J(z)=\sum_{i,j,k} z_i z_j z_k (t_i-t_j)^2(t_j-t_k)^2(t_k-t_i)^2 .
$$
The sum is over ordered triples. The identity in [Discriminant.lean](Discriminant.lean) is
$$
 6(N-HT)=J(u/t).
$$
This is a three-by-three Hankel determinant expansion. With $H>0$, the true comparison is positive exactly when $6N>J(u/t)$. In particular, if at most two distinct $x_i$ have $u_i>0$, the optimized test is exact. The contacts cost no active point. The same conclusion applies to a direct sum of any number of blocks whose active spectra together have at most two distinct points. For example, one may mix the cycle and any number of singlet partial-swap blocks with a common absolute phase cosine, using the [specified endpoint directions](../quartic.md#the-degree-threshold-on-a-continuous-family). Those blocks have mixed spectral support in $\{\pm\sqrt{4-3x^4}\}$ on the occupied direction, while the cycle adds only contacts.

The exact remainder uses inverse weights. To get polynomial tests one order higher, set $l=s-2$, $r=s+2$. Then
$$
 l^3 J(u/t)\le J(u)\le r^3 J(u/t).
$$
Consequently, for $H>0$,
$$
 6r^3N\le J(u)\Longrightarrow T\le0,\qquad
 J(u)<6l^3N\Longrightarrow T>0.
$$
The first is sufficient for the upper bound on the given direction. The second detects a genuine strict violation. The intermediate region is unresolved by these inequalities. The highest power of a single $t_i$ in the Vandermonde square is four. Hence $J(u)$ needs only the original moments through degree seven. [Bracket.lean](Bracket.lean) includes the singular cases and [Application.lean](Application.lean) gives the translation back to the signed spectral comparison.

These calculations use classical moment and least-squares methods. For general background see [Golub and Meurant, Matrices, moments and quadrature](https://gerard-meurant.fr/mmq_1993.pdf). Lean starts with the finite spectral list, with the physical reduction and moment interpretations as written inputs. From a built Mathlib v4.33.1 workspace run `lake env bash /absolute/path/to/sextic/replay.sh`. The output includes the [axiom queries](Audit.lean). OpenAI Codex assisted with discovery, proof development, Lean and writing.
