# All-degree normal forms, Vieta-Helly-Sion minimax, and finite-mixture obstructions

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782) · 29 December 2026

For the [unrestricted two-copy quantum cloning game](https://arxiv.org/abs/2608.00930) at the cubic benchmark $s>5$ with $s^3-2s^2-17s+2=0$ (corresponding to $\omega_2=(4+s)/16=\tau/16$), we characterize all cycle-tight polynomial interval majorants of **every** fixed degree $k=n+2$ ($n\ge0$) and prove an all-degree Helly-Sion reduction cutting the mixture count in half.

Let $l=s-2$, $r=s+2$, $m=\lfloor n/2\rfloor$, and $t=s-x\in[l,r]$ for spectral points $x\in[-2,2]$.

## Main results

1. **All-degree canonical normal form (`Factor.lean`, `Shape.lean`, `Contact.lean`, `Cycle.lean`, `Reduction.lean`).**
   Every polynomial $p$ of degree at most $n+2$ with $p(t)\ge 1/t$ on $[l,r]$ and passing the three-cycle inequality
   $$
   1+\frac{32}{3}p(s-2)+\frac{16}{3}p(s+1)\le s
   $$
   is dominated pointwise on $[l,r]$ by a canonical majorant
   $$
   q(t)=\frac{1+(t/l-1)(1-t/(s+1))^2\,f(t)}{t},
   \qquad
   f(t)=(1-t/r)^{n\bmod 2}\prod_{i=1}^{m}\left(1-\frac{t}{c_i}\right)^2,
   $$
   with all $c_i\in[l,r]$ (`Clone2.Normal.cycle`, `Clone2.Normal.converse_pass`, `Clone2.Normal.shape_iff_params`). Multiplying $f(t)$ by $(1-t/r)$ yields a monotone degree refinement from degree $n+2$ to $n+3$ (`Clone2.Normal.degree_step`).

   On any family $S$ of nonnegative finite spectral laws on $[-2,2]$ forcing the three-cycle inequality, a common degree-$(n+2)$ interval majorant exists if and only if a single parameter vector $c\in[l,r]^m$ works for all of $S$ (`Clone2.Normal.exists_common_iff_params`), and by cube compactness this holds if and only if one works for every finite subset of $S$ (`Clone2.Normal.compact_common_of_finite`).

2. **Vieta-box relaxation, Helly-Sion minimax, and $\lfloor n/2\rfloor+1$ reduction (`Minimax.lean`).**
   Expand $\prod_{i=1}^m(1-t/c_i)=1+\sum_{j=1}^m a_j t^j$. By induction via Pascal's identity (`Clone2.Normal.vieta_of_roots`), every root vector $c\in[l,r]^m$ maps into the compact convex Vieta box
   $$
   B_m=\left\{a\in\mathbb R^m:\ \binom{m}{j}r^{-j}\le (-1)^j a_j\le \binom{m}{j}l^{-j}\ \ (1\le j\le m)\right\}.
   $$
   Crucially, dropping the real-rootedness constraint yields a **convex** family of valid degree-$(n+2)$ majorants
   $$
   q_a(t)=\frac{1+(t/l-1)(1-t/(s+1))^2(1-t/r)^{n\bmod 2}\bigl(1+\sum_{j=1}^m a_j t^j\bigr)^2}{t},
   $$
   since the leading coefficient of the squared polynomial factor is nonnegative on $[l,r]$ (`Clone2.Normal.realize_polyEval`, `Clone2.Normal.price_convexOn`). Applying compact Helly's theorem in dimension $m$ and Sion's minimax theorem (`Clone2.Normal.helly_sion_common`), together with a compactness exclusion lemma near the cycle law $z_{\mathrm{cyc}}=(\frac{32}{3}\delta_2+\frac{16}{3}\delta_{-1},\,s-1)$ (`Clone2.Normal.no_poly_near_cycle`), establishes the equivalence (`Clone2.Normal.all_degree_equivalence`, `Clone2.Normal.finite_mixture_obstruction`) for any convex family $S$ containing $z_{\mathrm{cyc}}$:

   - a single common polynomial majorant of degree $\le n+2$ on $[-2,2]$ for all of $S$;
   - a single canonical parameter vector $c\in[l,r]^m$ for all of $S$;
   - a single Vieta vector $a\in B_m$ for all of $S$;
   - an instance-dependent polynomial majorant of degree $\le n+2$ on $[-2,2]$ for each $z\in S$;
   - a common cycle-passing majorant of degree $\le n+2$ on every subset $V\subseteq S$ with $|V|\le m+1$.

   If no common degree-$(n+2)$ majorant exists, there is a convex mixture of at most $m+2$ elements of $S$ (at most $m+1$ instances plus $z_{\mathrm{cyc}}$) admitting **no** interval majorant of degree $\le n+2$. This generalizes the two-parameter sixth-degree minimax theorem (`../minimax`) to all degrees $n\ge0$, removing the discriminant condition and halving the Helly bound from $n+3$ to $\lfloor n/2\rfloor+1$ (degrees $2,3\mapsto1$; $4,5\mapsto2$; $6,7\mapsto3$; $8,9\mapsto4$).

3. **Full unification with occupied-point duality (`Bridge.lean`).**
   Using Lagrange interpolation at $k+1$ equispaced nodes in $[-2,2]$, `Clone2.Normal.all_degree_with_duality` combines `normal/Minimax.lean` with `duality/Phase.lean`. When the convex family $S$ contains $z_{\mathrm{cyc}}$ and all phase flags $(\mu_x,s)$ for $x\in[-2,2]$, all conditions above are also equivalent to:

   - per-instance degree-$(n+2)$ majorants imposed **only** on occupied spectral points ($\operatorname{supp}\mu$);
   - matching degree-$(n+2)$ quadrature: $\int(s-x)^{-1}\,d\nu\le b$ for every $(\mu,b)\in S$ and every finite nonnegative $\nu$ on $[-2,2]$ with the same moments of orders $0$ through $n+2$ as $\mu$.

## Scope and verification

The physical endpoint Schur reduction, direct-sum convexity of physical spectral pairs, finite-dimensional spectral theorem, and identification of the cycle and phase-flag moment laws remain written inputs (see `../README.md`, `../quartic.md`, and `../duality/README.md`). No claim is made about whether a common majorant exists at the cubic threshold for $k\ge4$, and the unrestricted exact value of $\omega_2$ remains open.

Run from a built Mathlib v4.33.1 workspace:

```sh
lake env bash /absolute/path/to/normal/replay.sh
lake env bash /absolute/path/to/normal/bridge-replay.sh
```

`replay.sh` builds `Factor`, `Shape`, `Contact`, `Cycle`, `Reduction`, `Minimax`, and `Audit` standalone. `bridge-replay.sh` additionally builds `duality/{Laws,Cone,Separate,Phase}`, `normal/Bridge`, and `normal/BridgeAudit`. All checked theorems depend only on `[propext, Classical.choice, Quot.sound]`.
