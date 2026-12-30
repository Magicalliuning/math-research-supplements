# A single pair of parameters for the sextic comparison

Liuning Peng · 29 December 2026

At the cubic benchmark, **instance-dependent choices in the [two-parameter sixth-degree family](../sextic) have the same reach as one universal pair**. This holds even when the optimizing parameters are permitted to depend on every entry of every gate, both local dimensions and the endpoint vector. We use the fact that all finite private dimensions and all corresponding endpoint directions are allowed.

In the notation of the linked note put $t=s-x$, where $s$ is the cubic root above five and $x$ is a signed mixed eigenvalue. The parameter is $a+b t$. Write $m=(B,d_0,d_1,d_2,d_3)$ and
$$
 C_m(a,b)=B-2(a d_0+b d_1)+a^2d_1+2ab d_2+b^2d_3 .
$$
The question left open here is whether there is such a pair making $C_m\le0$ on the full physical family. This would suffice to establish the conjectured exact value. Failure would be an obstruction to this family of certificates. It would not by itself improve the game score.

## Compact parameter set

Take $H=d_1d_3-d_2^2$, $S=d_0d_2-d_1^2$. For every instance that passes, one can take
$$
 (a,b)\in X=[0,2/3]\times[-1/9,0].
$$
For $H>0$ the minimizer is $((d_0d_3-d_1d_2)/H,-S/H)$. With $u_i=w_i(2-x_i)(1+x_i)^2$ and $p_{ij}=u_i u_j(t_i-t_j)^2$, the quantities $2S$, $2H$ and $2(d_0d_3-d_1d_2)$ are the sums of $p_{ij}$ times $1$, $t_i t_j$ and $t_i+t_j$, respectively. Since $t_i\ge3$ we have $9S\le H$ and $3(d_0d_3-d_1d_2)\le2H$. At $H=0$ and positive $d_1$ use the constant $d_0/d_1\le1/3$. When the weighted mass vanishes use the origin. See [Box.lean](Box.lean).

## Simultaneous choices

The signatures of the physical family form a convex set. Combine any two strategies by matching private flags, with block diagonal local responses, and put amplitudes $\sqrt p,\sqrt{1-p}$ on their respective unit endpoint vectors. The two flags remain orthogonal in every product of insertion blocks. The resulting endpoint norm is one, all the moments are convex combinations, and so is the full signature. The associated inequality $C_m$ is convex in the two real parameters and linear in the signature.

If no common pair in $X$ works, the closed convex feasible sets in $X$ have empty intersection. By the compact Helly theorem in dimension two, at most three signatures already have this property. Apply [Sion's minimax theorem](https://msp.org/pjm/1958/8-1/pjm-v8-n1-s.pdf#page=175) to the box and the convex hull of these signatures. There is a single mixture for which the minimum over the box is strictly positive. By the compact parameter result this mixture fails even without the box restriction.

Thus testing all physical signatures separately is sufficient to find out whether a common pair exists. Conversely a common pair immediately works separately. The three-signature statement describes a certificate of inconsistency in a search for a common pair; it places no bound on the individual dimensions of the signatures.

[Universal.lean](Universal.lean) proves both assertions for any convex set satisfying the moment inequalities. It uses Mathlib's finite-family minimax and compact Helly results. The physical flag interpretation and the endpoint spectral theorem are written inputs. This argument adapts the general convex mixing idea to the particular scalar family. For a different common-multiplier problem see [Abdul-Hadi on polynomial matrix bounds](https://github.com/nazeeh111/open-physics/blob/5ca42f2d9578ba5b8953d94e6acaee3e95f69c1e/problems/two-copy-cloning/paper/prices.tex). From a built Mathlib v4.33.1 workspace run `lake env bash /absolute/path/to/minimax/replay.sh`. The final module prints the axiom dependencies. OpenAI Codex assisted with mathematics, implementation and writing.
