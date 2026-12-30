# A one-direction parametrization of the open inequality

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[CycleBound.lean](CycleBound.lean) proves that the [original two-ququint conjecture](https://arxiv.org/html/2607.07197v1#S4.E59) is equivalent to `QuquintCycle.OrbitBound`. The bound itself is open.

## What the reduction keeps

Take a nonzero direction $u$, choose $i$ with $u_i\ne0$, and let $q$ be a nonvanishing complex vector on $G=\mathbb F_5^2$. Write $q_j=q(x+ju)$ inside the next three formulas.

$$p(x)=\frac{|q_0q_2q_4|}{|q_1q_3|},\qquad b(x)=q_0/p(x+u),\qquad r(x)=\frac{\overline{q_2q_4}}{q_3}.$$

The data conditions are $\sum p=1$ and $\prod_{j=0}^4 b(x+ju)=1$ for every cycle. The only other input is one value $a(x)$ on each of the five sites $x_i=0$ with $|a(x)|^2=p(x)$. Its phase is arbitrary. Values of the input function away from the section have no effect. Extend by $z(x)=b(x)z(x+u)$ around each cycle.

[Cycle.lean](Cycle.lean) proves both directions. For a full-support state take $q(x)=\overline{z(x+u)}z(x)$. Then $p=|z|^2$ and $r(x)=\overline{z(x+2u)}z(x)$. Conversely the construction from data and anchors gives a normalized full-support state with exactly the specified $q$. The doubled relation after clearing its denominator holds even at zero entries.

## The remaining energy

Let $L=\{u,-u,2u,-2u\}$ and $J=G\setminus(L\cup\{0\})$. For $f=q,r$ use
$A_f(w)=\sum_x f(x+w)\overline{f(x)}$ and
$T_f=\sum_{w\ne0}|A_f(w)|^2+\sum_{w\in J}|A_f(w)|^2$.
Put $C(w)=\sum_x p(x+w)p(x)$ and $c=C(0)$. The part fixed by $q$ is

$$B=c^2+2\sum_{w\ne0}C(w)^2+2(T_q+T_r).$$

[Strip.lean](Strip.lean) derives the exact formula $P=B+\sum_{v,w\in J}|G_z(v,w)|^2$ from [R2.H1](https://github.com/lefttosolve2/open-math-agents/pull/388642). Here $G_z$ is the four-point correlation of [R2](https://github.com/lefttosolve2/open-math-agents/pull/388015). This accounts for 176 of the 576 off-axis terms without optimizing any of the five phases. The remaining 400 terms must contribute at least $49/625-B$.

The following filters all depend on $q$ alone. Retain only $B<49/625$ and the [joint window](Window.md). Define

$$R_0=(c-49/625)^2+2\sum_{w\ne0}(C(w)-24/625)^2,\quad m(f)=\sum_x |f(x)|^2-\sum_{w\ne0}|A_f(w)|.$$

It suffices to treat $m(q)>625 R_0/48$ and $m(q)+m(r)>625 R_0/24$. These follow for a suitable direction of any full-support strict violation by the [two-row argument](Rows.md). For each retained $q$, the conclusion must hold for **every** allowed choice of the five anchor phases. This is a parametrization with a separate phase problem, not a reduction to five free real parameters overall.

## Zero coordinates and replay

[Density.lean](Density.lean) first selects a strict violation in the open window by [the minimum argument](Minimum.lean), if any violation exists. Filling only the zero sites by a small real number and renormalizing preserves the two strict inequalities by continuity. Direction selection happens afterwards. The perturbed vector need not retain the minimum or the graph comparisons. No inversion is applied to a zero site.

The row-phase viewpoint is related to [discussion #2815699](https://lefttosolve.com/api/desk/board?problem=two-ququint-maximal-stabilizer-entropy&since=2815698). This proof uses the selected multiplicative difference to recover both the weights and the doubled products and keeps the phase-dependent terms exactly.

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Density Cycle Strip CycleBound CycleCheck
```
