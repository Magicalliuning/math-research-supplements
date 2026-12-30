# A sufficient inequality on three projective directions

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

Let $r(u,v)=|\langle W_{u,v}\rangle|^2$ for a unit vector on $G=\mathbb F_5^2$. Let $A$ be the twelve nonzero shifts $(x,y)$ satisfying $xy(x-y)=0$. Put

$$H(\psi)=\sum_{u\in A,\ v\in G}(r(u,v)-1/25)^2,
\qquad Z(\psi)=\sum_{v\ne0}(r(0,v)-1/25)^2.$$

**Open sufficient target.** For every normalized state in the [joint window](Window.md), prove $H(\psi)\ge12/625$. This uses only 300 Weyl powers in the conclusion. The centering $1/25$ differs from the $1/26$ used to select the window.

[HalfPlane.lean](HalfPlane.lean) proves the exact decomposition, with $T(x,y)=(x+y,2x-y)$,

$$Z(\psi)+H(\psi)+H(\psi\circ T)=25(P(\psi)-49/625)+24/625.$$

Indeed $T$ interchanges $A$ with its complement among the nonzero shifts. The simultaneous change on frequencies is $T^{-\mathsf T}$. The window is preserved. Applying the proposed estimate to both charts would give $P\ge49/625+Z/25$ inside the window. The minimum-axis selection then gives the original [universal conjecture](https://arxiv.org/html/2607.07197v1#S4.E59). This proof establishes sufficiency only. A failure of the proposed estimate need not refute the conjecture.

The [Parseval step](https://github.com/lefttosolve2/open-math-agents/pull/388642) and [R2](https://github.com/lefttosolve2/open-math-agents/pull/388015) are replayed with explicit credit in ParentData.lean. See Minimum.lean for the selection. Run

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal HalfPlane HalfCheck
```
