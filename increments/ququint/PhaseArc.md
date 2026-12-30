# A strict purity bound with separately chosen modulations

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[Alignment.lean](Alignment.lean) and [PhaseArc.lean](PhaseArc.lean) prove a restricted version of the [two-ququint conjecture](https://arxiv.org/html/2607.07197v1#S4.E59) with a positive margin. All vectors below are normalized, with arbitrary magnitudes including zero.

## Bound

For $u\ne0$ set $B_u=\sum_x |\psi(x+u)||\psi(x)|$. Write $r(u,v)=|\langle W_{u,v}\rangle|^2$ and $M_f=\sum_{u\ne0}r(u,f(u))$, where $f$ is **any** map on the shifts. Put $B=\sum_{u\ne0}B_u^2$.

If some $f$ satisfies $M_f\ge B/2$, then

$$P\ge 49/625+1519439/39936000000.$$

One sufficient condition is that, separately for every nonzero $u$, there are $v$ and a unit scalar $\gamma$ for which all nonzero numbers
$\gamma\overline{\psi(x+u)}\omega^{v\cdot x}\psi(x)$ have arguments between $-\pi/4$ and $\pi/4$, inclusive. The Lean predicate uses the real-part inequality directly, so zero terms are covered. This includes every state with nonnegative amplitudes. Neither the modulations nor the scalar factors have to fit a single quadratic phase law.

For $c\le137/1625$, it already suffices to have $M_f\ge 3B/8$, giving $P\ge49/625+913/12500000$. The corresponding sector has cosine threshold $\sqrt{3/8}$. In particular, for a hypothetical strict minimum in the [selected window](Window.md) **every** $f$ must satisfy

$$M_f+913/40000+(625/2)V<3B/8.$$

## Uniform inequality and proof

Use $c$ and $V$ from [the parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/388015). Without assuming any phase alignment, for every $f$,

$$P\ge49/625+V+\frac{13}{12}\left(c-\frac{4389}{41600}\right)^2+
\frac{1519439}{39936000000}+\frac{M_f-B/2}{500}.$$

For $L=\sum_x|\psi(x)|$ the pointwise polynomial $s(s-1)^2(s+2)\ge0$ at $s=\sqrt{k}|\psi(x)|$ gives $L^2\ge2k-k^2c$. Since $\sum_{u\ne0}B_u=L^2-1$, expanding squares gives

$$24 B\ge2(k-1)(2k-k^2c-1)-(k-1)^2,\qquad k\ge1.$$

The [row bound](Rows.md) and the 576 scalar squares $(|G(u,w)|-a)^2$ give $2a(M_f-1+c)\le E+576a^2$ for $a>0$. Substitute $(k,a)=(19/2,1/1000)$ into these two estimates and complete the square using the exact relation between $P$ and $E$ from [R2.H1](https://github.com/lefttosolve2/open-math-agents/pull/388642). The smaller window uses $(12,1/625)$.

These statements leave weakly aligned states open. Run

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Alignment PhaseArc ArcCheck
```
