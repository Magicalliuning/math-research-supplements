# The remaining angular inequality on just one origin table

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[OriginTriple.lean](OriginTriple.lean) proves `QuquintIntegrate.origin_iff`. The [original universal purity bound](https://arxiv.org/html/2607.07197v1#S4.E59) is equivalent to the inequality below. The inequality remains open.

## Variables

Take normalized nonnegative magnitudes $m$ on $G=\mathbb F_5^2$ in the [joint window](Window.md). Let $e=(1,0)$ and $f=(0,1)$. Use one fully symmetric table $B(u,v,w)$ of angles modulo $2\pi$. Require

$$B(u,v,0)=0,\qquad B(u,v,w)+B(u,v+w,t)=B(u,w,t)+B(u,v,w+t),$$

and the one period equality

$$\sum_{j=0}^4 B(e,f,jf)=\sum_{j=0}^4 B(f,e,je).$$

Theorem `base_iff` proves that these conditions characterize the possible third differences at the origin. This includes the necessity of the period condition. The [explicit carry example](PeriodExample.lean) separates that condition from the others.

## Target

Put $a_{u,w}(x)=m(x+w+u)m(x+w)m(x+u)m(x)$. For **every** allowed $m$ and $B$, prove

$$\sum_{u,w\ne0}\left|\sum_x a_{u,w}(x)\exp(iB(u,w,x))\right|^2\ge D(m)-V(m).$$

The term on the right uses the exact definitions of [R2.H2](https://github.com/lefttosolve2/open-math-agents/pull/388015) evaluated on the positive magnitudes. One can recover all shifted third differences by

$$S(x;u,v,w)=B(u,v,x+w)-B(u,v,x).$$

The cocycle equation gives the missing symmetry of this expanded table. Conversely the increment law forces this expansion from $B=S(0;\cdot,\cdot,\cdot)$. The squared complex sums recover the [angular cost](AngleEnergy.md) exactly. Neither small angles nor full support are assumed.

The result enforces phase consistency across blocks. Merely allowing independent positive semidefinite blocks with shared real monomials gives the [nonphysical obstruction](Relaxation.md).

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Alignment PhaseArc PhaseBudget PhaseRecovery Transfer PhaseThreshold IntegrateGrid TripleField Integration PeriodExample GridCheck ObstructionClass MaskTest Randomize Ambiguity MeanEnergy AngleEnergy IntegrationCheck OriginTriple OriginTripleCheck
```
