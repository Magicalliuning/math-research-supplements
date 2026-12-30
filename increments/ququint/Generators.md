# Two generating translations suffice for a narrow phase-sector test

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

Let $\psi$ be normalized on $G=\mathbb F_5^2$. Write $\psi(x)=|\psi(x)|\xi(x)$ with $|\xi(x)|=1$ everywhere. If a coordinate vanishes, its phase may be chosen freely, but the selected phase field must satisfy the tests on **all** edges, including those incident to zero coordinates.

[Generators.lean](Generators.lean) proves the strict bound

$$P(\psi)\ge49/625+1519439/39936000000$$

if the following holds separately for $u=(1,0)$ and $u=(0,1)$. There must exist $v\in G$ and $|\gamma|=1$ such that, for every $x\in G$,

$$\operatorname{Re}\big(\gamma\,\overline{\xi(x+u)}\,\omega^{v\cdot x}\xi(x)\big)\ge
\sqrt{\frac{1+\sqrt{(1+1/\sqrt{2})/2}}{2}}.$$

The constant is $\cos(\pi/16)$. The two modulations and the two rotations may differ. Magnitudes are arbitrary subject to normalization.

The proof uses conjugation to reverse an edge. Two consecutive edges whose unit products have real parts at least $t\ge0$ yield a product with real part at least $2t^2-1$. The extra character introduced by translation is absorbed by the free unit scalar. Every scalar modulo 5 is $0,\pm1$ or $\pm2$. Two doublings therefore reach all shifts at the cosine threshold $1/\sqrt 2$. Multiplication by the actual magnitudes yields the 24 hypotheses in [PhaseArc.md](PhaseArc.md).

This is a sufficient condition for a restricted class in [the original problem](https://arxiv.org/html/2607.07197v1#S4.E59). Run

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Alignment PhaseArc Generators GenCheck
```
