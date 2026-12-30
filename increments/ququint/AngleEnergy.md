# The obstruction class and the exact angular energy problem

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

## What the period measures

Use the notation of [the integration theorem](Integration.md). For a symmetric third-increment table obeying the increment law, write $d(S)=P(e,f)-P(f,e)$. The coefficient group $A$ is additive with surjective multiplication by five. [ObstructionClass.lean](ObstructionClass.lean) proves all three statements below.

* $5d(S)=0$.
* Two such tables differ by a genuine third difference exactly when they have the same defect.
* Each element killed by five occurs. More explicitly, there is a unique such element $a$ for which subtracting the explicit carry table multiplied by $a$ leaves a genuine third difference.

For angles the defect therefore lies among the five multiples of $2\pi/5$ modulo $2\pi$. The first property comes from summing the square discrepancy of the two lifted edge fields over the 25 vertices. The last property uses the carry table in [PeriodExample.lean](PeriodExample.lean).

## Direct link to the original state space

Take $m(x)\ge0$, $\sum m(x)^2=1$, in the [joint magnitude window](Window.md). For the rectangle with side shifts $u,w$, put $a_x=m(x+w+u)m(x+w)m(x+u)m(x)$. Define

$$\mathcal E_m(T)=\sum_{u,w\ne0}\sum_{x,y} a_x a_y\cos(T(x;u,w,y-x)).$$

[AngleEnergy.lean](AngleEnergy.lean) proves that the [original universal purity bound](https://arxiv.org/html/2607.07197v1#S4.E59) is equivalent to

$$\mathcal E_m(T)\ge D(m)-V(m)$$

for every such magnitude array and **every symmetric angle table satisfying the increment law and the single zero-defect condition**. Here $D,V$ are from [R2](https://github.com/lefttosolve2/open-math-agents/pull/388015). The Lean cost uses the real part of the unit complex scalar for the indicated angle.

The proof pairs the two translated rectangle phases, integrates the angle field in the forward direction, and factors a hypothetical minimum in the reverse direction. At a zero site an arbitrary angle may be assigned. When support is sparse the theorem quantifies over complete angle tables. It makes no claim that the three tests applied just to a partially observed table suffice for extension.

This identifies the phase constraints missing from an unrestricted cosine minimization. It does not prove the stated lower bound. The [PSD relaxation](Relaxation.md) uses substantially less information than an actual angle table.

## Replay

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal Alignment PhaseArc PhaseBudget PhaseRecovery Transfer PhaseThreshold IntegrateGrid TripleField Integration PeriodExample GridCheck ObstructionClass MaskTest Randomize Ambiguity MeanEnergy AngleEnergy IntegrationCheck
```
