# An all-phase neighbourhood allowing full support

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

Let $m$ be the [seventeen-site amplitude array](Seventeen.md), including its factor $1/\sqrt{291}$. For every unit complex vector $z$ in 25 dimensions, [Neighbourhood.lean](Neighbourhood.lean) proves

$$\sum_x(|z(x)|-m(x))^2\le1/7000^2
\quad\Longrightarrow\quad P(z)>49/625+1/10^6.$$

This is a closed ball in magnitude coordinates. The phases are unrestricted. Sites that initially vanish may acquire nonzero amplitudes.

## Transfer argument

[Stability.lean](Stability.lean) proves for any unit states $a,b$ and real $t>0$ that

$$t\,(P(a)-1/13)\le(t+1)\big[t\,(P(b)-1/13)+16\|a-b\|_2^2\big].$$

Cauchy–Schwarz bounds the change of each complex Weyl overlap by $2\|a-b\|_2$. For the squared moduli $r_a,r_b$ the squared change is then at most $8\|a-b\|_2^2(r_a+r_b)$. Sum the centered scalar inequality $t(x-1/26)^2\le(t+1)[t(y-1/26)^2+(x-y)^2]$ over the nonidentity labels. The sum of each state's powers over all labels is 25.

Match the phases of $a$ to the tested state $b=z$ and take $|a|=m$. At zero coordinates choose a unit phase freely. Now use $t=3/200$ and the exact [integer certificate](Seventeen.lean) for $a$. The margin above is uniform on this neighbourhood. The [global question](https://arxiv.org/html/2607.07197v1#S4.E59) remains open.

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal HalfPlane RowFormula Alignment CoarseData Coarse SOSWords SOSGram SOSData SOSCost SOSGrid SOSCoverage SOSOrbit SOSBound Seventeen Stability Neighbourhood StabilityCheck
```
