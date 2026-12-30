# Stability along the whole variable-origin family

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

Let $m$ be **any** normalized magnitude array of the [free-origin family](OriginFamily.md). The relative size of the origin is unrestricted, including zero and the single-site endpoint. [FamilyBall.lean](FamilyBall.lean) proves that every unit complex state $z$ satisfying

$$\sum_x(m(x)-|z(x)|)^2\le 10^{-10}$$

obeys $P(z)>49/625+9/10^7$, with completely arbitrary phases. Zero sites of $m$ need not remain zero in $z$.

The underlying theorem `QuquintStability.transfer_magnitudes` accepts any certified lower bound $a$ on all complex vectors of magnitudes $m$. If $\delta$ is the Euclidean distance of the two magnitude arrays, then for every real $t>0$,

$$P(z)\ge\frac1{13}+\frac{a-1/13}{1+t}-\frac{16\delta^2}{t}.$$

The proof aligns phases pointwise before using the [centered transfer estimate](Neighbourhood.md). Here $t=1/1000$ and $a=49/625+1/250000$. The stronger fixed-array neighbourhood of radius $1/7000$ still applies at the [original magnitudes](Seventeen.md).

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal HalfPlane RowFormula Alignment CoarseData Coarse SOSWords SOSGram SOSData SOSCost SOSGrid SOSCoverage SOSOrbit SOSBound Seventeen FreeOrigin OriginAudit OriginAxis OriginFamily Stability FamilyBall FamilyBallCheck
```
