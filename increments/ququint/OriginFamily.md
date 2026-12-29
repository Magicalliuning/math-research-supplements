# A free complex origin and sixteen independent phases

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[OriginFamily.lean](OriginFamily.lean) proves the following strict bound on a continuous family in the [two-ququint problem](https://arxiv.org/html/2607.07197v1#S4.E59). Let $z$ be normalized and let the magnitudes at **every site except the origin** be a common nonnegative multiple of the corresponding entries below. All phases, including the origin phase, are arbitrary.

$$
\begin{pmatrix}
 *&0&0&0&0\\
 0&2&6&5&4\\
 0&5&5&3&4\\
 0&4&2&5&4\\
 0&3&3&2&6
\end{pmatrix}
\qquad\Longrightarrow\qquad P(z)>49/625+1/250000.
$$

No constraint couples the magnitude at the star to the other entries apart from normalization. This covers a zero origin (16 sites), every positive finite ratio (17 sites), and the state supported only at the origin. It keeps the ratios on the inner four-by-four array fixed. The unrestricted claim remains open.

## Keeping a variable in the certificate

Reuse the 51 integer blocks of [Seventeen.md](Seventeen.md) and take the raw origin amplitude to have modulus $4t$ with $t\ge0$. The squared norm is $275+16t^2$. The 16 other magnitudes are the integers above. In the phase monomial calculation, a key that contains the origin $j$ times now has modulus $t^j$. A matching positive/negative key still gives a positive real monomial of that modulus. [FreeOrigin.lean](FreeOrigin.lean) proves this weighted rule and [OriginAudit.lean](OriginAudit.lean) checks that every collected key has degree at most two in this variable.

The scaled off-axis energy, before vector normalization, is bounded below by

$$\frac{10808269022398-26863002t-354889587224t^2}{10^6}.$$

[OriginAxis.lean](OriginAxis.lean) gives the exact axis part

$$(6407+256t^4)^2 + 2(201630966+46905280t^2+5301760t^4).$$

Adding these expressions gives more than $(49/625+1/250000)(275+16t^2)^4$ identically. The scalar proof uses squares in $t$ and in $y=t^2-19/15$. [OriginFamily.lean](OriginFamily.lean) connects these raw coefficients to the actual complex vectors, handles the point mass separately and imposes no reality condition on the state.

## Clean replay

With Lean 4.33.1 and matching Mathlib use

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal HalfPlane RowFormula Alignment CoarseData Coarse SOSWords SOSGram SOSData SOSCost SOSGrid SOSCoverage SOSOrbit SOSBound Seventeen FreeOrigin OriginAudit OriginAxis OriginFamily OriginCheck
```

The [original probe](Coarse.md) was motivated by the comparison of examples with identical coarse data. The present uniform statement uses the actual [R2.H1](https://github.com/lefttosolve2/open-math-agents/pull/388642) identity and integer Gram bounds. No arithmetic-cohomology implication or sampled phase assumption is used.
