# Reusing the integer factors for different magnitudes

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

[Reweight.lean](Reweight.lean) gives a phase-independent lower bound for **arbitrary new weights** on the [17-site support](Seventeen.md), allowing any of those weights to vanish. Let $m^*$ be the reference magnitudes. For a normalized state supported there, set $t_i=|\psi_i|/m_i^*$ on those sites and zero elsewhere. Use the original row-major order from 0 through 24.

For a pair of sorted lists $(P,N)$ carrying a collected integer coefficient $c$, give it weight

$$\left(\prod_{i\in P} t_i\right)\left(\prod_{j\in N}t_j\right)
\begin{cases}c,&P=N,\\-|c|,&P\ne N.\end{cases}$$

Keep all repetitions. Sum these weights over the same collected keys as in [the certificate](SOSCost.lean), and divide by $10^6\cdot291^4$. The resulting value, `QuquintSOS.lowerEnergy`, is a lower bound for $E$ for **every** phase assignment. Add the exact axis contribution from the new magnitudes to obtain the bound for $P$.

The proof allows non-unit arguments in the polynomial comparison. Their absolute values multiply over each list. A matching pair gives a nonnegative monomial equal to its own magnitude. For the other terms the real part is bounded by the magnitude. The more general `anyWeights` applies to any list of integer-factor blocks, independent of the ququint instance.

The resulting lower bound may be weak or negative. It is a sufficient test when the axis plus this bound reaches $49/625$. Positivity has been certified for the [free-origin family](OriginFamily.md), not for every possible choice of weights.

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal HalfPlane RowFormula Alignment CoarseData Coarse SOSWords SOSGram SOSData SOSCost SOSGrid SOSCoverage SOSOrbit SOSBound Seventeen Reweight ReweightCheck
```
