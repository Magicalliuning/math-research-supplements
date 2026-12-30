# The threshold can be certified without determining the energy

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 29 December 2026.

For the [same-data example](Coarse.md), the power at $u=(0,1)$ and $v=0$ equals $(179/291)^2$ for both states. [Scalar.lean](Scalar.lean) proves that **any** normalized complex state sharing just this scalar satisfies

$$V+E\ge D+1/15625.$$

The other measurements may change freely. Indeed any nonzero shift and any modulation with power at least $6/25$ contribute at least $1/25$ to the [centered power sum](HalfPlane.md) over nonzero shifts. The target requires only $24/625$ in total when the zero-shift remainder is discarded.

This is an elementary application of the total-energy identity to the separating example. The exact value of $E$ differs even with both full axial families recorded. A single scalar still suffices for the inequality for these data. There is no minimality claim for lower-bound certificates.

```sh
bash replay.sh Energy Shear Bridge ParentData Global Deficit Rows Frame Minimum Variation Extremal HalfPlane RowFormula Alignment CoarseData Coarse Scalar ScalarCheck
```
