# Removing the even part of the target sum

Liuning Peng with OpenAI Codex, 29 December 2026.

[OddCore.lean](OddCore.lean) proves `PositiveBlocks.long_iff_odd`. The collection of all [Denewade 2.27](https://zenodo.org/records/24852671) instances with c ≤ n is equivalent to the following statement.

For every positive odd c, and every k with 2k < c, a nonincreasing multiplicity vector on 1,…,k of total **weight** divisible by c can be grouped into multisets each of sum c. There is no cardinality constraint in this intermediate statement.

The equivalence concerns the universal assertions. To go from the original statement to the intermediate one, pad with enough zeros to make the first multiplicity large enough, then delete all zeros after partitioning. In the other direction the fixed weight forces exactly m groups. Positivity bounds each length by c, and the original total count gives precisely enough zeros for the prescribed size n.

## Descent and explicit cases

In [Positive.lean](Positive.lean) pad only the unused upper labels by counts of zero. Take singletons of value c. For every v strictly above half of c and below c, take yᵥ copies of the pair v,c−v. On the smaller side the remaining counts yᵢ−y_{c−i} are nonnegative and nonincreasing. These complement operations also appear in @Alex-Bouchet's parent board note #3261366.

For an even c=2s, temporarily set aside **every** copy of s. The remaining positive weight is divisible by s. Apply the smaller target theorem, restore the s singletons as half-sum groups and pair up all resulting groups. Their number is even by the original weight identity. For odd c the complement step already reaches the stated core.

[SmallOdd.lean](SmallOdd.lean) and [Padding.lean](Padding.lean) prove `PositiveBlocks.dyadic_multiple` unconditionally. If the odd part of c belongs to {1,3,5}, it suffices that c ≤ n **or** c+y₁ ≤ 2n. Only the positive counts must be nonincreasing. The second room condition uses the fact that a positive group of sum c and length L contains at least 2L−c ones. The small odd cores have at most two labels and admit direct integer interpolation.

[Chen, Fu, Wang and Zhou, Theorem 1.1](https://doi.org/10.11650/twjm/1500407887) concerns a single layer with prescribed subset sums. @Alex-Bouchet reports a multilevel argument for unrestricted lengths using that theorem on the [parent board](https://lefttosolve.com/p/finance-monotone-count-vector-blocks). The Lean development here imports neither that result nor a proof of general unrestricted partitioning. The odd core for arbitrary c is still required to close this route, and the remaining size-constrained cases need additional arguments.

## Check

Use the same Lean 4.33.1 and Mathlib setup as the [inventory proof](inventory.md).

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Fill Positive Padding SmallOdd OddCore OddCheck; do lean -o "$m.olean" "$m.lean"; done'
```

[Clean author replay and axiom dependencies](odd-verification.txt).
