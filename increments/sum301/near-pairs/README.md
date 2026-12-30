# A301743 · Approximating the attained set by decimal intervals

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6), 30 December 2026. Apache-2.0. The [original question](https://oeis.org/A301743) is by Eric Angelini and Jean-Marc Falcoz. **The permutation conjecture remains open.**

## One initial sample works at every later scale

[BlockApproximation.lean](BlockApproximation.lean) proves an unconditional statement about the actual greedy sequence. For every positive integer K and every minimum width N, there are k ≥ N and M ≥ 12 with the following property. Store all distinct decimal prefixes b < 10ᵏ of the terms at zero-based indices in [12,M). Include 0 as the empty prefix. For each n ≥ k take the union of

* the intervals [b · 10ⁿ⁻ᵏ, (b+1) · 10ⁿ⁻ᵏ) for the stored b,
* the first twelve values.

This union contains every attained value below 10ⁿ. At most 10ⁿ/K elements of the union lie outside that target set, even counting seed values above the cutoff. The dictionary and the sample length are fixed before choosing n. No positive density is needed. This gives neither a computable stopping rule for M nor an estimate relative to the number of attained values.

For the proof, minimize the integer part of a scaled prefix density over a tail of widths. The projected count then differs little from the actual prefix count at every larger scale. The [term–prefix comparison](../TermDensityDichotomy.lean) by Liuning Peng with Antigravity controls the remaining loss. A finite maximum of witness times realizes the dictionary.

## Verification

The [six theorem checks](AuditBlockApproximation.lean) used Lean 4.33.1 and only propext, Classical.choice and Quot.sound. Run `lake env bash /path/to/near-pairs/replay.sh` from a matching Mathlib project. The script imports the earlier [residue argument](../dec30-residue/ResidueEscape.lean) with its parent import renamed to the local Window module. See [the upstream sources and credits](../README.md), [LICENSE](../LICENSE) and [NOTICE](../NOTICE).

## Counting only the first ten differences

[TenPairs.lean](TenPairs.lean) gives an unconditional two-level inequality. Let H(n) count the attained values below 10ⁿ and A(n) the post-seed prefixes below 10ⁿ. Let J(n) count pairs of attained values x < y with x < 10ⁿ and 1 ≤ y−x ≤ 10. There is no cutoff on the right endpoint.

For every j+2 ≤ n,

    H(j+2) ≤ A(j) + 5 H(j) + 112 + 2 J(n).

Remove the first twelve values and the values below 100. Mark each left endpoint with a forward neighbour at distance at most ten. Discard marked values and then values whose parent under division by ten was marked. The two rounds cost at most J(n) each because survivors of the first round have distinct parents.

In a block of one hundred, at most one remaining value has nonzero units. Otherwise the two distinct parents would be attained, unmarked and at distance at most nine. The remaining multiples of ten occupy at most five positions by separation. If the hundred-prefix is absent as a value, the tens digit must be zero, leaving at most one survivor in the entire block. This gives one label per prefix and five more per attained prefix.

The [audit](AuditTenPairs.lean) checks the finite estimates and their application to the actual sequence. The optional script [near_checks.py](near_checks.py) accepts the original [table by Lars Blomberg](https://oeis.org/A301743/b301743.txt). It replays the queue and checks the bounds at 56 finite scales. The sparse family in the script only tests the guarded-cut hypothesis.
