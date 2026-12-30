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
