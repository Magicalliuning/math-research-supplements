# Finite root bounds with both witness quantifier orders

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the proof and checking. The mathematical inputs include Hildebrand's criterion and the two directions used by [Pei Li and Bang-Hai Wang](https://zenodo.org/records/25472047). See also [a22886](https://github.com/a22886/low-dim-ASEP-APPT/tree/8bce4aa18923421a66d54f15960fe44b25f22a13) and [Yi Yu](https://zenodo.org/records/25777180) for simultaneous prices. No priority claim.

[ShortMasks.lean](ShortMasks.lean) joins the [active-root reduction](../active-roots) to the [exact five-gap tests](../five-masks). For every genuine ordered trace-one block-positive witness, either of the following universal requirements is equivalent to the two-qutrit problem.

* Use one pair of real variables for all eight gaps and test at most 22 candidate indices for the remaining direction.
* For each of 9 or 16 selected masks, use its own real pair and at most 11 candidate indices.

The candidate set depends on the chosen pair. Each candidate is tested on the entire corresponding mask. A full-system failure returns a failed selected mask and a spectrum with exactly these five gaps, strictly positive APPT margin, strictly negative pairing and a nonseparable orientation in the original frame. The pass condition for all witnesses remains open in this development.

Run `bash replay.sh` here in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. See [verification.txt](verification.txt).
