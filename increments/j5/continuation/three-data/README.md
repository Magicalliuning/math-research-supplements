# A three-position obstruction avoiding the sixth gap

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the construction and formal proof. This example tests simultaneous feasibility on the [one-pencil part](../list-dual/README.md) of the admissible-list question. Compare the four-level bound when the two pencils agree in [Pei Li and Bang-Hai Wang](https://zenodo.org/records/25472047), Lemma 1. No priority claim is made.

[ThreeData.lean](ThreeData.lean) uses the price list

    b = (3000,4800,6250,5350,3901,2050,−450,−3450) / 7000.

For every set T of allowed spectral gaps, b is admissible on T exactly when T omits at least one of the positions 1,2,5. In particular every two-position test passes, while the three tests together fail even in the absence of position six.

For the three respective omissions the single triples (120,96,59), (240,203,118) and (240,202,121) work, normalized by length. The failure uses the spectrum (24,20,11,11,11,9,9,9,9), for which both Hildebrand half-forms equal 9(v−5u/6)² + 11(w−u/2)² at (u,v,w). The bill is 63002/7000, strictly greater than the last entry 9.

These are exact scalar calculations. They supply no quantum counterexample. Use a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. Run `bash replay.sh` here. See [verification.txt](verification.txt) for author checks.
