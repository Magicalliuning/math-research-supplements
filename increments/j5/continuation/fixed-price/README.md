# A zero-price formulation at a fixed APPT state

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation, Lean proof and verification. Compare the identity shift of [Pei Li and Bang-Hai Wang](https://zenodo.org/records/25472047) and the spectral duality used in the [earlier reduction](../spectral-list). No priority claim.

For a fixed decreasing normalized spectrum x satisfying both Hildebrand tests, [FixedPrice.lean](FixedPrice.lean) proves that failure of absolute separability is equivalent to the existence of a unitary frame and increasing trace-one real witness spectrum u satisfying all of the following.

* u is block-positive in the frame and remains so after subtracting some strictly positive multiple of the identity.
* Its squared norm is strictly below one.
* Its pairing with x is exactly zero.

Starting at negative price, the identity shift uses precisely its absolute value and keeps the same frame. In reverse, the strict block margin recovers a negative test for the original x. No stationarity over spectra or local filters is required. If Σ xᵢ² ≤ 8001/64000 then Σ uᵢ² ≥ .999 and Σ (uᵢ+8xᵢ−1)² ≤ .001. These conditions are necessary for failure in this band. They have not been excluded here.

Run `bash replay.sh` in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. See [verification.txt](verification.txt).
