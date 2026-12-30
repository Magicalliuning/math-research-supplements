# Optimality of the factor four on positive densities

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation, Lean proof and verification. See [the upper bound](../spread-four) and the first-eight-eigenvalue comparison in [a22886, Section 6](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). No priority claim.

The theorem `Qutrit.Ranges.best_constant` in [SpreadOptimal.lean](SpreadOptimal.lean) states an equivalence for every real k. All strictly positive, decreasing, trace-one spectra satisfying **both** two-qutrit Hildebrand inequalities satisfy V ≤ k m λ₉ exactly when 4 ≤ k. Here decreasing allows ties, m is the mean of the first eight entries, and V is their sum of squared deviations.

For the lower bound use four entries 1+u, four entries 1 and one entry u²(1+u)/2, where 0<u≤1. A sum of squares verifies both pencils. Before trace normalization, m=1+u/2 and V=2u². For any proposed k<4 the proof gives a positive u, then normalizes by the trace without changing the comparison. No claim of entanglement is made about this family.

In a full checkout run `bash replay.sh` in this directory with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with dependencies on LEAN_PATH. See [verification.txt](verification.txt).
