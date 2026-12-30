# A two-bit test for all used neighborhoods at once

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

Start with any nonempty simple graph G. Add k independent vertices with arbitrary neighborhoods Uᵢ among the old vertices. Let J be the resulting graph. This includes the full class used in the [R2.H2 integer reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/half-connected-spanning-subgraphs.R2.lean).

## A necessary coloring and a forbidden family

If J is a half graph, assign each old vertex one of the three nonzero binary pairs 01, 10, 11 so that **every used neighborhood has nonzero bitwise XOR**. The label of a designated old root can be prescribed to be 10. If no valid assignment exists even without the root constraint, the connected count is divisible by three.

In particular take any three subsets A,B,C of the old vertices, possibly overlapping. Form the list

    A, B, C, A△B, A△C, B△C, A△B△C.

If each entry either occurs as an added neighborhood or is a singleton, the connected count is divisible by three, for every base graph and every positive multiplicity of the required entries. Consequently J cannot be half-connected. Indeed three binary pairs always have a nonempty subsum equal to zero. [SevenSets.lean](SevenSets.lean) proves the divisibility, the graph exclusion and the impossibility of the corresponding integer equation. This is the elementary binary-plane obstruction underlying the Fano configuration. For context on avoiding subspaces and the critical number in binary matroids, see [Tidor, 2015, revised 2017](https://arxiv.org/abs/1508.07278). No matroid theorem is required.

## The signed test

Over all valid assignments with the root fixed, sum (−1) to the number of old edges with differently colored endpoints. Call this integer S. Then

    (−1)^|E(J)| C(J) ≡ (−1)^k S      (mod 3).

Here C(J) counts connected spanning states. In particular a half graph requires the right-hand side to equal −1 modulo three. At fixed base G the support of the neighborhoods determines S. The multiplicities affect this residue only through the parity of k.

The [three-color formula](pivot-mod3.md) gives the normalized residue. [RootedPhases.lean](RootedPhases.lean) fixes the first color by averaging cyclic rotations. Summing the label of one new vertex gives 3 for a zero XOR and −1 for any other XOR. The sums separate over the independent vertices. See [FanPhases.lean](FanPhases.lean). In [ParitySupports.lean](ParitySupports.lean) the integer test is applied after proving equality of the actual connected count over the integers. This avoids cancellation of n! modulo three.

These are necessary tests. They neither construct a solution of R2.H2 nor settle [the unbounded-order question](https://mathoverflow.net/questions/516850).

## Verification

[Author check](seven-neighborhoods-check.txt) and [replay](seven-neighborhoods-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) using Lean 4.33.1 run `lake env bash /path/to/increments/half/seven-neighborhoods-replay.sh`. [OriginalHalf.lean](OriginalHalf.lean) checks the definitions from the [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) credited to @cenyejinxi.
