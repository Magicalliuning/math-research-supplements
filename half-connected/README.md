# Half-connected spanning subgraphs

[Finite examples](notes/STRUCTURE.md) · [Two-component bound](notes/GLOBAL.md) · [Entropy argument](notes/ENTROPY.md) · [Earlier results](https://github.com/Magicalliuning/half-connected-spanning-subgraphs-lean)

Each edge is retained independently with probability one half. A simple graph is half-connected when exactly half its spanning subgraphs are connected.

* [FullRange.lean](lean/FullRange.lean) gives two nonisomorphic graphs with equal edge counts at each order from 13 through 25. The order-by-order lower bounds sum to 34 classes. The examples through order 20 reuse earlier work. The six paired JSON files in [notes](notes) give the additional examples, with two pairs at order 21.
* [GlobalHalf.lean](lean/GlobalHalf.lean) gives a strict upper bound of 19/48 for the probability of exactly two components when a half-connected graph has at least three vertices. The probability of three or more components then exceeds 5/48. There is no requirement to separate a prescribed terminal pair.

The infinitude question [MO 516850](https://mathoverflow.net/questions/516850) remains open in this work. This is a research version with author build records. The release checked its 74 distinct Lean modules against the archived build digests. Independent verification of the complete extension remains outstanding. Run `python3 replay.py half-connected` from the root with Lean 4.33.1 and Mathlib.
