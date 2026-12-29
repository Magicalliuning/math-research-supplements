# Upper bounds for Delacorte squares using pairs of multiples

Liuning Peng (@Magicalliuning), with OpenAI Codex assistance in research and Lean formalization. The targets are the original natural-number maxima OMA.S_oeis_a261177.a. The bounds hold for every filling. The gap to the best known attainable score is still positive.

| Side | Attained | Previous radial upper bound used for comparison | Certified upper bound here | Gap |
|---:|---:|---:|---:|---:|
|9|298,864|299,686|[299,386](Pair9.lean)|522|
|10|593,378|594,674|[594,160](Pair10.lean)|782|
|11|1,101,739|1,104,084|[1,103,324](Pair11.lean)|1,585|

With N = n² and doubled centered coordinates, four times the score is a radial reward minus the weighted squared sums of the coordinate vectors of each divisor group. The earlier divisor formula is due to @thehalvo in the project notes, with prior contest work on centered moments by Pavlovsky. We reuse our Delacorte variance, group-size and disjoint-pair lemmas from earlier work including the eight-square bound. Related work includes [the existing normalization and price reduction](https://github.com/lefttosolve2/open-math-agents/blob/5f73127882de7fa99ba0ef8b43f070bfea2f1195/reductions/oeis-a261177.R1.H1.R1.H4.R1.lean) and [the original contest witnesses formalized by @Abomination81](https://github.com/lefttosolve2/open-math-agents/blob/5f73127882de7fa99ba0ef8b43f070bfea2f1195/reductions/oeis-a261177.R1.lean). We make no claim about the best bound in unrelated searches.

For N/3 < d ≤ N/2 the labels d and 2d form a disjoint pair. We price their two sites jointly, with the exact least squared sum of the two vectors for each pair of square symmetry orbits. A price is shared only on each dihedral orbit, even when distinct orbits have the same radius. All other labels have single-site prices. The individual slacks and the penalty for a pair pay its group charge once. Odd-sized divisor groups on even boards pay their parity charge as well. The Lean proofs check the geometric inequalities, assignment inequalities, divisor memberships and total in integers.

## Replay

With Lean 4.33.1 and prepared Mathlib (archive 0df444a360eaa60ab8c11dca51a86af692955474), run `lake env bash /path/to/replay.sh /path/to/open-math-agents`. Use the upstream statement at commit 5f73127882de7fa99ba0ef8b43f070bfea2f1195. It contains the open goal. No theorem here uses that placeholder. The audit of the new cap reports only propext, Classical.choice and Quot.sound. Optional `--kernel` replays each module with leanchecker. The initial nine-square check used about 21 GB of peak resident memory including mapped dependencies.

The optional Python price search uses NumPy and SciPy. To regenerate one example in a scratch copy, run `python3 radial.py 10` then `python3 emit.py 10`. Equivalent dual optima need not have identical prices. The later Orbit module proves the geometry by sorting absolute coordinates and checks each pair on its own. The Lean code is standalone apart from the listed imports, with no dependency on the LP solver.
