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

## Stronger bounds allowing shared labels

| Side | Attained | Comparison bound | Joint bound | Gap |
|---:|---:|---:|---:|---:|
|9|298,864|299,386|[299,214](Joint9.lean)|350|
|10|593,378|594,160|[593,760](Joint10.lean)|382|
|11|1,101,739|1,103,324|[1,102,564](Joint11.lean)|825|
|12|1,936,342|1,940,064|[1,937,420](Joint12.lean)|1,078|
|13|3,216,080|3,221,808|[3,218,170](Joint13.lean)|2,090|
|8|137,617|137,830|[137,734](Joint8.lean)|117|
<!-- more rows -->

[Triples](Triples.lean) and [Ledger](Ledger.lean) allow all divisors d with two or three multiples. For example, on side 9, label 66 belongs to both (22,44,66) and (33,66). Each occurrence of a label receives a separate nonnegative allowance. Their total is checked against the slack of that label on the chosen orbit. This prevents double counting. For each group the allowances and the totient penalty must together reach the certified charge. The unallocated divisors retain their ordinary parity bound. The example files use exact integer arithmetic throughout.

A triple has only a few relevant combinations of orbits. If any one of its allowances reaches the charge, all other terms are nonnegative. Otherwise [the checker](Triples.lean) proves all three orbits are in the supplied short lists and considers every remaining triple. The geometric bound minimizes over coordinate interchanges and relative signs. The solver need not supply a proof of optimality of the prices, since any feasible set of charges yields a valid upper bound.

Use `python3 cluster.py 9` and then `python3 tri_emit.py 9` in a scratch copy to generate an example. The comparison values are from the earlier pair table when available, and from prior local radial calculations including parity otherwise. The numerical checks do not assume an optimal board has any particular symmetry.

The side-eight row illustrates the same formal method on a smaller board. [Pavlovsky reported the exact value 137,617 on 10 September 2015](https://dxdy.ru/post1052195.html#p1052195). The comparison value 137,830 is from our prior internal pair and divisor 16 and 21 calculation. The unconditional Joint8 theorem alone leaves 117 points and is no claim of numerical priority.

## Forced positions at the side-nine record

[location9](Locations.lean) holds for every layout with score **at least 298,864**, including ties. Printed labels 60 and 72 must both occupy corners. Label 80 must occupy a corner or a cell immediately adjacent to a corner along the boundary. In the code, label i has index i − 1. The proof uses three separate integer upper certificates.

| Excluded location | Ceiling |
|---|---:|
|[60 outside all four corners](Off60.lean)|298,622|
|[72 outside all four corners](Off72.lean)|298,768|
|[80 outside all twelve indicated cells](Inner80.lean)|298,534|

The certificate tests only the allowed edges of each restricted problem. The search script uses a large penalty to find proposals. No penalty magnitude or optimization assumption is required by the Lean proofs. `PerBoard.lean` uses the original OMA natural-number objective evaluated on the inverse of the label-to-site layout.

## Fifteen placements of the three landmarks suffice at side 9

[Frame9.lean](Frame9.lean) imports the [simultaneous symmetry theorem](../../qa/Grid.lean) and [the three position certificates](Locations.lean). The equality connecting the two original score conventions is proved in `unordered`. The kernel checks `Nine.exact_reduction` in both directions on the OMA objective.

In zero-based coordinates place printed 60 at (0,0). There are two cases.

* Put 72 at (0,8). Label 80 can be in ten specified cells.
* Put 72 at (8,8). Transposition still fixes both corners, leaving five specified cells for 80.

The same normalization works for every score at or above the contest record. The residual universal upper bound still has to treat all arrangements of the other labels. The replay script uses the sibling directory `increments/qa` for the earlier result.
