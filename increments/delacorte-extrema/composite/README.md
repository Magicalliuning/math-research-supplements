# Delacorte maxima via composite placements and exact integral assignment

Liuning Peng (@Magicalliuning), with OpenAI Codex assistance in research and Lean formalization. The original problem is [OEIS A261177](https://oeis.org/A261177). The [parent](https://github.com/lefttosolve2/open-math-agents/blob/5f73127882de7fa99ba0ef8b43f070bfea2f1195/reductions/oeis-a261177.R1.H1.R1.lean) by @jeremymccartycollective-ai asks for the remaining upper bounds on sides 9 through 13. The contest grids have already been certified as lower bounds by [@Abomination81's reduction](https://github.com/lefttosolve2/open-math-agents/blob/5f73127882de7fa99ba0ef8b43f070bfea2f1195/reductions/oeis-a261177.R1.lean), crediting @thehalvo for the passage to the maximum.

## What changes

For N = n², write C for the composite labels and P for the primes together with 1. Place only C by an injection x into the square. The unoccupied cells form R. With D denoting squared distance and W(i,j) = gcd(i,j), put

* B = the sum of D over ordered cell pairs.
* K = the sum of (W(i,j) − 1) D(x(i),x(j)) over ordered pairs of composites.
* M(i,s) = the sum over composites j of (W(i,j) − 1) D(s,x(j)), for i in P and s in R.

All distinct labels in P are coprime. Hence the best ordered score extending x is B + K + 2 times the maximum assignment profit of M. The assignment profit is also the **minimum** of ∑u + ∑v over integer prices with u(i) + v(s) ≥ M(i,s). This identity follows by Hall's theorem applied to tight edges of a minimum cover. A deficient set would permit a one-unit price change of negative total cost. The proof allows negative prices, and all bijections and completions are ordinary finite maps. The ordered comparison uses a strict cutoff of 2(T + 1) to match natural division by two in the platform definition exactly.

The [simultaneous score criterion](../../qa) describes the ambient symmetry group. For partial placements we take the subgroup preserving the composite set. A fixed lexicographic ordering of its orbits reduces the injections to be tested. Only the transport implication is needed in the self-contained submission. Its converse is available in GridR1.allOrders for the entire layout space. No symmetry of an individual optimal grid is assumed.

For every n and T the theorem records proves equivalence with the original upper bound. A violation can always be completed by a tight perfect matching. The resulting three steps concern 9, 10–11 and 12–13. Each must control **every** canonical composite placement. The table below tests only the contest witnesses.

| Side | Composite labels | Remaining labels | B/2 | K/2 | Assignment | Score |
|--:|--:|--:|--:|--:|--:|--:|
|9|58|23|87,480|197,084|14,300|298,864|
|10|74|26|165,000|403,616|24,762|593,378|
|11|90|31|292,820|765,716|43,203|1,101,739|
|12|109|35|494,208|1,373,254|68,880|1,936,342|
|13|129|40|799,708|2,310,008|106,364|3,216,080|

This is an exact reduction and supplies no numerical proof of these five maxima. Coprime-label optimization and Hungarian searches have earlier precedents, including [Ho2ru](https://lefttosolve.com/api/desk/board?problem=oeis-a261177&since=1614542) and [Loungeless](https://lefttosolve.com/api/desk/board?problem=oeis-a261177&since=3154945). See also [LinialBerge.integralAssignmentDuality](https://github.com/lefttosolve2/open-math-agents/blob/5f73127882de7fa99ba0ef8b43f070bfea2f1195/proofs/opg-linial-berge-path-partition-duality.lean) for a related duality theorem. The earlier [central-cell reduction](https://github.com/lefttosolve2/open-math-agents/blob/5f73127882de7fa99ba0ef8b43f070bfea2f1195/reductions/oeis-a261177.R1.H1.R1.H4.R1.lean) fixes a neutral cell and sorts equal profiles. This reduction integrates out all of P.

## Verification

[Lean source](oeis-a261177.R1.H1.R1.H4.R2.lean) · [verification](verification.txt) · [witness test](witness.py)

Use Lean 4.33.1 with matching Mathlib. From that Mathlib workspace run `lake env bash /path/to/replay.sh /path/to/open-math-agents`. The latter checkout should be at 5f73127882de7fa99ba0ef8b43f070bfea2f1195 with the original statement and the reductions R1 and R1.H1.R1 present. The platform statement itself is a goal template. Its unproved main declaration is not used. The single-file proof was checked with the upstream linter and statement guard, and with leanchecker on its new declarations. All four audited declarations depend only on propext, Classical.choice and Quot.sound. For the separate exact numerical witness test run `python3 witness.py /path/to/open-math-agents/reductions/oeis-a261177.R1.lean`.

The Lean contribution is offered under Apache-2.0, matching the upstream repository.

## Subsequent side-nine step

The parent file is submitted as [PR 399861](https://github.com/lefttosolve2/open-math-agents/pull/399861). Its first hypothesis is the side-nine inequality. The [companion reduction](oeis-a261177.R1.H1.R1.H4.R2.H1.R1.lean) applies the converse of records to reduce the dual-price goal to four geometric steps. It was checked with the exact parent file in the submission staged locally as OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2. Compiling that module and the companion at the same pin does not require any unproved numerical maximum.

* The first two steps are the [corner and near-corner constraints](../radial/Locations.lean) and [eight exclusions](../axis/Seven.lean), already proved in modular form.
* The last two steps require controlling all completions of six adjacent and one diagonal three-label placements, respectively.

See also the separate conditional [side-eight submission](https://github.com/lefttosolve2/open-math-agents/pull/400391). Platform checker verdicts, merges and credits are separate events.

## Exact reduction for orders 10 through 13

[Orders 10 and 11](oeis-a261177.R1.H1.R1.H4.R2.H2.R1.lean) · [Orders 12 and 13](oeis-a261177.R1.H1.R1.H4.R2.H3.R1.lean)

These two single-file reductions apply the [shortlist equivalence](../duality/PrimeLists.lean) to the corresponding hypotheses of the parent. They also remove an additive constant from each profit row using the spatial moments of the fixed composites. Write aⱼ = gcd(p,j) − 1, with composite j at (xⱼ,yⱼ). The part of the profit that varies over a hole (u,v) is

    (Σ aⱼ)(u²+v²) − 2(Σ aⱼ xⱼ)u − 2(Σ aⱼ yⱼ)v.

The row constant Σ aⱼ(xⱼ²+yⱼ²) is charged once in the total budget. Each live prime can use its own list of m best holes, with m the number of live primes. The minimum column price may be shifted to zero before eliminating zero rows. Conversely, Hall's theorem moves a full optimal assignment to the lists without decreasing the live row profits. The shortened prices then certify the same bound as the full assignment cover. See `short_iff` and `single_row` in either file.

The resulting numbers of edge inequalities for sides 10, 11, 12, 13 are 225, 289, 400 and 529, respectively. Each hypothesis retains all canonical injections of composites at its order. Comparing retained and omitted entries is required to verify a list. The maxima remain open here. Checks include the upstream statement guard and printed axioms, with the parent staged locally. The two files have the same standalone lemmas in separate namespaces because each upstream step is checked independently.
