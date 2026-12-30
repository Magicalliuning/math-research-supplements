# Equal-size equal-sum integer blocks

**Small sums.** [All c ≤ 9 for n ≥ 3](targets.md) · [Lean statement](SmallTargets.lean).

**Two plateaus.** [All admissible multiplicities for triples of sum 3j+1](flat.md) · [Lean theorem](FlatTriples.lean).

**All m and c for n ≥ 7K/4+r.** [Parameter bounds and proof](tail.md) · [Lean theorem](TailMain.lean).

**Strict-slack steps.** [Proof adapters for H1 and H2 of R2.H2.R1.H2.R1](strict-steps/README.md) · [PR 409570](https://github.com/lefttosolve2/open-math-agents/pull/409570).

**Triples of sums seven and eight.** [Integer formulas for unrestricted multiplicities](seven.md) · [Lean proof](SevenEight.lean).

**Sparse initial intervals.** [A sufficient criterion with fewer than m copies at each required label](banks.md) · [Lean proof](BankRange.lean).

**Interior cuts.** [A criterion using y at c−r for every 1≤r<n with 2r≤c](interior.md) · [Lean theorem](InteriorRange.lean).

**Cutting long groups.** [A sufficient bound using the two highest labels](cuts.md) · [Lean statement](CutRange.lean). This includes at most two positive entries per block on average for n ≥ 3.

**Unrestricted target sum for 2K ≤ n+1.** [Proof and more precise stock tests](reserves.md) · [Lean statement](ReserveRange.lean) · [axiom audit](reserves-verification.txt). The general problem remains open here.

**Zero allowance.** [A direct sufficient condition on the original stock](zeroroom.md) · [Lean theorem](ZeroRoom.lean).

**Triples of sum nine.** [All m, with explicit integer multiplicities](nine.md) · [Lean proof](Nine.lean).

**Two sufficient tests.** [Complete batches and a dense interval](pairs.md) · [Lean theorem](PairReserves.lean).

**Dense rows.** [A truncated multiplicity bound for all m](cyclic.md) · [Lean theorem](CyclicRows.lean).

**Uniform batches.** [An explicit family and an inventory-preserving descent](strips.md) · [Lean proof](UniformBatches.lean).

**Bounded exchange.** [Positive groups can be rearranged to lengths within K−1 of each other](trades.md). A stock of (K−2)(m−1) zeros suffices for padding and is sharp without monotonicity.

- **Small block count (unrestricted `n, K, c`).** [All `m ≤ 4`](four-blocks.md), unconditionally for all `n ≥ 2`, `K ≥ 1`, `c ≥ K` and arbitrary nonincreasing inventories (extending [All `m ≤ 3`](three-blocks.md)). [Lean theorem](FourBlocks.lean) · [clean replay](four-blocks-verification.txt).

- **Bounded-support range through `4n` (and all `K ≤ 8, 2K ≤ n`).** [All `2K ≤ n, c ≤ 4n, K ≤ 11` and all `K ≤ 8, 2K ≤ n`](shift-two.md), with the original `m`, block size `n`, block sum `c`, and nonincreasing inventory (including unconditional `Shift-by-2` length repair and zero-budget repair for all `K` with `2K ≤ n, 3n < c ≤ 4n`, settling all `K = 7, n ≥ 14` and `K = 8, n ≥ 16` instances). [Lean theorem](ShiftTwoRange.lean) · [clean replay](shift-two-verification.txt).

- **Earlier small block count.** [All m ≤ 3](three-blocks.md), with unrestricted `n ≥ 2`, `K ≥ 1`, `c ≥ K` and nonincreasing inventory. [Lean theorem](ThreeBlocks.lean) · [clean replay](three-blocks-verification.txt).

**Bounded-support range.** [All 2K ≤ n and c ≤ 3n](full-three.md), with the original m, cardinality, weight and inventory. [Lean theorem](FullThreeRange.lean) · [clean replay](full-three-verification.txt). This removes the `c + 4 ≤ 3n` boundary gap of [wide.md](wide.md) ([Lean theorem](WideRange.lean) · [clean replay](wide-verification.txt)) and the `c + K ≤ 3n + 1` gap of [support.md](support.md) ([Lean theorem](SupportRange.lean) · [clean replay](support-verification.txt)), and settles all `K = 5, n ≥ 10` and `K = 6, n ≥ 12` instances via `2c ≤ Kn`. The unrestricted problem remains open here.

**Uniform range.** [All c ≤ 2n+floor(n/19)](shift.md), with the original m, cardinality, weight and inventory. [Lean theorem](ShiftRange.lean) · [clean replay](shift-verification.txt). The unrestricted problem remains open here.

## Earlier ranges

**Uniform range.** [All c ≤ 2n+floor(n/63)](linear.md), with the original m, cardinality, weight and inventory. [Lean theorem](LinearRange.lean) · [clean replay](linear-verification.txt). The unrestricted problem remains open here.

## Earlier results

**Additional range.** [c = 2n+1 for every n≥127](beyond.md) uses a uniform integer price comparison and a separate repair for the one-unit row.

**Full range through twice the block size.** [Lean proof of the entire c ≤ 2n branch](twice.md), with arbitrary block count, support size and nonincreasing inventory subject to the original hypotheses. The proof follows the hand arguments of @Alex-Bouchet. The unrestricted c > 2n range remains open here.

**Earlier step.** [Complete Lean proof for c ≤ n](long-rows.md), including the single-set prescribed-sums theorem. This discharges the premise used by the earlier layer scan below. The full Denewade conjecture remains open.

Liuning Peng (@Magicalliuning), 2026-12-29. Developed and formalized with OpenAI Codex.

This is a sufficient reduction of [the two-column step](https://lefttosolve.com/p/finance-monotone-count-vector-blocks.R3.H2.R1.H1) in [Denewade's integer problem](https://zenodo.org/records/24852671), Conjecture 2.27. It leaves two local assertions open. The [short-support case](https://lefttosolve.com/p/finance-monotone-count-vector-blocks.R3.H1) of the original problem also remains outside its scope.

## Result

For sorted integer columns x and y with successive differences 0 or 1, and a nondecreasing background u, suppose x+y+u has the total of t+i and stays below that budget on each prefix. [The target of PR 395298](https://github.com/lefttosolve2/open-math-agents/blob/96f7ff5f5337f95c536b586f910b2c139a895a8e/reductions/finance-monotone-count-vector-blocks.R3.H2.R1.lean) asks for permutations making the paired sums sorted with steps 0 or 1 while retaining the prefix bounds. The target and the idea of flattening the background between tight cuts are due to @dataventurex. [PR 396123](https://github.com/lefttosolve2/open-math-agents/pull/396123) takes a diagonal-colouring approach.

`BlockRepair.main` proves that the following repair operations suffice. On an interval [a,b), every proper nonempty prefix has strict slack. The wider of the two input columns, called x, has span at least two. Let g be obtained by raising the last minimum of x by one and lowering its first maximum by one. **An exact pairing of g and y to t+i−u(i) is given.** Recover an exact pairing of x and y to the same targets, allowing arbitrary reassignment within the interval. H1 concerns constant u. H2 concerns u of span one, so one target occurs twice. Both are unproved. A failure of a repair in this framework would need separate analysis before drawing conclusions about the parent conjecture.

## Proof

Induct on the sum of 1+x²+y²+u² over the interval.

* Split at an internal tight prefix. The two solutions glue because each input is sorted across the cut. The last paired sum on the left is bounded below by its row budget minus the background, by subtracting the previous prefix inequality from equality. The first paired sum on the right has the reverse bound. Monotonicity of u bounds the jump by one.
* With strict slack, if u spans at least two, move one unit from its first maximum to its last minimum. Each prefix rises by at most one and the sum of squares drops. A solution for that background still satisfies the original inequalities.
* Otherwise prove exact row sums. Contract the wider input in the same manner. This preserves the step condition. Induction supplies the exact pairing required by H1 or H2. If both inputs span at most one, strict slack at the first and penultimate cuts forces a two-row instance, settled by a swap. A singleton is immediate.

No integrality relaxation or change of the number of rows is involved. This proof does not use the unrestricted colouring lemma.

## Reproduction

Use Lean 4.33.1 with Mathlib. In a matching Lake environment, with these files in the current directory, run

```sh
lake env lean -o UnitRepair.olean UnitRepair.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean Check.lean'
```

The second file checks the conclusion against the full two-column type copied from the linked revision. It prints the axiom dependencies of the key lemmas. The standalone proof does not import any proposed solution or an unproved statement.

## Unconditional pairing on intervals with three levels in one column

In [LocalThree.lean](LocalThree.lean), `ThreeLevels.local_three` proves the full prefix-preserving pairing conclusion when, between each consecutive pair of tight prefix cuts, at least one input has span at most two. Which column is narrow may vary by interval. The other column has arbitrary span and the original monotone background is unrestricted. There is no unit repair hypothesis in this theorem. The general pairing question remains open when a strict interval needs wider support in both inputs.

Here is the key argument in [Narrow.lean](Narrow.lean). Once the background has span at most one, normalize the narrow column y to start at zero. Leave x sorted and write d for the required residual. Strict inequalities at both ends and monotonicity of d+u put d in {0,1,2} and prevent 0 and 2 from both occurring. The target y has at least one 1. Equal mass and weight force the change of histogram from d to y to consist of r replacements of (1,1) by (0,2), with at least 2r+1 initial ones.

Where u is constant the ones of d are contiguous. At most two of them are final in their runs. Among the remaining eligible left endpoints, one parity class supplies r disjoint adjacent pairs. Swapping the x values in these pairs realizes the replacements exactly. [Three.lean](Three.lean) proves the count and permutation steps. The argument is constructive at the level of finite sets. The Lean proof uses choice for the final permutation.

The hypotheses H1 and H2 in the first reduction above are therefore settled on the subdomain with narrower span at most two. For a clean replay, compile UnitRepair first as above and then run

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Three Narrow LocalThree ThreeCheck; do lean -o "$m.olean" "$m.lean"; done'
```

[Author replay](three-verification.txt) gives the hashes and axiom audit. The proof adapts the fibre matching idea also used by @dataventurex in PR 396123.

## A case of the original block problem

[At most m entries of value at least three](inventory.md) gives a separate unconditional Lean construction for that domain, including short support. The general count vector remains open.

## Eliminating the three smallest values exactly

[TagCriterion.lean](TagCriterion.lean) proves `Fill.project` in both directions. It applies even without monotonicity, assuming K≥2 and the original two totals. Group only the entries ≥3 into m multisets, possibly empty. Write hᵢ and sᵢ for the size and sum of group i. The original partition exists **if and only if** such a grouping exists with

* sᵢ ≤ c in every group,
* at most y₁ odd remainders c−sᵢ,
* when n < c, a total of at most y₀ forced zeros, counted as max(0, n−hᵢ−(c−sᵢ)) in each group,
* when 2n < c, the additional lower bound sᵢ ≥ c−2(n−hᵢ) in every group.

Indeed sᵢ ≥ 3hᵢ. The upper bound on sᵢ therefore implies both the size and lower bounds when c ≤ 2n. In the remaining range the two sum bounds imply the size bound. For c ≤ n, every row can accommodate its remaining weight in ones and the zero budget follows from the two totals. Necessity follows by filtering each block and counting its zeros and ones. Sufficiency uses the integer interpolation in [Fill.lean](Fill.lean).

This reduces the unknown grouping to fewer labels. The three- and four-condition cases are still open for general monotone inventories. [Reproduction](inventory.md) uses the same environment, with TagCriterion and TagCheck appended to the list of modules. [Verification](tag-verification.txt).

## Short support, reduction to the remaining cases

[Short.lean](Short.lean) packages the sufficient direction of the exact criterion with the sparse construction. Its theorem `OMA.R_finance_monotone_count_vector_blocks_R3_H1_R1.main` targets [R3.H1](https://lefttosolve.com/p/finance-monotone-count-vector-blocks.R3.H1), the branch K+1<m of [PR 394521](https://github.com/lefttosolve2/open-math-agents/pull/394521) by @dataventurex. It discharges K=1 and all cases with at most m large entries. For the rest write K=k+2. Three steps remain, grouping only entries ≥3. The required constraints on the m groups are the first two above for c≤n, the first three for n<c≤2n, and all four for c>2n. None of the three steps is asserted here.

This standalone edition includes the statement definitions and the exact R3.H1 target without importing an unproved theorem. Compile Short then ShortCheck separately from the other editions, using the same commands as for UnitRepair and Check. See the [verification](short-verification.txt).

## Positive groups and odd target sums

[The odd-target reduction](odd.md) is equivalent to the universal c ≤ n subproblem. It includes an unconditional proof for targets of odd part 1, 3 or 5 when c ≤ n or c+y₁ ≤ 2n, with monotonicity needed only for positive labels.

## One-layer prescribed sums

[Conditional Lean proof for c ≤ n](scan.md) formalizes @Alex-Bouchet's scan across the positive layers. The only remaining premise in this proof is a one-layer partition result, for which the cited classical theorem suffices.

## A single missing label

[Gap.lean](Gap.lean) proves a balancing lemma for the single-layer approach. Partition {1,…,N} with at most one missing label into m≥1 groups of unrestricted cardinality, allowing empty groups. Assume the sum is at least Nm. In **every** partition minimizing the sum of squared group sums, the attained sums form an integer interval. [GapEnergy.lean](GapEnergy.lean) proves the exchange bound. The squared-sum method also appears in [@dataventurex's R3](https://github.com/lefttosolve2/open-math-agents/pull/394521).

For a hypothetical gap between sums ≤l and ≥l+2, a smaller label on the low side and a larger label on the high side must straddle the missing label r. Otherwise some consecutive pair could be exchanged. A zero here means no item, so a high row cannot contain any value ≤r. Swapping r−1 with r+1 preserves energy and reverses the sides of the two rows. Their remaining entries have the same total. If both remainders are nonempty, choose one entry from each. They are distinct, and both must exceed r since each is on the high side in one optimum. In one of the two optima the smaller is low and the larger high, a contradiction. Thus l=r−1. Every high row must now be a singleton by the single-item transfer bound. This contradicts the mean condition. The two-optimum argument is in [GapCross.lean](GapCross.lean).

This proves existence of gapless sums, without asserting that all sums are equal. For [replay](gap-verification.txt) use the same environment as above with modules Positive, GapEnergy, GapCross, Gap and GapCheck in that order.

## One exceptional sum in a layer

[Lean proof for q equal demands and one arbitrary residual](one.md), using the one-hole lemma and @dataventurex's two-permutation theorem.

## Two missing labels and the limit at three

[The two-hole theorem](two.md) extends gapless balancing to two nonadjacent missing integers. An eight-label example rules out the corresponding assertion for three nonadjacent omissions.

## At most two of each positive value

[Two-copy inventory](thin.md) gives exact blocks for y₁ ≤ 2 and 4c+1 < (n+2)². For grouping without a length bound the inequality on c is unnecessary.

## Prescribed sums, endpoint comparison

[Prefix characterization and simultaneous monotonicity](response.md) for two sorted displacement lists, towards the one-layer theorem.

## Prescribed sums, finite closure

[Fixed-set argument](PrescribedSums.md) bounds the virtual labels and proves that a matching closes without exceeding the available real labels.

## A reversible reduction for the original inventory

[Typed binary mergers](network.md) are equivalent to an exact partition, including simultaneous realizability from local rules with global integer multiplicity balance. The reverse trace recovers the original multiset of rules.

## Conditional exchanges above 2n

[Two sufficient splitting conditions](split.md) give a deletion bound on all groups when an excess-length minimizer contains a suitable long group. The local two-ones criterion is sharp at 3n−1.
