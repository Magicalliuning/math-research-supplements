# Repairing a two-column pairing by one unit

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
