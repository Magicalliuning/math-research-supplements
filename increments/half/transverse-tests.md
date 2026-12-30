# Simultaneous tests on singletons and neighborhoods

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

Let G be a finite simple graph on n ≥ 2 vertices. Write C(G) for the number of connected spanning states. Assume 3 does not divide C(G). Every graph in [Weiss's half-connectivity problem](https://mathoverflow.net/questions/516850) satisfies this arithmetic condition.

## The test

At each vertex i independently choose one of three sets

* the singleton {i},
* the open neighborhood N(i),
* the closed neighborhood N(i) ∪ {i}.

**For every such choice, there is an assignment of two bits to each vertex for which the bitwise XOR on every chosen set is nonzero.** This is [all_choices](Transverse.lean). The assignment can depend on the choice. The label 00 is allowed at vertices where the singleton was not chosen.

In matrix language this tests every transversal of the columns of [I | A | I+A] over the binary field, with A the adjacency matrix. One takes one column from each vertex triple and maps all selected columns to nonzero vectors by a single linear map into the binary plane. For the standard terminology and the local-complement action see Traldi, [Binary matroids and local complementation](https://arxiv.org/abs/1301.4946), and Brijder and Traldi, [Isotropic matroids I](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v23i4p1). The Lean statements use sums of pairs of bits on finite sets.

## Local complement and proof

Local complementation at x flips the edges among its neighbors. Let d be its degree and write M(G) = (−1)^|E(G)| C(G). [LocalComplement.lean](LocalComplement.lean) proves

    M(G*x) ≡ (−1)^(d+1) M(G)    (mod 3).

In fact the [three-color sum](pivot-mod3.md) satisfies 2 W(G*x) = (−1)^d (W(G)+3 W(G−x)), by [LocalPhase.lean](LocalPhase.lean) with x as the new vertex. Hence divisibility by three is invariant along **every** sequence of local complements, as shown in [LocalClass.lean](LocalClass.lean).

The proof now reduces the number of nonsingleton choices. At x, local complementation exchanges the singleton and closed tests. At its neighbors it exchanges the open and closed tests. [LocalFields.lean](LocalFields.lean) and [LocalRules.lean](LocalRules.lean) transport a labeling in either direction by adding the sum on the neighborhood to the label at x.

If a closed test occurs, complement at that vertex. If all nonsingleton tests are open and two of their vertices are adjacent, complement at one and then at the other, which now has a closed test. The number of nonsingleton choices drops. In the remaining case the open tests come from an independent set. [StableLabels.lean](StableLabels.lean) exposes those vertices and invokes the [independent-neighborhood formula](seven-neighborhoods.md).

## Consequences without specifying a transversal

Take a family of nonempty sets closed under symmetric difference of distinct members. If every member is a singleton or an open neighborhood, the family has at most three members. For half graphs of order at least three, the same bound holds for the combination of singletons and closed neighborhoods. See [FlatTest.lean](FlatTest.lean).

Indeed the selected tests can realize the whole family. In the open case a conflict at a vertex would require its closed neighborhood to be a singleton or another open neighborhood, which is impossible. In the closed case the minimum degree of two rules out the analogous conflict. The nonzero sums on distinct members must differ, since their symmetric difference is again tested. The binary plane has just three nonzero values.

These are necessary conditions. No assertion of sufficiency, priority or a solution to the unrestricted question is made.

## Verification

[Author check](transverse-tests-check.txt) and [replay](transverse-tests-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) using Lean 4.33.1 run `lake env bash /path/to/increments/half/transverse-tests-replay.sh`. [OriginalHalf.lean](OriginalHalf.lean) checks the definitions from the [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) by @cenyejinxi.
