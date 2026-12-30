# A modular obstruction for every graph split

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. 30 December 2026.

Take any nonempty graphs G,H, meaning their vertex sets are nonempty. Choose arbitrary vertex subsets A,B of the respective sides. Form J by adding exactly the cross edges of A × B. Inside each side keep its original edges. Let G⁺ be G with one new vertex adjacent precisely to A, and define H⁺ likewise with B. Put N(F)=(−1)^|E(F)| C(F), where C counts connected spanning states. This is the residue of the connectivity probability modulo three.

[SplitModThree.lean](SplitModThree.lean) proves

    N(J) ≡ − N(G⁺) N(H⁺)     (mod 3).

A half graph therefore requires N(G⁺)N(H⁺) ≡ 1. In particular, if the connected count on either marked side is divisible by three, **no choice of the other side** gives a half graph. Empty port sets and singleton sides are allowed.

## A path application

Let one side induce a path on 4s vertices, s ≥ 1, all of them having identical neighborhoods outside it. The exterior graph and the common neighborhood are arbitrary, with at least one exterior vertex. [PathModules.lean](PathModules.lean) excludes the resulting graphs for every s. The hypothesis of a common exterior neighborhood is essential to this test. Merely containing an induced path does not suffice for the argument.

The marked side is a path with a universal vertex. For path orders 1,2 the signed score defined in [SpinScore.lean](SpinScore.lean) is −1,5. The next score is the previous score minus twice the one before it. [ConePath.lean](ConePath.lean) proves this recurrence by summing two new labels. It forces a factor of three at every path order divisible by four. The proof also checks the ordinary consecutive-edge adjacency of the path.

## Exact integer identity and context

Write W for the unrooted [signed three-color sum](pivot-mod3.md). Summing over cyclic rotations of the labels on one side gives

    12 W(J) = 3 W(G) W(H) + 3 W(G) W(H⁺)
             + 3 W(G⁺) W(H) − W(G⁺) W(H⁺).

See [PhaseCycle.lean](PhaseCycle.lean) and [RectangularSplit.lean](RectangularSplit.lean). Every graph in this identity is nonempty, so W is three times an integer congruent to N modulo three. Divide by nine before reducing the identity modulo three.

The split construction and methods of composition for interlace polynomials are classical. See Traldi, [Weighted interlace polynomials, §4](https://arxiv.org/pdf/0808.1888#page=12) and [On the interlace polynomials, §7.2](https://arxiv.org/pdf/1008.0091#page=26). The proof here uses finite character sums and the earlier [partition method](pivot-mod3.md). Neither a priority claim nor a solution of [the unrestricted problem](https://mathoverflow.net/questions/516850) is intended.

## Verification

[Author check](marker-split-check.txt) and [build script](marker-split-replay.sh). From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1 run `lake env bash /path/to/increments/half/marker-split-replay.sh`. [OriginalHalf.lean](OriginalHalf.lean) checks the definitions against the [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/half-connected-spanning-subgraphs.lean) by @cenyejinxi.
