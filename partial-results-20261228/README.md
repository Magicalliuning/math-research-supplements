# Four partial formalizations · December 2026

Liuning Peng · [ORCID](https://orcid.org/0009-0004-2819-1782)

These are restricted results and necessary conditions from the 28 December research snapshot. Each folder is a separate development. The full mathematical questions remain open in this work. The Lean files record the exact hypotheses. The accompanying Chinese notes include additional arguments and experiments outside the formalized scope.

| Question | What is available | What remains |
|---|---|---|
| [Uniform forests](https://lefttosolve.com/p/opg-negative-association-in-uniform-forests.R1.H2.R1.H1.R1.H2) | [Counting identity](forests/UFCounts.lean) and [table criterion](forests/UFTable.lean) for distinct nonbridge edges on one cycle | The sign for all admissible graph tables |
| [Piercing the chessboard](https://lefttosolve.com/p/piercing-the-chessboard-n-minus-1-lines.R1.H2) | [Conditions on the two directions](chessboard/PairToGrid.lean) and [uncovered-cell estimates](chessboard/RankHoles.lean) | The mixed-direction lower bound without restrictions |
| [Integer monotone mixability](https://lefttosolve.com/p/finance-monotone-count-vector-blocks) | [A sufficient width condition](integer-blocks/WideSupport.lean) and [one-prefix constructions](integer-blocks/OnePrefix.lean) | Equal block size and sum for unrestricted admissible inventories |
| [VC-bounded antichains](https://arxiv.org/abs/2611.24505) | [At most one interior rank](shadows/ShadowOneMiddle.lean), with equality characterized on the actual support | Multiple interior ranks. The platform has flagged its [earlier translation](https://lefttosolve.com/p/antichain-shadow-bounded-vc-dimension). This package makes no claim on that submission. |

## Reproducibility and provenance

The archived runs are author-side checks of particular versions. They do not constitute a new independent check of the entire deposit. No source file contains a proof placeholder. For a check from a clean directory, place Lean 4.33.1 on PATH and the Mathlib build and its dependencies on LEAN_PATH. Use the [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) associated with the original work. On a machine with the toolchain installed, run this from this directory:

```sh
sha256sum -c SHA256SUMS
python3 replay.py --order-only
python3 replay.py forests
python3 replay.py chessboard
python3 replay.py integer-blocks
python3 replay.py shadows
```

The import-order check examines all four folders. Each full invocation builds the selected modules in a private temporary directory. The release check covered input files, import closure, and absence of proof placeholders. The archived runs were not independently repeated for this publication.

The source files include adaptations of definitions from [Open Math Agents](https://github.com/lefttosolve2/open-math-agents), distributed with the [Apache 2.0 license](LICENSE) and [notice](NOTICE). Sources credit earlier arguments where used. AI tools assisted with the mathematical development, implementation and exposition. No general priority claim is made.
