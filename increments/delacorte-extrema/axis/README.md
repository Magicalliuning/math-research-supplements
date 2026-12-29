# Per-board upper certificates for the Delacorte numbers

Liuning Peng (@Magicalliuning), AI-assisted research and Lean formalization. [Problem](https://oeis.org/A261177) · [previous bounds](../radial)

[DualAxis](DualAxis.lean) checks integer potentials along partial coordinate sums. [Price](Price.lean) combines them with a single assignment cover for all free cells. For a divisor d, remove its pinned multiples and record their exact coordinate sums. For each remaining multiple use a fee for its row and another for its column. A potential indexed by step and cumulative coordinate must dominate every incoming transition plus the new fee. The potential in each possible final state is bounded by the true quadratic penalty in that coordinate plus a margin. Credits from one divisor are charged at most once.

The theorem `Dual.account` bounds the original natural score of the inverse filling under exactly the pins and allowed placements checked by the price inequalities. The application must supply the data and prove its hypotheses. This is a certificate verifier, with no assumption that the prices or the underlying LP are optimal. All new declarations are checked on Lean 4.33.1 with the standard axioms.

The method builds on @thehalvo's divisor identity and @damred's [eight-square coordinate and assignment bounds](https://github.com/lefttosolve2/open-math-agents/blob/5f73127882de7fa99ba0ef8b43f070bfea2f1195/proofs/oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.lean). The formulation here uses supplied nonnegative prefix potentials on variable-length grids with integer margins. The underlying moment method has earlier contest precedents, including Pavlovsky. No priority claim.

To replay, run `lake env bash /path/to/axis/replay.sh /path/to/open-math-agents` with prepared Mathlib and the upstream statement from 5f73127882de7fa99ba0ef8b43f070bfea2f1195. The script uses neighboring folders in this repository.

## Excluded side-nine frames

Coordinates start at zero. Printed label 60 is fixed at (0,0). All remaining labels outside these three are unrestricted. A ceiling strictly below 298,864 excludes even a tie. See [the exact fifteen-frame reduction](../radial/Frame9.lean). Each certificate contains all the integers that Lean checks.

| Position of 72 | Position of 80 | Ceiling |
|---|---|---:|
|(8,8)|(0,1)|[298,766](Frame9_80_1.lean)|
|(0,8)|(8,7)|[298,862](Frame9_8_79.lean)|
|(8,8)|(0,7)|[298,795](Frame9_80_7.lean)|
|(8,8)|(1,8)|[298,810](Frame9_80_17.lean)|
|(8,8)|(7,8)|[298,768](Frame9_80_71.lean)|
|(0,8)|(7,0)|[298,856](Frame9_8_63.lean)|
|(0,8)|(7,8)|[298,847](Frame9_8_71.lean)|
|(0,8)|(8,1)|[298,849](Frame9_8_73.lean)|

## Exact seven-frame reduction

[DelacorteRadialBound.Nine.seven](Seven.lean) is an equivalence for the actual upper bound a(9) ≤ 298,864. It applies the [previous symmetry theorem](../../qa/Grid.lean) via [Frame9](../radial/Frame9.lean) and removes eight of fifteen normalized placements using the integer certificates above.

With 60 at (0,0), the remaining possibilities for (72,80) are as follows.

* 72 at (0,8), with 80 in {(0,1), (0,7), (1,0), (1,8), (8,0), (8,8)}.
* 72 at (8,8), with 80 at (0,8).

Each frame still requires an upper bound over all placements of the other 78 labels. The statement covers every possible counterexample, without requiring a priori membership in the symmetry orbit of a contest layout. A separate theorem `filter_frame` applies at equality too.
