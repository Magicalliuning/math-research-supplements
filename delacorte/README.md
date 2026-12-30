# Simultaneous symmetries of the Delacorte score

[Proof in Chinese](proof.zh.md) · [Definitions](src/R1Defs.lean) · [Lean theorem](src/R1Main.lean) · [Verification](verification.txt)

For a bijection $p$ from the labels $1,\ldots,n^2$ to the cells of an $n$ by $n$ square grid, write

$$
S(p)=\sum_{i<j}\gcd(i,j)\,\lVert p(i)-p(j)\rVert_2^2.
$$

**Theorem.** Fix $n\ge 3$ and permutations $g$ of the labels and $h$ of the cells. Then $S(h\circ p\circ g^{-1})=S(p)$ for every layout if and only if $g$ preserves every off-diagonal gcd and $h$ preserves every squared distance.

This rules out compensating changes to the two tables that would preserve all layout scores. The argument works uniformly in the side length. Two disjoint swaps give a product identity. Even after removing four points, differences among the remaining grid points span the plane. This recovers distances. The final single-swap argument uses distance row sums to recover the label weights.

The earlier six-by-six analysis and the ingredients used here are identified in section 6 of the proof. The theorem concerns the full score function. It leaves the extremal values of [A261177](https://oeis.org/A261177) open.

Run `python3 replay.py delacorte` from the repository root in a prepared Lean 4.33.1 / Mathlib environment. A clean five-module build also checked the type and axioms of `Delacorte.paired_symmetry`. The result uses only `propext`, `Classical.choice` and `Quot.sound`. The release check is a technical replay. Independent mathematical review remains outstanding.
