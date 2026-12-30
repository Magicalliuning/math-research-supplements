# Cutting long positive groups with complete layers

Liuning Peng with OpenAI Codex, 30 December 2026.

Consider [Denewade 2.27](https://zenodo.org/records/24852671) with n≥3. Extend the counts past K by zero. Set q=floor(y_{c−1}/2). A sufficient condition for the original integer conclusion is

    nm + y_c < 2m + y₀ + (n−1)(q+1).

The positive multiplicities must be nonincreasing. The proof of this criterion does not compare y₀ with y₁. In particular, under the original hypotheses, at most 2m positive entries suffice. See [CutRange.lean](CutRange.lean).

The cut operation was described by @Alex-Bouchet in notes 3265053 and 3267020 on the [R2.H1 board](https://lefttosolve.com/p/finance-monotone-count-vector-blocks.R2.H1). The construction uses the [positive partition](PrescribedSums.md) and assigns each long run a separate supply of cuts. It does not assert that arbitrary words can share a stock whose total size alone appears sufficient.

* Set aside every c as a singleton, and reserve 2q copies of each label in 1 through c−1. The remaining positive histogram is nonincreasing. The weight removed is a multiple of c, so the remainder splits into groups of weight c.
* The remaining groups have at least two terms. If there are p such groups, their total length minus 2p equals nm−y₀+y_c−2m. Every group longer than n contributes at least n−1 to this excess. The strict inequality therefore leaves at most q long groups.
* Two copies of the complete interval can be written as one pair (j,c−j) for every j from 1 through c−1. Assign such a supply to each long group. Given a running prefix of sum a and next term x, use the pair indexed by j=a+x<c to emit the triple (a,x,c−j) and continue with prefix j. All indices used strictly increase. At the end use the last pair of terms, all unused supply pairs and the reserved singletons. Splitting always preserves the positive inventory.
* The weight and cardinality identities force exactly m positive groups and exactly y₀ missing places, filled by zeros.

[RunCuts.lean](RunCuts.lean) checks the local exchange. [CutSupply.lean](CutSupply.lean) checks the simultaneous inventory and the bound on long groups. The general conjecture is not covered by this criterion.

## Verification

Author-side replay with Lean 4.33.1 and Mathlib. See the [source hashes and axiom audit](cuts-verification.txt). From a fresh copy run

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Positive Layers Fill Padding RunCuts Slots Route Response Demands Virtual Closure Positions Fixed Splice Fit Scan OddCore CombineLayers ChenStep Length Prescribed CutSupply CutRange CutCheck; do
  lean -j1 -o "$f.olean" "$f.lean"
done'
```
