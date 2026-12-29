# Binary mergers with exact recovery of the inventory

Liuning Peng with OpenAI Codex, 29 December 2026.

[BlockNetwork.blocks_iff](NetworkBlocks.lean) gives a necessary and sufficient condition for the exact block conclusion of [Denewade 2.27](https://zenodo.org/records/24852671). This equivalence works for arbitrary multiplicities, including atomic repeats and zeros. It uses n≥2 and no monotonicity hypothesis.

Give each real occurrence of v the label (1,v). A merger consumes two labels of positive first coordinate and produces their coordinatewise sum. Find a finite **integer multiset** of mergers and an auxiliary multiset V of labels such that

* the multiset of all consumed labels equals the real input plus V,
* the multiset of all produced labels equals m copies of (n,c) plus the same V.

There is no edge assignment to guess besides these two multiset identities. The theorem proves they suffice for simultaneous realization at any finite depth. It leaves open how to find such integer multiplicities for the remaining monotone profiles. Fractional feasibility alone is outside the criterion.

## Recovery

Each child has strictly smaller first coordinate than its parent. [Network.lean](Network.lean) proves this rank condition and eliminates a virtual occurrence v by substituting the children of the node producing v into a different node consuming v. The receiving node retains both its weight and its cardinality label. An elimination record contains the substituted children B and the expanded node D. The old receiving node is recovered by multiset subtraction D−B followed by inserting the sum of B.

[Trace.lean](Trace.lean) proves that replaying a sequence of these records backwards restores the original multiset of nodes. The log contains the virtual labels with their exact multiplicities and records strict rank inequalities. Arbitrary order of elimination is permitted. The reverse implication refines any group of at least two positive-size labels into binary mergers. This works for heterogeneous output labels as well. Identical copies are indistinguishable. The log recovers the multiset of nodes, without claiming a unique wiring of named occurrences.

[Recovery.lean](Recovery.lean) also gives two limits. Just the size and weight of a group lose information, as {0,2} and {1,1} show. In inventory (3,3,1,1) on labels 0,…,3, the valid group {0,0,1,3} cannot be taken twice. A simultaneous solution uses that group and {0,1,1,2}. Local availability does not replace the two global identities.

The methodological inspiration is the injectivity test in the [finite-input protocol definition](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean) from OpenAI math, group 387. The proof uses exact multisets and a reverse trace. It does not import that library or invoke an entropy theorem. The substitution argument generalizes [the earlier positive-sum construction](Splice.lean).

## Verification

Lean 4.33.1 and Mathlib. [Clean build, input hashes and axioms](network-verification.txt).

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Fill Recovery Network Trace NetworkBlocks NetworkCheck; do
  lean -o "$f.olean" "$f.lean"
done'
```
