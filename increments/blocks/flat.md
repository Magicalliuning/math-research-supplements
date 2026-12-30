# Two constant multiplicities for triples of sum 3j+1

Liuning Peng with OpenAI Codex, 30 December 2026.

[UniformStrip.flat_triples](FlatTriples.lean) proves the exact integer conclusion of [Denewade 2.27](https://zenodo.org/records/24852671) for every j ≥ 0, n = 3 and K = c = 3j+1, when the multiplicities are constant on each of 0,…,j and j+1,…,c. There is no divisibility assumption beyond the two prescribed moments and no bound on m. The [previous construction](strips.md) supplies one scale. The new half-size construction is needed when j is odd.

Write A and B for the lower and upper counts. [The two moments](PlateauMoments.lean) imply m = (2j+1)B and (j+1)A = 2(2j+1)B. Thus d = 4B−A is a nonnegative integer, A = (2j+1)d and (j+1)d = 2B. If j is even, d is even and the previous construction suffices.

For j=2u+1 odd, use [HalfStrip.lean](HalfStrip.lean) to construct pairs on 0,…,j. We need u+1 copies of every pair sum 0,…,2j using 2j+1 copies of each label.

* For the odd sums take u+1 copies of the adjacent pairs (i,i+1).
* For the even sums take u copies of the diagonal pairs (i,i).
* Take one more copy of each even sum using (0,2i) and (2i+1,j) for 0≤i≤u. This consumes one copy of every label plus u+1 additional copies of each endpoint.

The last part compensates for the two endpoints missed by the adjacent pairs. Append c minus the pair sum to each pair, and use d copies of this construction. This is an exact multiset identity at the input scale.

For arbitrary p+1 entries per block with c=(p+1)j+1, the same moment computation gives m=(pj+1)B and (j+1)A=p(pj+1)B. The lemma `solve_multiple` settles this family when j+1 divides B.

## Verification

[Source hashes and axiom audit](flat-verification.txt). Author-side replay in a fresh directory with Lean 4.33.1 and matching Mathlib.

```sh
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
for f in Fill UniformBatches PlateauMoments HalfStrip FlatTriples FlatCheck; do
  lean -j1 -o "$f.olean" "$f.lean"
done'
```
