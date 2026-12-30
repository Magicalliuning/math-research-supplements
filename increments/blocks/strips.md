# Two integer lists of prescribed sums

Liuning Peng with OpenAI Codex, 30 December 2026.

[UniformStrip.uniform](UniformBatches.lean) gives the following construction for all integers p≥1 and j≥0.

Take p(pj+1) copies of each integer from 0 through j. They can be split into (j+1)(pj+1) multisets of size p so that **each sum from 0 through pj occurs exactly j+1 times**. The inputs are pooled, with no requirement that each of the p positions separately have a specified distribution.

## Construction

For each s<pj make two lists of size p and sum s.

1. Write s=pi+b with 0≤b<p. Take p−b copies of i and b copies of i+1.
2. Write s=j(p−1−b)+i with 0≤b<p and 0≤i<j. Take b zeros, p−1−b copies of j and one copy of i.

Use j copies of the first list and one copy of the second list at each s<pj. At s=pj use j+1 all-j lists. To count the inputs, group the two grids by b, and assign j+1 endpoint occurrences of j to each b. The first grid contributes j(p−b) copies of each label in 0 through j−1 and jb copies of each in 1 through j. The second grid contributes one of each in 0 through j−1, together with jb zeros and j(p−1−b) copies of j. Including the assigned endpoints gives pj+1 copies of every label for this b. Summing over b gives the claimed counts. The j=0 case uses only the endpoint lists.

## Application to Denewade 2.27

For any c≥pj, add c−s to each list of sum s. This consumes j+1 copies of each high label from c−pj through c. Thus every row has length p+1 and sum c. This step is an exact inventory identity, so overlap of the two intervals simply adds multiplicities.

* At K=c=(p+1)j+1 the two intervals are adjacent. The resulting two-plateau profile is nonincreasing, and [UniformStrip.plateaus](UniformBatches.lean) gives an unconditional family of the [original conjecture](https://zenodo.org/records/24852671).
* When c>(p+1)j, [UniformStrip.peel](UniformBatches.lean) gives a sufficient descent for an arbitrary nonincreasing inventory with K=c. If yⱼ−yⱼ₊₁≥p(pj+1) and y_c≥j+1, delete the two prescribed batches. The remaining inventory is still nonincreasing and both moments match exactly m−(j+1)(pj+1) rows. A solution of that residual gives a solution of the input by appending the removed rows.

This does not multiply a given inventory. The hypotheses prescribe how many copies must actually be present. The descent cannot be assumed to apply to every profile. No priority claim is made.

## Verification

The [Lean source](UniformBatches.lean) imports [Fill.lean](Fill.lean), which contains the statement definitions from @SkylerIreland. Use Lean 4.33.1 with the matching Mathlib.

```sh
lake env lean -j1 -o Fill.olean Fill.lean
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -o UniformBatches.olean UniformBatches.lean'
```

[Source hashes and author-side axiom audit](strips-verification.txt).
