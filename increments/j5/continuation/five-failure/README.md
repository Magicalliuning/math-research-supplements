# Four-position restrictions can all pass while five fail

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the example, formal proof and checks. This tests the [admissible lists](../list-dual/README.md) used in the approach of [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/main.tex). For the primal six-level bound and its attainment see [trureturing](https://the-omega-institute.github.io/trureturing-mdbook/Problems/wang-chen-song-2026-appt-extreme-six-levels.html) and for kernel-preserving descent see [Li and Wang](https://zenodo.org/records/25472047). The comparison of tests with identical partial statistics was motivated by a separate experiment with the [OpenAI mathematical materials](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15). No result or source code from that library is needed here.

Use positions numbered from one. Let b be the list

    (40800000,69600000,89939950,75503950,55164000,28684001,−2636000,−43436050) / 101036000.

The list with sixth numerator **28684000** passes every simultaneous test, as verified in [FiveData](../five-data/README.md). It agrees with b in the other seven positions.

[FiveFail.lean](FiveFail.lean) proves an exact classification for b. For any set T of allowed spectral gaps, b is admissible on T if and only if T does not contain all five positions in G = {1,2,5,6,7}. Thus every restriction to four positions passes. Deleting any member of G allows the other seven positions to be certified jointly.

For a failure on G take the unnormalized spectrum

    x = (3001,2960,1600,1600,1600,1440,1280,1081,1081).

[FivePencils.lean](FivePencils.lean) verifies that its two Hildebrand half-forms at (u,v,w) are

    1280 (v−3u/4)² + 1600 (w−19u/40)²
    1440 (v−2u/3)² + 1600 (w−21u/40)².

Both are nonnegative. The bill exceeds the last entry by exactly 160/101036000. For each set missing a member of G one of the five integer pairs in the preceding package suffices.

**Scope.** This is an obstruction to combining separate certificates for real lists. No block-positive matrix realizing b is supplied. It is not a quantum counterexample.

Run `bash replay.sh` here in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and dependencies on LEAN_PATH. See [verification.txt](verification.txt) for author checks.
