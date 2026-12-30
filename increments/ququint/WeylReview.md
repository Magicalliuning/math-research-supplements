# Reduction status and exact scope

Liuning Peng (@Magicalliuning), with OpenAI Codex, 30 December 2026. The reduction and the earlier character computations also credit Antigravity.

[WeylReview.lean](WeylReview.lean) uses the original definitions in [MaskReduction.lean](MaskReduction.lean), the reduction submitted in [PR 408315](https://github.com/lefttosolve2/open-math-agents/pull/408315). The checks use [WeylCertificates.lean](WeylCertificates.lean).

| Declaration | Statement |
|---|---|
| `QuquintMask.transforms` | H1, including self-duality and the projection inequality |
| `QuquintMask.incidence` | H2, the ordered-pair cost for a noncommuting set |
| `QuquintMask.to_parent` | H3 implies [R2.H2](https://lefttosolve.com/p/two-ququint-maximal-stabilizer-entropy.R2.H2) |
| `QuquintMask.ceiling_iff` | H3 is equivalent to the original universal lower bound, with both directions proved |

The forward direction uses the two verified steps and the [R2.H1 bridge](Global.md). In the reverse direction, invertibility of the exterior transfer gives an optimal test vector on any 24 omitted labels. Extension by zero gives a vector with exactly the type required in H3. The score reads the 600 remaining nonidentity powers and the identity. Identifying a minimizing set is a separate step which may use the full table.

H3 itself is open. These author-side Lean checks do not represent a platform acceptance decision. See [the calculation and references](WeylMask.md). To replay with Lean 4.33.1 and matching Mathlib, run

```sh
bash replay.sh Energy Shear Bridge ParentData Global WeylCertificates MaskReduction WeylReview
```
