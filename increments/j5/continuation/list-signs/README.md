# Selecting absent gaps by two price comparisons

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the derivation and Lean proof. The two lines in the feasible cone are the ones from [Li and Wang, Section 3](https://zenodo.org/records/25472047), implemented in [Faces.lean](../../Faces.lean). This applies the sign of a fixed bill along each line.

[ListSigns.lean](ListSigns.lean) proves the equivalence `sign_iff` for an arbitrary eight-entry price list b. Choose sets A and B using positions numbered from one.

* If b₇ ≤ b₁+b₈ take A = {7}. Otherwise take A = {1,8}.
* If b₂+b₄ ≤ b₃+b₅ take B = {2,4}. Otherwise take B = {3,5}.

For each i in A and j in B, test all spectra with gaps i and j both absent. These two or four restrictions together are equivalent to testing all spectra. A violating bill can be pushed to one of these restrictions by two displacements that preserve both pencils and the last entry. At each step the sign of the displacement prevents any decrease of the excess bill. The second displacement retains the first chosen tie.

The argument uses only prices. To apply it to a quantum witness one must keep the negative prefix sums of the actual same witness. See [the spectral bridge](../spectral-list/README.md). It does not exclude all physical failures.

Run `bash replay.sh` in a full checkout with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) plus dependencies on LEAN_PATH. The simplifier finishes some equalities before the trailing ring tactic, producing linter warnings. See [verification.txt](verification.txt) for the author checks.
