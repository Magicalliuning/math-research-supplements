# Rank 3 projection vertices, first part

Liuning Peng (Magicalliuning), 30 December 2026. The mathematical projection certificates and input multipliers are from [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/tree/8bce4aa18923421a66d54f15960fe44b25f22a13). This work checks those data and claims no priority for producing them. OpenAI Codex prepared the local renderer, aggregate Lean theorem, verification and documentation. The certificate layout is from the earlier AGY-assisted Lean work.

[VertexPage30.lean](VertexPage30.lean) checks **17 distinct sites** at rank three. Each has a 74-element integer vector, the prescribed sign and target-ratio checks, and all five exact contraction tables obtained by evaluating the sparse multipliers. The 102 underlying checks use kernel reduction. The aggregate theorem `Qutrit.VertexPage30.all_vertices` refers to the same multiplier vector in every section of each site.

These site identities do not prove the positive-semidefinite inequalities on squares. The other 16 sites and the full rank-three domain are separate checks.

## Replay

Use the full repository with Lean 4.33.1 and leanchecker in PATH, plus Python 3. The authors' input data are distributed separately. Obtain the exact [checks/multipliers.py](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/checks/multipliers.py) file of commit `8bce4aa18923421a66d54f15960fe44b25f22a13`. Save the original bytes without changing line endings.

    bash replay.sh /path/to/multipliers.py

The [renderer](rebuild_vertices.py) verifies the input SHA-256 and parses only the integer records in the six-gap data block. It never imports or executes the supplied file. It computes the signed multiplier vector and contracts it against [the rank-three entries](../stored-six/PrefixesSixK3Entries.lean). The script checks the resulting Lean source against the digest in [sources.sha256](sources.sha256) before compiling. The virtual path `@raw/` designates a locally regenerated module. Use `--sources-only` as the second argument to check just the files and regeneration.

See [verification.txt](verification.txt) for the author-side kernel results. No external numerical verifier or Mathlib modules are required.
