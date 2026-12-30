# Rank 3 projection grid and corner witnesses

Liuning Peng (Magicalliuning), 30 December 2026. The geometry and input multipliers are from [a22886, Section 4](https://github.com/a22886/low-dim-ASEP-APPT/tree/8bce4aa18923421a66d54f15960fe44b25f22a13). OpenAI Codex assisted with the aggregate statements, Lean verification and renderer. The underlying Lean table layout was prepared in the earlier AGY-assisted project.

[Rank3Vertices.lean](Rank3Vertices.lean) combines the two verified pages of [17](../vertices-3a/README.md) and [16](../vertices-3b/README.md) sites. It checks all 33 positions are distinct. For each of the 19 rank-three squares the side is positive, the square stays inside the 64-by-64 grid, and each of its four endpoints has a valid 74-vector with all five corner contractions.

The finite check `cover_checked` tests every elementary cell i,j from 0 to 63. Where j ≤ i and the squared radius at the upper corner is at least 180/820 while the lower one is at most 667/333, it checks inclusion in one of the 19 squares.

This checks the discrete coverage and the presence of corner witnesses. Positive-semidefinite control matrices and conversion to the continuous physical inequality are separate steps.

## Replay

Supply the original [checks/multipliers.py](https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/checks/multipliers.py) file of commit `8bce4aa18923421a66d54f15960fe44b25f22a13` in a full repository checkout. Run with Python 3, Lean 4.33.1 and leanchecker.

    bash replay.sh /path/to/multipliers.py

The script verifies the data digest, parses the integer records without executing that file, regenerates the two corner modules and checks every source digest. The optional second argument `--sources-only` stops before Lean compilation. [Author verification](verification.txt) and [hashes](sources.sha256) are included.
