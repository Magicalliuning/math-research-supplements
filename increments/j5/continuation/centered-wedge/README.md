# A centered purity test for all eight prices

Liuning Peng (Magicalliuning), 30 December 2026. OpenAI Codex assisted with the mathematical derivation and Lean checking. The comparison to the largest eigenvalue is motivated by WEDGE in part E4 of [Yi Yu's manuscript](https://zenodo.org/records/25777180). The present proof uses the [factor-four estimate](../spread-four). No priority claim.

For any trace-one real list w, put M=w₉ and P=Σ wᵢ², with positions numbered from one. [CenteredWedge.lean](CenteredWedge.lean) proves

    P ≤ M + (1−M)²/8   implies   Σ xᵢwᵢ ≥ 0

for every decreasing nonnegative x satisfying just the second pencil `H x 6 5`. There is no order or physical premise on w. Indeed the centered squared norm of its first eight entries is at most M(1−M). Cauchy–Schwarz and the factor-four estimate give the result after completing a square.

For an ordered block-positive witness, M is its largest eigenvalue. Yu's E4 excludes separation for P≤M. The centered term extends that particular sufficient condition. The theorem `witness_excess` shows that a failure of the two-qutrit implication would yield a genuine witness strictly above the displayed threshold with an invalid price list. The converse from the purity excess alone is not claimed. This does not check the other parts or numerical certificates of Yu's proof.

In a full checkout run `bash replay.sh` from this directory with Lean 4.33.1, leanchecker and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and its dependencies on LEAN_PATH. See [verification.txt](verification.txt).
