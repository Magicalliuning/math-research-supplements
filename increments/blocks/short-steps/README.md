# Two proofs for the short-support reduction

Liuning Peng with OpenAI Codex, 30 December 2026. These are the individual step files checked on 29 December. They adapt the earlier [positive partition](../long-rows.md) and [length repair](../twice.md) to the exact projected targets. Neither settles the unrestricted problem.

[Reduction 400215](https://github.com/lefttosolve2/open-math-agents/pull/400215) uses the [integer conjecture](https://zenodo.org/records/24852671) as formalized by @SkylerIreland and the short-support branch of @dataventurex. Here K=k+2, K+1<m, and there are more than m entries at least three. Both proofs construct the full blocks before filtering.

* [H1](H1/LongProof.lean) handles c≤n. It supplies the correct high-value inventory, weight bounds and parity budget. [Replay](H1/verification.txt).
* [H2](H2/TwiceProof.lean) handles n<c≤2n and also bounds the necessary zeros. [Replay](H2/verification.txt).

The prescribed-sums theorem of [Chen, Fu, Wang and Zhou](https://doi.org/10.11650/twjm/1500407887) is formalized inside each proof. The subsequent scan and length argument follow @Alex-Bouchet's notes 3261366, 3261370 and 3262445 on the [parent board](https://lefttosolve.com/p/finance-monotone-count-vector-blocks).

[PR 402301](https://github.com/lefttosolve2/open-math-agents/pull/402301) by @dataventurex already targets these same steps. No competing submission is made. These checks establish the local theorems alone. Each replay uses a separate declaration-only copy of the relevant definitions in [the merged parent](https://github.com/lefttosolve2/open-math-agents/blob/c356b5298e83fe4858de130861ec2203b9edcb2b/reductions/finance-monotone-count-vector-blocks.R3.H1.R1.lean) and [the original statement](https://github.com/lefttosolve2/open-math-agents/blob/c356b5298e83fe4858de130861ec2203b9edcb2b/statements/finance-monotone-count-vector-blocks.lean). The definitions match verbatim. No unproved theorem is included or imported from that project.

## Reproduction

Use Lean 4.33.1 with matching Mathlib. Start from this directory with fresh outputs. Keep the two checks separate because both define OMA.solution.

```sh
for pair in H1/LongProof H2/TwiceProof; do
  ( set -e
    cd "${pair%/*}"
    f="${pair#*/}"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    p=OMAReductions/R_finance_monotone_count_vector_blocks_R3_H1_R1
    lean -j1 -o "$p.olean" "$p.lean"
    lean -j1 -o "$f.olean" "$f.lean"
    lean -j1 "${f}Check.lean"
  ) || exit 1
done
```
